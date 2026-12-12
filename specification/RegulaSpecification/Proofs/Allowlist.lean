module

public import Regula.Rules
public import RegulaSpecification.Proofs.ShardReceipt
import all Init.Data.List.SplitOn.Basic
import all Init.Data.Nat.ToString
import all Lean.Data.Json.Basic
import all Regula.Allowlist
import all Regula.Language
import all Regula.Rules
import all Std.Data.TreeMap.Raw.Basic

@[expose] public section

namespace RegulaSpecification.Allowlist

open Lean (Json JsonNumber Name)
open LeanIntent
open Regula.Closed
open RegulaSpecification.ShardReceipt (ListRel mem_map_fst_of_lookup nodup_length_eq_of_iff)

theorem allowKeysUnique_iff_nodup : ∀ xs : List String, allowKeysUnique xs = true ↔ xs.Nodup
  | [] => by simp [allowKeysUnique]
  | k :: rest => by
    simp [allowKeysUnique, allowKeysUnique_iff_nodup rest]

theorem allowEntriesDistinct_iff_nodup :
    ∀ xs : List AllowEntry, allowEntriesDistinct xs = true ↔ (xs.map allowEntryKey).Nodup
  | [] => by simp [allowEntriesDistinct]
  | e :: rest => by
    simp only [allowEntriesDistinct, List.map_cons, List.nodup_cons, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq,
      allowEntriesDistinct_iff_nodup rest, List.mem_map]

theorem expectedAllowFileKeys_nodup : expectedAllowFileKeys.Nodup := by decide

theorem expectedAllowEntryKeys_nodup : expectedAllowEntryKeys.Nodup := by decide

theorem decodeAllowNatField_ok_iff (pairs : List (String × Json)) (key : String) (n : Nat) :
    decodeAllowNatField pairs key = .ok n ↔ pairs.lookup key = some (.num (JsonNumber.fromNat n)) := by
  unfold decodeAllowNatField
  cases h : pairs.lookup key with
  | none => simp
  | some v =>
    cases v with
    | num jn =>
      cases jn with
      | mk mant exp =>
        cases mant with
        | ofNat m =>
          cases exp with
          | zero =>
            change Except.ok m = Except.ok n ↔
              some (Json.num { mantissa := Int.ofNat m, exponent := 0 }) =
                some (Json.num (JsonNumber.fromNat n))
            simp only [JsonNumber.fromNat, Option.some.injEq, Json.num.injEq,
              JsonNumber.mk.injEq, and_true, Except.ok.injEq]
            exact ⟨congrArg Int.ofNat, Int.ofNat.inj⟩
          | succ _ => simp [JsonNumber.fromNat]
        | negSucc _ => simp [JsonNumber.fromNat]
    | null | bool _ | str _ | arr _ | obj _ => simp

theorem decodeAllowStrField_ok_iff (pairs : List (String × Json)) (key : String) (s : String) :
    decodeAllowStrField pairs key = .ok s ↔ pairs.lookup key = some (.str s) := by
  unfold decodeAllowStrField
  cases h : pairs.lookup key with
  | none => simp
  | some v =>
    cases v <;> simp

theorem tier2Rule_ofSpelling?_eq_some_iff (s : String) (r : Tier2Rule) :
    Tier2Rule.ofSpelling? s = some r ↔ s = r.spelling := by
  cases r
  unfold Tier2Rule.ofSpelling? Tier2Rule.spelling
  split
  · simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro hs
    exact h hs

theorem exactModuleName_eq_closedModuleName :
    ∀ n : Name, exactModuleName n = Regula.Language.closedModuleName n
  | .anonymous => rfl
  | .num _ _ => rfl
  | .str .anonymous _ => rfl
  | .str (.str q t) s => by
    simp only [exactModuleName, Regula.Language.closedModuleName,
      exactModuleName_eq_closedModuleName (.str q t)]
    rfl
  | .str (.num _ _) _ => rfl

theorem parseExactModuleName_closed {s : String} {n : Name}
    (h : parseExactModuleName s = some n) : Regula.Language.closedModuleName n = true := by
  rw [← exactModuleName_eq_closedModuleName]
  exact parseExactModuleName_exact h

def ExactModuleChar (c : Char) : Prop :=
  c.isAlphanum = true ∨ c = '_' ∨ c = '\''

def ExactModuleComponent (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList, ExactModuleChar c

def ExactModuleString (s : String) (n : Name) : Prop :=
  s ≠ "" ∧
  ∃ head tail,
    (s.toList.splitOn '.').map String.ofList = head :: tail ∧
    ExactModuleComponent head ∧
    (∀ p ∈ tail, ExactModuleComponent p) ∧
    n = tail.foldl Name.str (.str .anonymous head)

theorem exactModuleComponent_iff (s : String) :
    exactModuleComponent s = true ↔ ExactModuleComponent s := by
  unfold exactModuleComponent exactModuleChar ExactModuleComponent ExactModuleChar
  simp only [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem parseExactModuleName_eq_some_iff (s : String) (n : Name) :
    parseExactModuleName s = some n ↔ ExactModuleString s n := by
  unfold parseExactModuleName ExactModuleString
  by_cases hempty : s.isEmpty = true
  · have hs : s = "" := String.isEmpty_iff.mp hempty
    simp [hs]
  · have hsne : s ≠ "" := fun h => hempty (String.isEmpty_iff.mpr h)
    have hf : s.isEmpty = false := by
      cases h0 : s.isEmpty
      · rfl
      · exact absurd h0 hempty
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hsne, ne_eq, not_false_eq_true, true_and]
    cases hp : (s.toList.splitOn '.').map String.ofList with
    | nil => simp
    | cons head tail =>
      simp only [List.cons.injEq]
      by_cases hall : (exactModuleComponent head && tail.all exactModuleComponent) = true
      · simp only [hall, ↓reduceIte, Option.some.injEq]
        simp only [Bool.and_eq_true, List.all_eq_true, exactModuleComponent_iff] at hall
        constructor
        · rintro rfl; exact ⟨head, tail, ⟨rfl, rfl⟩, hall.1, hall.2, rfl⟩
        · rintro ⟨h', t', ⟨rfl, rfl⟩, _, _, hne⟩; exact hne.symm
      · have hbf : (exactModuleComponent head && tail.all exactModuleComponent) = false := by
          cases h0 : (exactModuleComponent head && tail.all exactModuleComponent)
          · rfl
          · exact absurd h0 hall
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨h', t', ⟨rfl, rfl⟩, hh, ht, -⟩
        apply hall
        simp only [Bool.and_eq_true, List.all_eq_true, exactModuleComponent_iff]
        exact ⟨hh, ht⟩

theorem allowlistFileName_eq : Regula.Closed.allowlistFileName = ".regula-allow.json" := by
  rfl

def ValidAllowEntryJson (j : Json) (e : AllowEntry) : Prop :=
  ∃ kvs, j = .obj kvs ∧
    let pairs := kvs.toList
    (pairs.map (·.1)).Nodup ∧
    (∀ k, k ∈ pairs.map (·.1) ↔ k ∈ ["rule", "module", "imported", "reason"]) ∧
    e.rule = .rg3010 ∧
    pairs.lookup "rule" = some (.str "RG3010") ∧
    (∃ modStr, pairs.lookup "module" = some (.str modStr) ∧ ExactModuleString modStr e.module) ∧
    (∃ impStr, pairs.lookup "imported" = some (.str impStr) ∧ ExactModuleString impStr e.imported) ∧
    pairs.lookup "reason" = some (.str e.reason)

def ValidAllowlistJson (j : Json) (entries : List AllowEntry) : Prop :=
  ∃ kvs, j = .obj kvs ∧
    let pairs := kvs.toList
    (pairs.map (·.1)).Nodup ∧
    (∀ k, k ∈ pairs.map (·.1) ↔ k ∈ ["schema_version", "allow"]) ∧
    pairs.lookup "schema_version" = some (.num (JsonNumber.fromNat 1)) ∧
    ∃ items, pairs.lookup "allow" = some (.arr items) ∧
      ListRel ValidAllowEntryJson items.toList entries ∧
      (entries.map fun e => (e.rule, e.module, e.imported)).Nodup

theorem decodeAllowEntry_ok_iff (j : Json) (e : AllowEntry) :
    decodeAllowEntry j = .ok e ↔ ValidAllowEntryJson j e := by
  unfold decodeAllowEntry
  cases j with
  | null | bool _ | num _ | str _ | arr _ =>
    simp [ValidAllowEntryJson]
  | obj kvs =>
    dsimp only
    constructor
    · intro h
      by_cases hku : allowKeysUnique (kvs.toList.map (·.1)) = true
      · simp only [hku, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hall : (kvs.toList.map (·.1)).all (expectedAllowEntryKeys.contains ·) = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlen : (kvs.toList.map (·.1)).length = expectedAllowEntryKeys.length
          · have hne : ((kvs.toList.map (·.1)).length != expectedAllowEntryKeys.length) = false := by
              rw [hlen]; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            cases h1 : decodeAllowStrField kvs.toList "rule" with
            | error _ => simp [h1] at h
            | ok ruleStr =>
              cases h2 : decodeAllowStrField kvs.toList "module" with
              | error _ => simp [h1, h2] at h
              | ok modStr =>
                cases h3 : decodeAllowStrField kvs.toList "imported" with
                | error _ => simp [h1, h2, h3] at h
                | ok impStr =>
                  cases h4 : decodeAllowStrField kvs.toList "reason" with
                  | error _ => simp [h1, h2, h3, h4] at h
                  | ok reason =>
                    simp only [h1, h2, h3, h4] at h
                    cases hr : Tier2Rule.ofSpelling? ruleStr with
                    | none => simp [hr] at h
                    | some rule =>
                      simp only [hr] at h
                      split at h
                      · cases h
                      · rename_i modName hm
                        split at h
                        · cases h
                        · rename_i impName hi
                          split at h
                          · cases h
                            have hruleL := (decodeAllowStrField_ok_iff _ _ _).mp h1
                            have hmodL := (decodeAllowStrField_ok_iff _ _ _).mp h2
                            have himpL := (decodeAllowStrField_ok_iff _ _ _).mp h3
                            have hreaL := (decodeAllowStrField_ok_iff _ _ _).mp h4
                            have hsp := (tier2Rule_ofSpelling?_eq_some_iff _ _).mp hr
                            cases rule
                            refine ⟨kvs, rfl, (allowKeysUnique_iff_nodup _).mp hku, ?_,
                              rfl, by simpa [hsp, Tier2Rule.spelling] using hruleL,
                              ⟨modStr, hmodL, (parseExactModuleName_eq_some_iff _ _).mp hm⟩,
                              ⟨impStr, himpL, (parseExactModuleName_eq_some_iff _ _).mp hi⟩, hreaL⟩
                            intro k
                            constructor
                            · intro hk
                              exact List.contains_iff_mem.mp ((List.all_eq_true.mp hall) k hk)
                            · intro hk
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                              rcases hk with rfl | rfl | rfl | rfl
                              · exact mem_map_fst_of_lookup hruleL
                              · exact mem_map_fst_of_lookup hmodL
                              · exact mem_map_fst_of_lookup himpL
                              · exact mem_map_fst_of_lookup hreaL
                          · cases h
          · have hne : ((kvs.toList.map (·.1)).length != expectedAllowEntryKeys.length) = true := by
              rw [bne_iff_ne]; exact hlen
            simp only [hne, ↓reduceIte] at h
            cases h
        · have hf : (kvs.toList.map (·.1)).all (expectedAllowEntryKeys.contains ·) = false := by
            cases h0 : (kvs.toList.map (·.1)).all (expectedAllowEntryKeys.contains ·) <;> simp_all
          simp only [hf, Bool.not_false, ↓reduceIte] at h
          cases h
      · have hf : allowKeysUnique (kvs.toList.map (·.1)) = false := by
          cases h0 : allowKeysUnique (kvs.toList.map (·.1)) <;> simp_all
        simp only [hf, Bool.not_false, ↓reduceIte] at h
        cases h
    · rintro ⟨kvs', heq, hnd, hiff, hruleEq, hruleL, ⟨modStr, hmodL, hm⟩, ⟨impStr, himpL, hi⟩, hreaL⟩
      cases heq
      have hku : allowKeysUnique (kvs.toList.map (·.1)) = true :=
        (allowKeysUnique_iff_nodup _).mpr hnd
      have hall : (kvs.toList.map (·.1)).all (expectedAllowEntryKeys.contains ·) = true := by
        rw [List.all_eq_true]
        intro k hk
        exact List.contains_iff_mem.mpr ((hiff k).mp hk)
      have hlen : (kvs.toList.map (·.1)).length = expectedAllowEntryKeys.length :=
        nodup_length_eq_of_iff hnd expectedAllowEntryKeys_nodup hiff
      have hne : ((kvs.toList.map (·.1)).length != expectedAllowEntryKeys.length) = false := by
        rw [hlen]; rfl
      have h1 : decodeAllowStrField kvs.toList "rule" = .ok "RG3010" :=
        (decodeAllowStrField_ok_iff _ _ _).mpr hruleL
      have h2 : decodeAllowStrField kvs.toList "module" = .ok modStr :=
        (decodeAllowStrField_ok_iff _ _ _).mpr hmodL
      have h3 : decodeAllowStrField kvs.toList "imported" = .ok impStr :=
        (decodeAllowStrField_ok_iff _ _ _).mpr himpL
      have h4 : decodeAllowStrField kvs.toList "reason" = .ok e.reason :=
        (decodeAllowStrField_ok_iff _ _ _).mpr hreaL
      have hr : Tier2Rule.ofSpelling? "RG3010" = some e.rule := by
        rw [hruleEq]; rfl
      have hmp : parseExactModuleName modStr = some e.module := (parseExactModuleName_eq_some_iff _ _).mpr hm
      have hip : parseExactModuleName impStr = some e.imported := (parseExactModuleName_eq_some_iff _ _).mpr hi
      simp only [hku, hall, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        h1, h2, h3, h4, hr]
      split
      · rename_i hnone; rw [hmp] at hnone; cases hnone
      · rename_i modName hms
        rw [hmp] at hms; cases hms
        split
        · rename_i hnone; rw [hip] at hnone; cases hnone
        · rename_i impName his
          rw [hip] at his; cases his
          simp only [e.reasonNonBlank, ↓reduceDIte]

theorem decodeAllowEntries_ok_iff :
    ∀ (js : List Json) (entries : List AllowEntry),
      decodeAllowEntries js = .ok entries ↔ ListRel ValidAllowEntryJson js entries
  | [], entries => by
    cases entries with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons _ _ =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | j :: rest, entries => by
    unfold decodeAllowEntries
    cases entries with
    | nil =>
      constructor
      · intro h
        cases h1 : decodeAllowEntry j with
        | error _ => rw [h1] at h; cases h
        | ok e =>
          rw [h1] at h
          cases h2 : decodeAllowEntries rest with
          | error _ => rw [h2] at h; cases h
          | ok tail => rw [h2] at h; cases h
      · intro h; cases h
    | cons e tail =>
      constructor
      · intro h
        cases h1 : decodeAllowEntry j with
        | error _ => rw [h1] at h; cases h
        | ok e' =>
          rw [h1] at h
          cases h2 : decodeAllowEntries rest with
          | error _ => rw [h2] at h; cases h
          | ok tail' =>
            rw [h2] at h
            simp only [Except.ok.injEq, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .cons ((decodeAllowEntry_ok_iff j e').mp h1)
              ((decodeAllowEntries_ok_iff rest tail').mp h2)
      · intro h
        cases h with
        | cons hj hrest =>
          rw [(decodeAllowEntry_ok_iff j e).mpr hj, (decodeAllowEntries_ok_iff rest tail).mpr hrest]

theorem decodeAllowlistJson_ok_iff (j : Json) (entries : List AllowEntry) :
    decodeAllowlistJson j = .ok entries ↔ ValidAllowlistJson j entries := by
  unfold decodeAllowlistJson
  cases j with
  | null | bool _ | num _ | str _ | arr _ =>
    simp [ValidAllowlistJson]
  | obj kvs =>
    dsimp only
    constructor
    · intro h
      by_cases hku : allowKeysUnique (kvs.toList.map (·.1)) = true
      · simp only [hku, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hall : (kvs.toList.map (·.1)).all (expectedAllowFileKeys.contains ·) = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlen : (kvs.toList.map (·.1)).length = expectedAllowFileKeys.length
          · have hne : ((kvs.toList.map (·.1)).length != expectedAllowFileKeys.length) = false := by
              rw [hlen]; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            cases hsv : decodeAllowNatField kvs.toList "schema_version" with
            | error _ => simp [hsv] at h
            | ok sv =>
              simp only [hsv] at h
              by_cases hveq : sv = allowlistSchemaVersion
              · subst hveq
                have hneSv : (allowlistSchemaVersion != allowlistSchemaVersion) = false := by decide
                simp only [hneSv, Bool.false_eq_true, ↓reduceIte] at h
                cases hallow : kvs.toList.lookup "allow" with
                | none => simp [hallow] at h
                | some v =>
                  cases v with
                  | arr items =>
                    simp only [hallow] at h
                    cases hdec : decodeAllowEntries items.toList with
                    | error _ => simp [hdec] at h
                    | ok decEntries =>
                      simp only [hdec] at h
                      by_cases hdist : allowEntriesDistinct decEntries = true
                      · simp only [hdist, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          Except.ok.injEq] at h
                        subst h
                        have hsvL := (decodeAllowNatField_ok_iff _ _ _).mp hsv
                        refine ⟨kvs, rfl, (allowKeysUnique_iff_nodup _).mp hku, ?_,
                          hsvL, items, hallow, (decodeAllowEntries_ok_iff _ _).mp hdec,
                          (allowEntriesDistinct_iff_nodup _).mp hdist⟩
                        intro k
                        constructor
                        · intro hk
                          exact List.contains_iff_mem.mp ((List.all_eq_true.mp hall) k hk)
                        · intro hk
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                          rcases hk with rfl | rfl
                          · exact mem_map_fst_of_lookup hsvL
                          · exact mem_map_fst_of_lookup hallow
                      · have hf : allowEntriesDistinct decEntries = false := by
                          cases h0 : allowEntriesDistinct decEntries <;> simp_all
                        simp only [hf, Bool.not_false, ↓reduceIte] at h
                        cases h
                  | null | bool _ | num _ | str _ | obj _ => simp [hallow] at h
              · have hneSv : (sv != allowlistSchemaVersion) = true := by
                  rw [bne_iff_ne]; exact hveq
                simp only [hneSv, ↓reduceIte] at h
                cases h
          · have hne : ((kvs.toList.map (·.1)).length != expectedAllowFileKeys.length) = true := by
              rw [bne_iff_ne]; exact hlen
            simp only [hne, ↓reduceIte] at h
            cases h
        · have hf : (kvs.toList.map (·.1)).all (expectedAllowFileKeys.contains ·) = false := by
            cases h0 : (kvs.toList.map (·.1)).all (expectedAllowFileKeys.contains ·) <;> simp_all
          simp only [hf, Bool.not_false, ↓reduceIte] at h
          cases h
      · have hf : allowKeysUnique (kvs.toList.map (·.1)) = false := by
          cases h0 : allowKeysUnique (kvs.toList.map (·.1)) <;> simp_all
        simp only [hf, Bool.not_false, ↓reduceIte] at h
        cases h
    · rintro ⟨kvs', heq, hnd, hiff, hsvL, items, hallow, hrel, hdist⟩
      cases heq
      have hku : allowKeysUnique (kvs.toList.map (·.1)) = true :=
        (allowKeysUnique_iff_nodup _).mpr hnd
      have hall : (kvs.toList.map (·.1)).all (expectedAllowFileKeys.contains ·) = true := by
        rw [List.all_eq_true]
        intro k hk
        exact List.contains_iff_mem.mpr ((hiff k).mp hk)
      have hlen : (kvs.toList.map (·.1)).length = expectedAllowFileKeys.length :=
        nodup_length_eq_of_iff hnd expectedAllowFileKeys_nodup hiff
      have hne : ((kvs.toList.map (·.1)).length != expectedAllowFileKeys.length) = false := by
        rw [hlen]; rfl
      have hsv : decodeAllowNatField kvs.toList "schema_version" = .ok allowlistSchemaVersion :=
        (decodeAllowNatField_ok_iff _ _ _).mpr hsvL
      have hneSv : (allowlistSchemaVersion != allowlistSchemaVersion) = false := by decide
      have hdec : decodeAllowEntries items.toList = .ok entries :=
        (decodeAllowEntries_ok_iff _ _).mpr hrel
      have hdistB : allowEntriesDistinct entries = true :=
        (allowEntriesDistinct_iff_nodup _).mpr hdist
      simp only [hku, hall, hne, hsv, hneSv, hallow, hdec, hdistB, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]

theorem parseAllowlist_ok_iff (raw : String) (entries : List AllowEntry) :
    parseAllowlist raw = .ok entries ↔ ∃ j, Json.parse raw = .ok j ∧ ValidAllowlistJson j entries := by
  unfold parseAllowlist
  cases h : Json.parse raw with
  | error _ => simp
  | ok j => simp [decodeAllowlistJson_ok_iff]

def mkAllowEntryJson (rule modStr impStr reason : String) : Json :=
  Json.mkObj [("rule", .str rule), ("module", .str modStr), ("imported", .str impStr), ("reason", .str reason)]

def mkAllowlistJson (entries : List Json) : Json :=
  Json.mkObj [("schema_version", .num (JsonNumber.fromNat 1)), ("allow", .arr entries.toArray)]

def allTier1RuleSpellings : List String :=
  ["RG1001", "RG1002", "RG1003", "RG1004", "RG1005", "RG1006", "RG1010", "RG1011", "RG1012", "RG1013", "RG2001"]

theorem validAllowlist_singleton_inv {eJson : Json} {entries : List AllowEntry}
    (h : ValidAllowlistJson (mkAllowlistJson [eJson]) entries) :
    ∃ e, entries = [e] ∧ ValidAllowEntryJson eJson e := by
  obtain ⟨kvs, heq, -, -, -, items, hallow, hrel, -⟩ := h
  cases heq
  change some (Json.arr #[eJson]) = some (Json.arr items) at hallow
  cases hallow
  cases hrel with
  | cons he hnil =>
    cases hnil with
    | nil => exact ⟨_, rfl, he⟩

theorem validAllowEntry_fields_inv {rule modStr impStr reason : String} {e : AllowEntry}
    (h : ValidAllowEntryJson (mkAllowEntryJson rule modStr impStr reason) e) :
    rule = e.rule.spelling ∧
    parseExactModuleName modStr = some e.module ∧
    parseExactModuleName impStr = some e.imported ∧
    reason = e.reason := by
  obtain ⟨kvs, heq, -, -, hruleEq, hrule, ⟨m, hmL, hmP⟩, ⟨i, hiL, hiP⟩, hrea⟩ := h
  cases heq
  change some (Json.str rule) = some (Json.str "RG3010") at hrule; cases hrule
  change some (Json.str modStr) = some (Json.str m) at hmL; cases hmL
  change some (Json.str impStr) = some (Json.str i) at hiL; cases hiL
  change some (Json.str reason) = some (Json.str e.reason) at hrea; cases hrea
  exact ⟨by rw [hruleEq]; rfl, (parseExactModuleName_eq_some_iff _ _).mpr hmP,
    (parseExactModuleName_eq_some_iff _ _).mpr hiP, rfl⟩

theorem allowlist_refuses_non_tier2_rule (r : String) (hne : r ≠ "RG3010") :
    Tier2Rule.ofSpelling? r = none ∧
    ∀ entries, decodeAllowlistJson (mkAllowlistJson [mkAllowEntryJson r "Good" "Extra" "attempted bypass"]) ≠ .ok entries := by
  constructor
  · unfold Tier2Rule.ofSpelling?
    split
    · exact absurd rfl hne
    · rfl
  · intro entries h
    obtain ⟨e, -, he⟩ := validAllowlist_singleton_inv ((decodeAllowlistJson_ok_iff _ _).mp h)
    obtain ⟨hr, -, -, -⟩ := validAllowEntry_fields_inv he
    cases e.rule
    exact hne hr

theorem allowlist_refuses_all_tier1_rules :
    ∀ r ∈ allTier1RuleSpellings,
      Tier2Rule.ofSpelling? r = none ∧
      ∀ entries, decodeAllowlistJson (mkAllowlistJson [mkAllowEntryJson r "Good" "Extra" "attempted bypass"]) ≠ .ok entries := by
  intro r hr
  apply allowlist_refuses_non_tier2_rule
  simp only [allTier1RuleSpellings, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def forbiddenWildcardSpellings : List String :=
  ["*", "Foo.*", "Foo.+", "Foo.?", "Foo..Bar", ".Foo", "Foo.", "", "Foo/Bar", "Foo Bar"]

theorem allowlist_refuses_wildcards :
    ∀ s ∈ forbiddenWildcardSpellings,
      parseExactModuleName s = none ∧
      (∀ entries, decodeAllowlistJson (mkAllowlistJson [mkAllowEntryJson "RG3010" s "Extra" "wildcard module"]) ≠ .ok entries) ∧
      (∀ entries, decodeAllowlistJson (mkAllowlistJson [mkAllowEntryJson "RG3010" "Good" s "wildcard imported"]) ≠ .ok entries) := by
  intro s hs
  have hnone : parseExactModuleName s = none := by
    simp only [forbiddenWildcardSpellings, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hnone, fun entries h => ?_, fun entries h => ?_⟩
  · obtain ⟨e, -, he⟩ := validAllowlist_singleton_inv ((decodeAllowlistJson_ok_iff _ _).mp h)
    obtain ⟨-, hm, -, -⟩ := validAllowEntry_fields_inv he
    rw [hnone] at hm
    cases hm
  · obtain ⟨e, -, he⟩ := validAllowlist_singleton_inv ((decodeAllowlistJson_ok_iff _ _).mp h)
    obtain ⟨-, -, hi, -⟩ := validAllowEntry_fields_inv he
    rw [hnone] at hi
    cases hi

theorem allowlist_refuses_blank_reason :
    ∀ r ∈ ["", "   ", "\t\n"],
      isNonBlank r = false ∧
      ∀ entries, decodeAllowlistJson (mkAllowlistJson [mkAllowEntryJson "RG3010" "Good" "Extra" r]) ≠ .ok entries := by
  intro r hr
  have hblank : isNonBlank r = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  refine ⟨hblank, fun entries h => ?_⟩
  obtain ⟨e, -, he⟩ := validAllowlist_singleton_inv ((decodeAllowlistJson_ok_iff _ _).mp h)
  obtain ⟨-, -, -, hrea⟩ := validAllowEntry_fields_inv he
  have hnb := e.reasonNonBlank
  rw [← hrea, hblank] at hnb
  cases hnb

theorem allowlist_refuses_unknown_top_key :
    ∀ entries,
      decodeAllowlistJson (Json.mkObj [
        ("schema_version", .num (JsonNumber.fromNat 1)),
        ("allow", .arr #[]),
        ("extra", .bool true)]) ≠ .ok entries := by
  intro entries h
  have hd : decodeAllowlistJson (Json.mkObj [
      ("schema_version", .num (JsonNumber.fromNat 1)),
      ("allow", .arr #[]),
      ("extra", .bool true)]) = .error "allowlist contains unknown top-level JSON key" := rfl
  rw [hd] at h
  cases h

theorem allowlist_refuses_unknown_entry_key :
    ∀ entries,
      decodeAllowlistJson (mkAllowlistJson [
        Json.mkObj [
          ("rule", .str "RG3010"),
          ("module", .str "Good"),
          ("imported", .str "Extra"),
          ("reason", .str "Barrel root."),
          ("extra", .bool true)]]) ≠ .ok entries := by
  intro entries h
  have hd : decodeAllowlistJson (mkAllowlistJson [
      Json.mkObj [
        ("rule", .str "RG3010"),
        ("module", .str "Good"),
        ("imported", .str "Extra"),
        ("reason", .str "Barrel root."),
        ("extra", .bool true)]]) = .error "allowlist entry contains unknown JSON key" := rfl
  rw [hd] at h
  cases h

theorem allowlist_refuses_duplicate_entry :
    ∀ entries,
      decodeAllowlistJson (mkAllowlistJson [
        mkAllowEntryJson "RG3010" "Good" "Extra" "First reason.",
        mkAllowEntryJson "RG3010" "Good" "Extra" "Second reason."]) ≠ .ok entries := by
  intro entries h
  obtain ⟨kvs, heq, -, -, -, items, hallow, hrel, hnodup⟩ := (decodeAllowlistJson_ok_iff _ _).mp h
  cases heq
  change some (Json.arr #[
      mkAllowEntryJson "RG3010" "Good" "Extra" "First reason.",
      mkAllowEntryJson "RG3010" "Good" "Extra" "Second reason."]) = some (Json.arr items) at hallow
  cases hallow
  cases hrel with
  | cons h1 hrest =>
    cases hrest with
    | cons h2 hnil =>
      cases hnil with
      | nil =>
        rename_i e1 e2
        obtain ⟨-, hm1, hi1, -⟩ := validAllowEntry_fields_inv h1
        obtain ⟨-, hm2, hi2, -⟩ := validAllowEntry_fields_inv h2
        have hm : e1.module = e2.module := Option.some.inj (hm1.symm.trans hm2)
        have hi : e1.imported = e2.imported := Option.some.inj (hi1.symm.trans hi2)
        have hkeq : (e1.rule, e1.module, e1.imported) = (e2.rule, e2.module, e2.imported) := by
          cases e1.rule; cases e2.rule; simp only [hm, hi]
        simp [hkeq] at hnodup

theorem allowlist_refuses_bad_schema_version :
    ∀ j ∈ [
      Json.mkObj [("schema_version", .num (JsonNumber.fromNat 0)), ("allow", .arr #[])],
      Json.mkObj [("schema_version", .num (JsonNumber.fromNat 2)), ("allow", .arr #[])],
      Json.mkObj [("schema_version", .str "1"), ("allow", .arr #[])]],
      ∀ entries, decodeAllowlistJson j ≠ .ok entries := by
  intro j hj entries h
  obtain ⟨kvs, heq, -, -, hsv, -⟩ := (decodeAllowlistJson_ok_iff _ _).mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · cases heq
    change some (Json.num (JsonNumber.fromNat 0)) = some (Json.num (JsonNumber.fromNat 1)) at hsv
    cases hsv
  · cases heq
    change some (Json.num (JsonNumber.fromNat 2)) = some (Json.num (JsonNumber.fromNat 1)) at hsv
    cases hsv
  · cases heq
    change some (Json.str "1") = some (Json.num (JsonNumber.fromNat 1)) at hsv
    cases hsv

theorem allowlist_admits_empty :
    decodeAllowlistJson (mkAllowlistJson []) = .ok [] := by
  rw [decodeAllowlistJson_ok_iff]
  refine ⟨_, rfl, by decide, ?_, rfl, #[], rfl, .nil, by decide⟩
  intro k
  change k ∈ ["allow", "schema_version"] ↔ k ∈ expectedAllowFileKeys
  simp only [expectedAllowFileKeys, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨Or.symm, Or.symm⟩

def validSampleAllowEntry : AllowEntry where
  rule := .rg3010
  module := `Good
  imported := `Extra
  reason := "Intentional barrel root."
  moduleExact := by decide
  importedExact := by decide
  reasonNonBlank := by decide

theorem allowlist_admits_valid_rg3010 :
    decodeAllowlistJson (mkAllowlistJson [mkAllowEntryJson "RG3010" "Good" "Extra" "Intentional barrel root."]) =
      .ok [validSampleAllowEntry] := by
  rw [decodeAllowlistJson_ok_iff]
  refine ⟨_, rfl, by decide, ?_, rfl, #[mkAllowEntryJson "RG3010" "Good" "Extra" "Intentional barrel root."],
    rfl, .cons ?_ .nil, by decide⟩
  · intro k
    change k ∈ ["allow", "schema_version"] ↔ k ∈ expectedAllowFileKeys
    simp only [expectedAllowFileKeys, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨Or.symm, Or.symm⟩
  · refine ⟨_, rfl, by decide, ?_, rfl, rfl,
      ⟨"Good", rfl, (parseExactModuleName_eq_some_iff _ _).mp rfl⟩,
      ⟨"Extra", rfl, (parseExactModuleName_eq_some_iff _ _).mp rfl⟩, rfl⟩
    intro k
    change k ∈ ["imported", "module", "reason", "rule"] ↔ k ∈ expectedAllowEntryKeys
    simp only [expectedAllowEntryKeys, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp

def allowlistRecord : IntentRecord (Json → Except String (List AllowEntry)) where
  shape := .function Json (fun _ => Except String (List AllowEntry))
  dom := []
  props := [
    ⟨"decodeAllowlistJson accepts a JSON value with entries iff ValidAllowlistJson holds",
      fun f => ∀ j entries, f j = .ok entries ↔ ValidAllowlistJson j entries⟩]
  vocab := [
    ⟨"valid closed-schema Tier-2 allowlist JSON", Json × List AllowEntry,
      fun p => ValidAllowlistJson p.1 p.2⟩]

theorem allowlist_meets_iff (f : Json → Except String (List AllowEntry)) :
    allowlistRecord.Meets f ↔ ∀ j entries, f j = .ok entries ↔ ValidAllowlistJson j entries := by
  simp [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, allowlistRecord]

theorem allowlist_meets : allowlistRecord.Meets decodeAllowlistJson :=
  (allowlist_meets_iff _).mpr decodeAllowlistJson_ok_iff

theorem allowlist_o2 : O2 allowlistRecord := by
  rw [o2_correct]
  refine ⟨⟨decodeAllowlistJson, by simp [allowlistRecord]⟩, ?_⟩
  intro p hp
  simp only [allowlistRecord, List.mem_singleton] at hp
  subst hp
  exact ⟨(mkAllowlistJson [], []), (decodeAllowlistJson_ok_iff _ _).mp allowlist_admits_empty⟩

theorem allowlist_o2Run : O2Run allowlistRecord :=
  o2Run_of_meets allowlist_meets

theorem allowlist_always_error_fails :
    ¬ allowlistRecord.Meets (fun _ => .error "always refuse") := by
  rw [allowlist_meets_iff]
  intro h
  have hv := (decodeAllowlistJson_ok_iff _ _).mp allowlist_admits_empty
  have hok := (h (mkAllowlistJson []) []).mpr hv
  cases hok

theorem allowlist_always_empty_fails :
    ¬ allowlistRecord.Meets (fun _ => .ok []) := by
  rw [allowlist_meets_iff]
  intro h
  have hv := (h .null []).mp rfl
  obtain ⟨_, heq, _⟩ := hv
  cases heq

theorem allowlist_o3 : O3 allowlistRecord := by
  rw [o3_correct]
  intro p hp
  simp only [allowlistRecord, List.mem_singleton] at hp
  subst hp
  exact ⟨fun _ => .error "always refuse", by simpa [allowlist_meets_iff] using allowlist_always_error_fails⟩

theorem allowlist_o4 : O4 allowlistRecord := o4_function _ rfl

theorem tier2RuleSpellings_eq_registry :
    tier2RuleSpellings = (Regula.Closed.registry.filter (fun r => r.tier == .tier2)).map (·.spelling) :=
  Regula.Closed.tier2RuleSpellings_eq_registry

theorem tier1_not_in_tier2 :
    ∀ r ∈ Regula.Closed.registry, r.tier = .tier1 → r.spelling ∉ tier2RuleSpellings :=
  Regula.Closed.tier1_not_in_tier2

theorem reserved_not_in_tier2 :
    ∀ s ∈ Regula.Closed.reservedSpellings, s ∉ tier2RuleSpellings :=
  Regula.Closed.reserved_not_in_tier2

theorem allowlist_o5 : O5 allowlistRecord .widest := o5_widest _

end RegulaSpecification.Allowlist
