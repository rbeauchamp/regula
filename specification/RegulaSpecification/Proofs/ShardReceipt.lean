module

public import Regula.Language
public import Regula.VerifyShards
public import RegulaSpecification.Proofs.ReplayPartition
import all Init.Data.List.SplitOn.Basic
import all Init.Data.Nat.ToString
import all Init.Data.Repr
import all Init.System.IO
import all Init.System.ST
import all Lean.Data.Json.Basic
import all Regula.Input
import all Regula.Language
import all Regula.ReplayPartition
import all Regula.Sha256
import all Regula.ShardReceipt
import all Regula.Verdict
import all Regula.VerifyShards
import all Std.Data.TreeMap.Raw.Lemmas
import all Std.Data.TreeMap.Raw.WF

@[expose] public section

namespace RegulaSpecification.ShardReceipt

open Lean (ConstantInfo Json JsonNumber Name)
open LeanIntent
open Regula.Closed (Profile Verdict detailText pinnedLean)
open Regula.ReplayPartition (Batch ReplayPlan buildSpine selectShardWork shardSelects verifyBatch)
open Regula.Sha256 (isHex64 isLowerHexChar)
open Regula.ShardReceipt

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.imp {α β : Type} {R S : α → β → Prop}
    (himp : ∀ a b, R a b → S a b) {as : List α} {bs : List β}
    (h : ListRel R as bs) : ListRel S as bs := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (himp _ _ hr) ih

theorem keysUnique_iff_nodup : ∀ xs : List String, keysUnique xs = true ↔ xs.Nodup
  | [] => by simp [keysUnique]
  | k :: rest => by
    simp [keysUnique, keysUnique_iff_nodup rest]

theorem expectedReceiptKeys_nodup : expectedReceiptKeys.Nodup := by
  decide

theorem expectedReceiptKeys_length : expectedReceiptKeys.length = 18 := by
  rfl

theorem isHex64_iff (s : String) :
    isHex64 s = true ↔
      s.toList.length = 64 ∧ ∀ c ∈ s.toList, ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f') := by
  unfold isHex64 isLowerHexChar
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

def ValidReceiptObject (j : Json) (r : Regula.ShardReceipt.Receipt) : Prop :=
  ∃ kvs, j = .obj kvs ∧
    let pairs := kvs.toList
    (pairs.map (·.1)).Nodup ∧
    (∀ k, k ∈ pairs.map (·.1) ↔ k ∈ expectedReceiptKeys) ∧
    pairs.lookup "schema_version" = some (.num (JsonNumber.fromNat r.schemaVersion)) ∧
    pairs.lookup "regula_version" = some (.str r.regulaVersion) ∧
    pairs.lookup "lean_version" = some (.str r.leanVersion) ∧
    pairs.lookup "lean_githash" = some (.str r.leanGithash) ∧
    pairs.lookup "route" = some (.str r.route) ∧
    pairs.lookup "profile" = some (.str r.profile) ∧
    pairs.lookup "subject_dir" = some (.str r.subjectDir) ∧
    pairs.lookup "claimed_module_count" = some (.num (JsonNumber.fromNat r.claimedModuleCount)) ∧
    pairs.lookup "claimed_constant_count" = some (.num (JsonNumber.fromNat r.claimedConstantCount)) ∧
    pairs.lookup "claimed_modules_digest" = some (.str r.claimedModulesDigest) ∧
    pairs.lookup "env_table_digest" = some (.str r.envTableDigest) ∧
    pairs.lookup "chunk_plan_digest" = some (.str r.chunkPlanDigest) ∧
    pairs.lookup "total_units" = some (.num (JsonNumber.fromNat r.totalUnits)) ∧
    pairs.lookup "total_batches" = some (.num (JsonNumber.fromNat r.totalBatches)) ∧
    pairs.lookup "shard_index" = some (.num (JsonNumber.fromNat r.shardIndex)) ∧
    pairs.lookup "shard_count" = some (.num (JsonNumber.fromNat r.shardCount)) ∧
    pairs.lookup "checked_batch_count" = some (.num (JsonNumber.fromNat r.checkedBatchCount)) ∧
    pairs.lookup "verdict" = some (.str r.verdict)

theorem decodeNatField_ok_iff (pairs : List (String × Json)) (key : String) (n : Nat) :
    decodeNatField pairs key = .ok n ↔ pairs.lookup key = some (.num (JsonNumber.fromNat n)) := by
  unfold decodeNatField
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
              some (Json.num { mantissa := Int.ofNat m, exponent := 0 }) = some (Json.num (JsonNumber.fromNat n))
            simp only [JsonNumber.fromNat, Option.some.injEq, Json.num.injEq,
              JsonNumber.mk.injEq, and_true, Except.ok.injEq]
            exact ⟨congrArg Int.ofNat, Int.ofNat.inj⟩
          | succ e =>
            simp [JsonNumber.fromNat]
        | negSucc m =>
          simp [JsonNumber.fromNat]
    | null | bool _ | str _ | arr _ | obj _ =>
      simp

theorem decodeStrField_ok_iff (pairs : List (String × Json)) (key : String) (s : String) :
    decodeStrField pairs key = .ok s ↔ pairs.lookup key = some (.str s) := by
  unfold decodeStrField
  cases h : pairs.lookup key with
  | none => simp
  | some v =>
    cases v <;> simp

theorem mem_map_fst_of_lookup {α β : Type} [BEq α] [LawfulBEq α]
    {pairs : List (α × β)} {k : α} {v : β} (h : pairs.lookup k = some v) :
    k ∈ pairs.map (·.1) := by
  induction pairs with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    simp only [List.lookup] at h
    cases hbeq : (k == p.1) with
    | true =>
      have hk : k = p.1 := beq_iff_eq.mp hbeq
      subst hk
      exact List.mem_cons_self ..
    | false =>
      rw [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_eq_some_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {pairs : List (α × β)} (hnd : (pairs.map (·.1)).Nodup) {k : α} {v : β}
    (hmem : (k, v) ∈ pairs) : pairs.lookup k = some v := by
  induction pairs with
  | nil => cases hmem
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup]
    rcases List.mem_cons.mp hmem with heq | hmem
    · cases heq
      simp
    · have hne : k ≠ p.1 := by
        intro hEq
        subst hEq
        exact hnd.1 (List.mem_map.mpr ⟨(p.1, v), hmem, rfl⟩)
      have hbf : (k == p.1) = false := beq_false_of_ne hne
      rw [hbf]
      exact ih hnd.2 hmem

theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.length = ys.length := by
  have hle : ∀ {as bs : List α}, as.Nodup → (∀ a ∈ as, a ∈ bs) → as.length ≤ bs.length := by
    intro as
    induction as with
    | nil => intro _ _ _; simp
    | cons a rest ih =>
      intro bs hnd hsub
      rw [List.nodup_cons] at hnd
      have ha : a ∈ bs := hsub a (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x ∈ bs.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hlen := ih hnd.2 hrest
      have hbl : (bs.erase a).length + 1 = bs.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < bs.length := List.length_pos_of_mem ha
        omega
      have hcons : (a :: rest).length = rest.length + 1 := rfl
      omega
  have h1 := hle hx (fun a ha => (hiff a).mp ha)
  have h2 := hle hy (fun a ha => (hiff a).mpr ha)
  omega

theorem except_bind_ok_iff {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem decodeReceiptJson_ok_iff (j : Json) (r : Regula.ShardReceipt.Receipt) :
    decodeReceiptJson j = .ok r ↔ ValidReceiptObject j r := by
  unfold decodeReceiptJson
  cases j with
  | null | bool _ | num _ | str _ | arr _ =>
    simp [ValidReceiptObject]
  | obj kvs =>
    dsimp only
    constructor
    · intro h
      by_cases hku : keysUnique (kvs.toList.map (·.1)) = true
      · simp only [hku, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hall : (kvs.toList.map (·.1)).all (expectedReceiptKeys.contains ·) = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlen : (kvs.toList.map (·.1)).length = expectedReceiptKeys.length
          · have hne : ((kvs.toList.map (·.1)).length != expectedReceiptKeys.length) = false := by
              rw [hlen]; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            simp only [except_bind_ok_iff, decodeNatField_ok_iff, decodeStrField_ok_iff,
              Except.ok.injEq] at h
            rcases h with ⟨sv, hsv, rv, hrv, lv, hlv, lg, hlg, rt, hrt, pr, hpr, sd, hsd,
              cmc, hcmc, ccc, hccc, cmd, hcmd, etd, het, cpd, hcpd, tu, htu, tb, htb,
              si, hsi, sc, hsc, cbc, hcbc, vd, hvd, rfl⟩
            refine ⟨kvs, rfl, (keysUnique_iff_nodup _).mp hku, ?_,
              hsv, hrv, hlv, hlg, hrt, hpr, hsd, hcmc, hccc, hcmd, het, hcpd, htu, htb,
              hsi, hsc, hcbc, hvd⟩
            intro k
            constructor
            · intro hk
              have hcont := (List.all_eq_true.mp hall) k hk
              exact List.contains_iff_mem.mp hcont
            · intro hk
              simp only [expectedReceiptKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact mem_map_fst_of_lookup hsv
              · exact mem_map_fst_of_lookup hrv
              · exact mem_map_fst_of_lookup hlv
              · exact mem_map_fst_of_lookup hlg
              · exact mem_map_fst_of_lookup hrt
              · exact mem_map_fst_of_lookup hpr
              · exact mem_map_fst_of_lookup hsd
              · exact mem_map_fst_of_lookup hcmc
              · exact mem_map_fst_of_lookup hccc
              · exact mem_map_fst_of_lookup hcmd
              · exact mem_map_fst_of_lookup het
              · exact mem_map_fst_of_lookup hcpd
              · exact mem_map_fst_of_lookup htu
              · exact mem_map_fst_of_lookup htb
              · exact mem_map_fst_of_lookup hsi
              · exact mem_map_fst_of_lookup hsc
              · exact mem_map_fst_of_lookup hcbc
              · exact mem_map_fst_of_lookup hvd
          · have hne : ((kvs.toList.map (·.1)).length != expectedReceiptKeys.length) = true := by
              rw [bne_iff_ne]; exact hlen
            simp only [hne, ↓reduceIte] at h
            cases h
        · have hf : (kvs.toList.map (·.1)).all (expectedReceiptKeys.contains ·) = false := by
            cases h0 : (kvs.toList.map (·.1)).all (expectedReceiptKeys.contains ·) <;> simp_all
          simp only [hf, Bool.not_false, ↓reduceIte] at h
          cases h
      · have hf : keysUnique (kvs.toList.map (·.1)) = false := by
          cases h0 : keysUnique (kvs.toList.map (·.1)) <;> simp_all
        simp only [hf, Bool.not_false, ↓reduceIte] at h
        cases h
    · rintro ⟨kvs', heq, hnd, hiff, hsv, hrv, hlv, hlg, hrt, hpr, hsd, hcmc, hccc, hcmd,
        het, hcpd, htu, htb, hsi, hsc, hcbc, hvd⟩
      cases heq
      have hku : keysUnique (kvs.toList.map (·.1)) = true := (keysUnique_iff_nodup _).mpr hnd
      have hall : (kvs.toList.map (·.1)).all (expectedReceiptKeys.contains ·) = true := by
        rw [List.all_eq_true]
        intro k hk
        exact List.contains_iff_mem.mpr ((hiff k).mp hk)
      have hlen : (kvs.toList.map (·.1)).length = expectedReceiptKeys.length :=
        nodup_length_eq_of_iff hnd expectedReceiptKeys_nodup hiff
      have hne : ((kvs.toList.map (·.1)).length != expectedReceiptKeys.length) = false := by
        rw [hlen]; rfl
      simp only [hku, hall, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [except_bind_ok_iff, decodeNatField_ok_iff, decodeStrField_ok_iff, Except.ok.injEq]
      cases r
      exact ⟨_, hsv, _, hrv, _, hlv, _, hlg, _, hrt, _, hpr, _, hsd, _, hcmc, _, hccc,
        _, hcmd, _, het, _, hcpd, _, htu, _, htb, _, hsi, _, hsc, _, hcbc, _, hvd, rfl⟩

theorem treeMap_toList_keys_nodup {t : Std.TreeMap.Raw String Json compare} (hwf : t.WF) :
    (t.toList.map (·.1)).Nodup := by
  have hp := Std.TreeMap.Raw.distinct_keys_toList hwf
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact hp.imp fun h hEq => h (by rw [hEq]; exact Std.ReflCmp.compare_self)

theorem treeMap_ofList_lookup {l : List (String × Json)}
    (hnd : (l.map (·.1)).Nodup) {k : String} {v : Json} (hmem : (k, v) ∈ l) :
    (Std.TreeMap.Raw.ofList l compare).toList.lookup k = some v := by
  have hwf : (Std.TreeMap.Raw.ofList l compare).WF := Std.TreeMap.Raw.WF.ofList
  have hpair : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have hpw := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
    exact hpw.imp fun hne heq => hne (Std.LawfulEqCmp.eq_of_compare heq)
  have hget : (Std.TreeMap.Raw.ofList l compare)[k]? = some v :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self hpair hmem
  have hmemToList : (k, v) ∈ (Std.TreeMap.Raw.ofList l compare).toList :=
    (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mpr hget
  exact lookup_eq_some_of_nodup (treeMap_toList_keys_nodup hwf) hmemToList

theorem treeMap_ofList_keys_iff {l : List (String × Json)} (k : String) :
    k ∈ (Std.TreeMap.Raw.ofList l compare).toList.map (·.1) ↔ k ∈ l.map (·.1) := by
  have hwf : (Std.TreeMap.Raw.ofList l compare).WF := Std.TreeMap.Raw.WF.ofList
  constructor
  · intro hk
    obtain ⟨⟨k', v⟩, hmem, rfl⟩ := List.mem_map.mp hk
    have hget := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp hmem
    have hcontains : (Std.TreeMap.Raw.ofList l compare).contains k' = true :=
      (Std.TreeMap.Raw.contains_eq_isSome_getElem? hwf).trans (by simp [hget])
    rw [Std.TreeMap.Raw.contains_ofList] at hcontains
    exact List.contains_iff_mem.mp hcontains
  · intro hk
    have hcontains : (Std.TreeMap.Raw.ofList l compare).contains k = true := by
      rw [Std.TreeMap.Raw.contains_ofList]
      exact List.contains_iff_mem.mpr hk
    have hisSome : ((Std.TreeMap.Raw.ofList l compare)[k]?).isSome = true := by
      rw [← Std.TreeMap.Raw.contains_eq_isSome_getElem? hwf]
      exact hcontains
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hisSome
    have hmem := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mpr hv
    exact List.mem_map.mpr ⟨(k, v), hmem, rfl⟩

def receiptPairs (r : Regula.ShardReceipt.Receipt) : List (String × Json) := [
  ("schema_version", Json.num (JsonNumber.fromNat r.schemaVersion)),
  ("regula_version", Json.str r.regulaVersion),
  ("lean_version", Json.str r.leanVersion),
  ("lean_githash", Json.str r.leanGithash),
  ("route", Json.str r.route),
  ("profile", Json.str r.profile),
  ("subject_dir", Json.str r.subjectDir),
  ("claimed_module_count", Json.num (JsonNumber.fromNat r.claimedModuleCount)),
  ("claimed_constant_count", Json.num (JsonNumber.fromNat r.claimedConstantCount)),
  ("claimed_modules_digest", Json.str r.claimedModulesDigest),
  ("env_table_digest", Json.str r.envTableDigest),
  ("chunk_plan_digest", Json.str r.chunkPlanDigest),
  ("total_units", Json.num (JsonNumber.fromNat r.totalUnits)),
  ("total_batches", Json.num (JsonNumber.fromNat r.totalBatches)),
  ("shard_index", Json.num (JsonNumber.fromNat r.shardIndex)),
  ("shard_count", Json.num (JsonNumber.fromNat r.shardCount)),
  ("checked_batch_count", Json.num (JsonNumber.fromNat r.checkedBatchCount)),
  ("verdict", Json.str r.verdict)
]

theorem decodeReceiptJson_mkObj_receiptPairs (r : Regula.ShardReceipt.Receipt) :
    decodeReceiptJson (Json.mkObj (receiptPairs r)) = .ok r := by
  rw [decodeReceiptJson_ok_iff]
  have hto : Json.mkObj (receiptPairs r) = .obj (Std.TreeMap.Raw.ofList (receiptPairs r) compare) := rfl
  rw [hto]
  have hkeysEq : (receiptPairs r).map (·.1) = expectedReceiptKeys := rfl
  have hnd : ((receiptPairs r).map (·.1)).Nodup := hkeysEq ▸ expectedReceiptKeys_nodup
  refine ⟨Std.TreeMap.Raw.ofList (receiptPairs r) compare, rfl,
    treeMap_toList_keys_nodup Std.TreeMap.Raw.WF.ofList,
    fun k => (treeMap_ofList_keys_iff k).trans (by rw [hkeysEq]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact treeMap_ofList_lookup hnd (by simp [receiptPairs])

def ReceiptValidFor (expectedProfile : Profile) (expectedK : Nat) (route : ShardRoute)
    (r0 r : Regula.ShardReceipt.Receipt) : Prop :=
  r.schemaVersion = schemaVersion ∧
  (r.leanVersion, r.leanGithash) = pinnedLean ∧
  r.regulaVersion = expectedRegulaVersion ∧
  r.profile = expectedProfile.spelling ∧
  r.verdict = Verdict.pass.label ∧
  r.route = route.spelling ∧
  r.shardCount = expectedK ∧
  r.shardIndex < expectedK ∧
  isHex64 r.claimedModulesDigest = true ∧
  isHex64 r.envTableDigest = true ∧
  isHex64 r.chunkPlanDigest = true ∧
  r.claimedModuleCount = r0.claimedModuleCount ∧
  r.claimedConstantCount = r0.claimedConstantCount ∧
  r.claimedModulesDigest = r0.claimedModulesDigest ∧
  r.envTableDigest = r0.envTableDigest ∧
  r.chunkPlanDigest = r0.chunkPlanDigest ∧
  r.totalUnits = r0.totalUnits ∧
  r.totalBatches = r0.totalBatches ∧
  r.checkedBatchCount = expectedCheckedBatches r.shardIndex expectedK r0.totalBatches

theorem shardRoute_ofSpelling?_iff (s : String) (rt : ShardRoute) :
    ShardRoute.ofSpelling? s = some rt ↔ s = rt.spelling := by
  cases rt with
  | proof =>
    unfold ShardRoute.ofSpelling? ShardRoute.spelling
    split <;> simp_all
  | outOfTreeProof =>
    unfold ShardRoute.ofSpelling? ShardRoute.spelling
    split <;> simp_all

private theorem ite_prop_error_ok_iff {ε α : Type} (P : Prop) [Decidable P] (err : ε)
    (e : Except ε α) (v : α) :
    (if P then Except.error err else e) = .ok v ↔ ¬ P ∧ e = .ok v := by
  by_cases h : P <;> simp [h]

theorem receiptConsistentWith_ok_iff (expectedProfile : Profile) (expectedK : Nat)
    (route : ShardRoute) (r0 r : Regula.ShardReceipt.Receipt)
    (hr0 : ShardRoute.ofSpelling? r0.route = some route) :
    receiptConsistentWith expectedProfile expectedK r0 r = .ok () ↔
      ReceiptValidFor expectedProfile expectedK route r0 r := by
  have hrt0 : r0.route = route.spelling := (shardRoute_ofSpelling?_iff _ _).mp hr0
  unfold receiptConsistentWith ReceiptValidFor
  rw [← hrt0]
  repeat rw [ite_prop_error_ok_iff]
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false',
    bne_eq_false_iff_eq, Nat.not_le, and_assoc, and_true]

theorem mapM_except_ok_iff {ε α β : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β),
      xs.mapM f = .ok ys ↔ ListRel (fun x y => f x = .ok y) xs ys
  | [], [] => by
    constructor
    · intro _; exact .nil
    · intro _; rfl
  | [], _ :: _ => by
    constructor
    · intro h; cases h
    · intro h; cases h
  | _ :: _, [] => by
    constructor
    · intro h
      rw [List.mapM_cons, except_bind_ok_iff] at h
      rcases h with ⟨_, _, h2⟩
      rw [except_bind_ok_iff] at h2
      rcases h2 with ⟨_, _, h3⟩
      cases h3
    · intro h; cases h
  | x :: xs, y :: ys => by
    rw [List.mapM_cons, except_bind_ok_iff]
    constructor
    · rintro ⟨y', hy', hrest⟩
      rw [except_bind_ok_iff] at hrest
      rcases hrest with ⟨ys', hys', heq⟩
      cases heq
      exact .cons hy' ((mapM_except_ok_iff f xs ys).mp hys')
    · intro h
      cases h with
      | cons hy hys =>
        refine ⟨y, hy, ?_⟩
        rw [except_bind_ok_iff]
        exact ⟨ys, (mapM_except_ok_iff f xs ys).mpr hys, rfl⟩

theorem mapM_unit_ok_iff {ε α : Type} (f : α → Except ε Unit) (xs : List α) :
    (∃ us, xs.mapM f = .ok us) ↔ ∀ x ∈ xs, f x = .ok () := by
  constructor
  · rintro ⟨us, hus⟩ x hx
    have hrel := (mapM_except_ok_iff f xs us).mp hus
    clear hus
    induction hrel with
    | nil => cases hx
    | cons hhead _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · cases ‹Unit›; exact hhead
      · exact ih hx
  · intro hall
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x rest ih =>
      obtain ⟨us, hus⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      refine ⟨() :: us, ?_⟩
      rw [List.mapM_cons, except_bind_ok_iff]
      refine ⟨(), hall x (List.mem_cons_self ..), ?_⟩
      rw [except_bind_ok_iff]
      exact ⟨us, hus, rfl⟩

theorem shardIndicesBijective_iff (expectedK : Nat) (receipts : List Regula.ShardReceipt.Receipt) :
    shardIndicesBijective expectedK receipts = true ↔
      ∀ s < expectedK, receipts.countP (fun r => r.shardIndex == s) = 1 := by
  unfold shardIndicesBijective
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]

def ValidShardReceipts (expectedProfile : Profile) (expectedK : Nat)
    (receipts : List Regula.ShardReceipt.Receipt) (v : VerifiedShards) : Prop :=
  0 < expectedK ∧
  expectedK ≤ maxShardCount ∧
  receipts.length = expectedK ∧
  ∃ r0 rest,
    receipts = r0 :: rest ∧
    ShardRoute.ofSpelling? r0.route = some v.route ∧
    (∀ r ∈ receipts, ReceiptValidFor expectedProfile expectedK v.route r0 r) ∧
    (∀ s < expectedK, receipts.countP (fun r => r.shardIndex == s) = 1) ∧
    (receipts.map (·.checkedBatchCount)).sum = r0.totalBatches ∧
    v.profile = expectedProfile ∧
    v.shardCount = expectedK ∧
    v.envTableDigest = r0.envTableDigest ∧
    v.claimedModuleCount = r0.claimedModuleCount ∧
    v.claimedConstantCount = r0.claimedConstantCount ∧
    v.totalUnits = r0.totalUnits ∧
    v.totalBatches = r0.totalBatches

theorem verifyDecodedReceipts_ok_iff (expectedProfile : Profile) (expectedK : Nat)
    (receipts : List Regula.ShardReceipt.Receipt) (v : VerifiedShards) :
    verifyDecodedReceipts expectedProfile expectedK receipts = .ok v ↔
      ValidShardReceipts expectedProfile expectedK receipts v := by
  unfold verifyDecodedReceipts ValidShardReceipts
  by_cases hrange : expectedK = 0 ∨ maxShardCount < expectedK
  · have hcond : (expectedK == 0 || expectedK > maxShardCount) = true := by
      rcases hrange with rfl | hgt
      · simp
      · simp [hgt]
    simp only [hcond, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hpos, hle, _⟩; omega
  · have hpos : 0 < expectedK := by omega
    have hle : expectedK ≤ maxShardCount := by omega
    have hcond : (expectedK == 0 || expectedK > maxShardCount) = false := by
      simp [Nat.ne_of_gt hpos, Nat.not_lt.mpr hle]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : receipts.length = expectedK
    · have hne : (receipts.length != expectedK) = false := by simp [hlen]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases receipts with
      | nil =>
        simp at hlen
        omega
      | cons r0 rest =>
        dsimp only
        cases hrt : ShardRoute.ofSpelling? r0.route with
        | none =>
          dsimp only
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, r0', rest', heq, hrt', _⟩
            cases heq
            rw [hrt] at hrt'
            cases hrt'
        | some route =>
          dsimp only
          constructor
          · intro h
            rw [except_bind_ok_iff] at h
            obtain ⟨us, hus, htail⟩ := h
            have hall := (mapM_unit_ok_iff (receiptConsistentWith expectedProfile expectedK r0)
              (r0 :: rest)).mp ⟨us, hus⟩
            by_cases hbij : shardIndicesBijective expectedK (r0 :: rest) = true
            · simp only [hbij, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail
              by_cases hsum : ((r0 :: rest).map (·.checkedBatchCount)).sum = r0.totalBatches
              · have hns : (((r0 :: rest).map (·.checkedBatchCount)).sum != r0.totalBatches) = false := by
                  rw [hsum, bne_self_eq_false]
                simp only [hns, Bool.false_eq_true, ↓reduceIte] at htail
                cases htail
                refine ⟨hpos, hle, hlen, r0, rest, rfl, hrt, ?_,
                  (shardIndicesBijective_iff expectedK (r0 :: rest)).mp hbij, hsum,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                intro r hr
                exact (receiptConsistentWith_ok_iff expectedProfile expectedK route r0 r hrt).mp (hall r hr)
              · have hns : (((r0 :: rest).map (·.checkedBatchCount)).sum != r0.totalBatches) = true := by
                  rw [bne_iff_ne]; exact hsum
                simp only [hns, ↓reduceIte] at htail
                cases htail
            · have hbf : shardIndicesBijective expectedK (r0 :: rest) = false := by
                cases h0 : shardIndicesBijective expectedK (r0 :: rest) <;> simp_all
              simp only [hbf, Bool.not_false, ↓reduceIte] at htail
              cases htail
          · rintro ⟨_, _, _, r0', rest', heq, hrt', hall, hbij, hsum, hpr, hsc, het, hcm, hcc, htu, htb⟩
            cases heq
            rw [hrt] at hrt'
            have hrEq : route = v.route := Option.some.inj hrt'
            have hcons : ∀ r ∈ (r0 :: rest), receiptConsistentWith expectedProfile expectedK r0 r = .ok () := by
              intro r hr
              exact (receiptConsistentWith_ok_iff expectedProfile expectedK route r0 r hrt).mpr
                (hrEq ▸ hall r hr)
            obtain ⟨us, hus⟩ := (mapM_unit_ok_iff (receiptConsistentWith expectedProfile expectedK r0)
              (r0 :: rest)).mpr hcons
            rw [except_bind_ok_iff]
            refine ⟨us, hus, ?_⟩
            have hbijT : shardIndicesBijective expectedK (r0 :: rest) = true :=
              (shardIndicesBijective_iff expectedK (r0 :: rest)).mpr hbij
            have hns : (((r0 :: rest).map (·.checkedBatchCount)).sum != r0.totalBatches) = false := by
              rw [hsum, bne_self_eq_false]
            simp only [hbijT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hns]
            cases v
            simp_all
    · have hne : (receipts.length != expectedK) = true := by simp [hlen]
      simp only [hne, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hl, _⟩; exact absurd hl hlen

def ValidShardJsonSet (expectedProfile : Profile) (expectedK : Nat)
    (jsons : List Json) (v : VerifiedShards) : Prop :=
  ∃ receipts,
    ListRel ValidReceiptObject jsons receipts ∧
    ValidShardReceipts expectedProfile expectedK receipts v

theorem verifyShardReceiptsJson_ok_iff (expectedProfile : Profile) (expectedK : Nat)
    (jsons : List Json) (v : VerifiedShards) :
    verifyShardReceiptsJson expectedProfile expectedK jsons = .ok v ↔
      ValidShardJsonSet expectedProfile expectedK jsons v := by
  unfold verifyShardReceiptsJson ValidShardJsonSet
  rw [except_bind_ok_iff]
  constructor
  · rintro ⟨receipts, hdec, hver⟩
    have hrel := (mapM_except_ok_iff decodeReceiptJson jsons receipts).mp hdec
    refine ⟨receipts, ?_, (verifyDecodedReceipts_ok_iff expectedProfile expectedK receipts v).mp hver⟩
    exact ListRel.imp (fun j r h => (decodeReceiptJson_ok_iff j r).mp h) hrel
  · rintro ⟨receipts, hrel, hver⟩
    refine ⟨receipts, ?_, (verifyDecodedReceipts_ok_iff expectedProfile expectedK receipts v).mpr hver⟩
    exact (mapM_except_ok_iff decodeReceiptJson jsons receipts).mpr
      (ListRel.imp (fun j r h => (decodeReceiptJson_ok_iff j r).mpr h) hrel)

theorem verifyShardReceiptsJson_map_mkObj_receiptPairs (expectedProfile : Profile) (expectedK : Nat)
    (rs : List Regula.ShardReceipt.Receipt) :
    verifyShardReceiptsJson expectedProfile expectedK (rs.map fun r => Json.mkObj (receiptPairs r)) =
      verifyDecodedReceipts expectedProfile expectedK rs := by
  have hdec : (rs.map fun r => Json.mkObj (receiptPairs r)).mapM decodeReceiptJson = .ok rs := by
    rw [mapM_except_ok_iff]
    induction rs with
    | nil => exact .nil
    | cons r rest ih => exact .cons (decodeReceiptJson_mkObj_receiptPairs r) ih
  unfold verifyShardReceiptsJson
  simp [bind, Except.bind, hdec]

theorem parseJsonList_ok_iff (raws : List String) (jsons : List Json) :
    raws.mapM (fun raw => match Json.parse raw with
      | .error e => Except.error s!"invalid receipt JSON: {e}"
      | .ok j => Except.ok j) = .ok jsons ↔
      ListRel (fun raw j => Json.parse raw = .ok j) raws jsons := by
  rw [mapM_except_ok_iff]
  constructor
  · intro h
    refine ListRel.imp (fun raw j hj => ?_) h
    cases hp : Json.parse raw with
    | error e => rw [hp] at hj; cases hj
    | ok j' => rw [hp] at hj; cases hj; rfl
  · intro h
    refine ListRel.imp (fun raw j hj => ?_) h
    rw [hj]

theorem verifyShardReceipts_ok_iff (expectedProfile : Profile) (expectedK : Nat)
    (rawReceipts : List String) (v : VerifiedShards) :
    verifyShardReceipts expectedProfile expectedK rawReceipts = .ok v ↔
      ∃ jsons,
        ListRel (fun raw j => Json.parse raw = .ok j) rawReceipts jsons ∧
        ValidShardJsonSet expectedProfile expectedK jsons v := by
  unfold verifyShardReceipts
  rw [except_bind_ok_iff]
  constructor
  · rintro ⟨jsons, hparse, hver⟩
    exact ⟨jsons, (parseJsonList_ok_iff rawReceipts jsons).mp hparse,
      (verifyShardReceiptsJson_ok_iff expectedProfile expectedK jsons v).mp hver⟩
  · rintro ⟨jsons, hparse, hver⟩
    exact ⟨jsons, (parseJsonList_ok_iff rawReceipts jsons).mpr hparse,
      (verifyShardReceiptsJson_ok_iff expectedProfile expectedK jsons v).mpr hver⟩

theorem validReceiptObject_unique {j : Json} {r₁ r₂ : Regula.ShardReceipt.Receipt}
    (h₁ : ValidReceiptObject j r₁) (h₂ : ValidReceiptObject j r₂) : r₁ = r₂ := by
  have hd₁ := (decodeReceiptJson_ok_iff j r₁).mpr h₁
  have hd₂ := (decodeReceiptJson_ok_iff j r₂).mpr h₂
  rw [hd₁] at hd₂
  exact Except.ok.inj hd₂

theorem validShardJsonSet_unique {p : Profile} {k : Nat} {js : List Json} {v₁ v₂ : VerifiedShards}
    (h₁ : ValidShardJsonSet p k js v₁) (h₂ : ValidShardJsonSet p k js v₂) : v₁ = v₂ := by
  have hv₁ := (verifyShardReceiptsJson_ok_iff p k js v₁).mpr h₁
  have hv₂ := (verifyShardReceiptsJson_ok_iff p k js v₂).mpr h₂
  rw [hv₁] at hv₂
  exact Except.ok.inj hv₂

private theorem mem_zipIdx_iff {α : Type} :
    ∀ (xs : List α) (start : Nat) (item : α) (idx : Nat),
      (item, idx) ∈ xs.zipIdx start ↔
        ∃ j : Nat, ∃ h : j < xs.length, idx = start + j ∧ xs[j] = item
  | [], _, _, _ => by simp
  | x :: rest, start, item, idx => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | hmem)
      · exact ⟨0, Nat.zero_lt_succ _, by omega, rfl⟩
      · obtain ⟨j, hj, hidx, hget⟩ := (mem_zipIdx_iff rest (start + 1) item idx).mp hmem
        exact ⟨j + 1, Nat.succ_lt_succ hj, by omega, hget⟩
    · rintro ⟨j, hj, hidx, hget⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hget
        exact .inl ⟨hget.symm, by omega⟩
      | succ j' =>
        simp only [List.getElem_cons_succ] at hget
        refine .inr ((mem_zipIdx_iff rest (start + 1) item idx).mpr
          ⟨j', Nat.lt_of_succ_lt_succ hj, by omega, hget⟩)

theorem selectShardWork_mem_iff (shardIdx shardCount : Nat)
    (work : Array (Lean.Kernel.Environment × Batch)) (p : Lean.Kernel.Environment × Batch) :
    p ∈ (selectShardWork shardIdx shardCount work).toList ↔
      ∃ idx : Nat, ∃ h : idx < work.size, shardSelects shardIdx shardCount idx = true ∧ work[idx] = p := by
  unfold selectShardWork
  have hstep : ∀ (xs : List ((Lean.Kernel.Environment × Batch) × Nat))
      (acc : Array (Lean.Kernel.Environment × Batch)),
      p ∈ (xs.foldl (init := acc) fun a (item, idx) =>
        if shardSelects shardIdx shardCount idx then a.push item else a).toList ↔
        p ∈ acc.toList ∨ ∃ item idx, (item, idx) ∈ xs ∧ shardSelects shardIdx shardCount idx = true ∧ item = p := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      rcases x with ⟨item, idx⟩
      simp only [List.foldl_cons]
      rw [ih]
      by_cases hs : shardSelects shardIdx shardCount idx = true
      · simp only [hs, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
        constructor
        · rintro ((hacc | rfl) | ⟨i, j, hm, hsel, rfl⟩)
          · exact .inl hacc
          · exact .inr ⟨p, idx, List.mem_cons_self .., hs, rfl⟩
          · exact .inr ⟨i, j, List.mem_cons_of_mem _ hm, hsel, rfl⟩
        · rintro (hacc | ⟨i, j, hm, hsel, rfl⟩)
          · exact .inl (.inl hacc)
          · rcases List.mem_cons.mp hm with heq | hm
            · cases heq; exact .inl (.inr rfl)
            · exact .inr ⟨i, j, hm, hsel, rfl⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (hacc | ⟨i, j, hm, hsel, rfl⟩)
          · exact .inl hacc
          · exact .inr ⟨i, j, List.mem_cons_of_mem _ hm, hsel, rfl⟩
        · rintro (hacc | ⟨i, j, hm, hsel, rfl⟩)
          · exact .inl hacc
          · rcases List.mem_cons.mp hm with heq | hm
            · cases heq; exact absurd hsel hs
            · exact .inr ⟨i, j, hm, hsel, rfl⟩
  rw [← Array.foldl_toList, hstep]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨item, idx, hmem, hsel, rfl⟩
    rw [Array.toList_zipIdx, mem_zipIdx_iff] at hmem
    obtain ⟨j, hj, hidx, hget⟩ := hmem
    have hjeq : idx = j := by omega
    subst hjeq
    exact ⟨idx, by simpa using hj, hsel, hget⟩
  · rintro ⟨idx, hlt, hsel, rfl⟩
    refine ⟨work[idx], idx, ?_, hsel, rfl⟩
    rw [Array.toList_zipIdx, mem_zipIdx_iff]
    exact ⟨idx, by simpa using hlt, by omega, rfl⟩

theorem selectShardWork_size (shardIdx shardCount : Nat)
    (work : Array (Lean.Kernel.Environment × Batch)) :
    (selectShardWork shardIdx shardCount work).size =
      expectedCheckedBatches shardIdx shardCount work.size := by
  unfold selectShardWork expectedCheckedBatches
  have hfold : ∀ (xs : List ((Lean.Kernel.Environment × Batch) × Nat))
      (acc : Array (Lean.Kernel.Environment × Batch)),
      (xs.foldl (init := acc) fun a (item, idx) =>
        if shardSelects shardIdx shardCount idx then a.push item else a).size =
        acc.size + (xs.map (·.2)).countP (shardSelects shardIdx shardCount) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      rcases x with ⟨item, idx⟩
      simp only [List.foldl_cons, List.map_cons, List.countP_cons]
      rw [ih]
      by_cases hs : shardSelects shardIdx shardCount idx = true
      · simp [hs]; omega
      · simp [hs]
  rw [← Array.foldl_toList, hfold]
  have hmap : (work.zipIdx.toList.map (·.2)) = List.range work.size := by
    have hzip : ∀ (xs : List (Lean.Kernel.Environment × Batch)) (start : Nat),
        (xs.zipIdx start).map (·.2) = (List.range xs.length).map (start + ·) := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro start
        simp only [List.zipIdx_cons, List.map_cons, ih (start + 1), List.length_cons,
          List.range_succ_eq_map, List.map_map]
        apply congrArg (List.cons start)
        apply List.map_congr_left
        intro a _
        simp only [Function.comp_def]
        omega
    rw [Array.toList_zipIdx, hzip]
    simp
  rw [hmap]
  simp

theorem sum_expectedCheckedBatches (shardCount totalBatches : Nat) (hk : 0 < shardCount) :
    ((List.range shardCount).map fun s => expectedCheckedBatches s shardCount totalBatches).sum =
      totalBatches := by
  unfold expectedCheckedBatches
  induction totalBatches with
  | zero =>
    have hzero : ∀ xs : List Nat, (xs.map fun _ => 0).sum = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ rest ih => simp [ih]
    simpa using hzero (List.range shardCount)
  | succ n ih =>
    have hrange : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    simp only [hrange, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
    have hsplit : ((List.range shardCount).map fun s =>
        (List.range n).countP (shardSelects s shardCount) +
          if shardSelects s shardCount n then 1 else 0).sum =
      ((List.range shardCount).map fun s => (List.range n).countP (shardSelects s shardCount)).sum +
      ((List.range shardCount).map fun s => if shardSelects s shardCount n then 1 else 0).sum := by
      clear ih
      induction (List.range shardCount) with
      | nil => simp
      | cons s rest ihs =>
        simp [List.map_cons, List.sum_cons, ihs]
        omega
    rw [hsplit, ih]
    have huniq : ((List.range shardCount).map fun s =>
        if shardSelects s shardCount n then 1 else 0).sum = 1 := by
      have hsum : ∀ (xs : List Nat), xs.Nodup → (n % shardCount) ∈ xs →
          (xs.map fun s => if shardSelects s shardCount n then 1 else 0).sum = 1 := by
        intro xs
        induction xs with
        | nil => intro _ h; cases h
        | cons x rest ihx =>
          intro hnd hmem
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases hx : x = n % shardCount
          · subst hx
            have hsel : shardSelects (n % shardCount) shardCount n = true := by
              unfold shardSelects
              simp [hk]
            have hrest : (rest.map fun s => if shardSelects s shardCount n then 1 else 0).sum = 0 := by
              have hzero : ∀ s ∈ rest, (if shardSelects s shardCount n then 1 else 0) = 0 := by
                intro s hs
                have hne : s ≠ n % shardCount := fun h => hnd.1 (h ▸ hs)
                have hfalse : shardSelects s shardCount n = false := by
                  unfold shardSelects
                  simp [Ne.symm hne]
                simp [hfalse]
              clear ihx hmem hnd hsel
              induction rest with
              | nil => simp
              | cons y ys ihy =>
                simp [List.map_cons, List.sum_cons, hzero y (List.mem_cons_self ..),
                  ihy (fun z hz => hzero z (List.mem_cons_of_mem _ hz))]
            simp [hsel, hrest]
          · have hfalse : shardSelects x shardCount n = false := by
              unfold shardSelects
              simp [Ne.symm hx]
            have hmem' : n % shardCount ∈ rest := by
              rcases List.mem_cons.mp hmem with h | h
              · exact absurd h.symm hx
              · exact h
            simp [hfalse, ihx hnd.2 hmem']
      exact hsum (List.range shardCount) List.nodup_range (List.mem_range.mpr (Nat.mod_lt n hk))
    omega

theorem replayPlanShard_union_checks_all_safe {constants : Std.HashMap Name ConstantInfo}
    {plan : ReplayPlan} {emptyEnv : Lean.Kernel.Environment}
    {cancelTk? : Option IO.CancelToken}
    {work : Array (Lean.Kernel.Environment × Batch)} {shardCount : Nat}
    (hk : 0 < shardCount)
    (hval : RegulaSpecification.ReplayPartition.PlanValid constants plan)
    (hspine : buildSpine emptyEnv plan cancelTk? = .ok work)
    (hshards : ∀ s < shardCount,
      Regula.Effect.firstBatchError
        ((selectShardWork s shardCount work).toList.reverse.map fun (env, batch) =>
          Task.spawn (prio := .default) fun _ => verifyBatch env plan.units batch cancelTk?) = .ok ()) :
    (∃ envFin, RegulaSpecification.ReplayPartition.SpineEnvChain plan.units cancelTk? emptyEnv plan.order.toList envFin) ∧
    (∀ p ∈ work.toList,
      ∃ pref suf, plan.order.toList = pref ++ p.2.unitIndices.toList ++ suf ∧
        RegulaSpecification.ReplayPartition.SpineEnvChain plan.units cancelTk? emptyEnv pref p.1 ∧
        ∃ envB, RegulaSpecification.ReplayPartition.BatchChecked plan.units cancelTk? p.1 p.2.unitIndices.toList envB) ∧
    (∀ k ci, constants[k]? = some ci → Regula.ReplayPartition.isSafeReplayable ci = true →
      ci.name = k ∧ RegulaSpecification.ReplayPartition.SafeConstantChecked constants plan cancelTk? emptyEnv k ci) := by
  have hall : ∀ p ∈ work.toList, verifyBatch p.1 plan.units p.2 cancelTk? = .ok () := by
    intro p hp
    obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hp
    have hidxLt' : idx < work.size := by simpa using hidxLt
    let s := idx % shardCount
    have hsLt : s < shardCount := Nat.mod_lt idx hk
    have hsel : shardSelects s shardCount idx = true := by
      unfold shardSelects
      simp [s, hk]
    have hmemShard : p ∈ (selectShardWork s shardCount work).toList := by
      rw [selectShardWork_mem_iff]
      exact ⟨idx, hidxLt', hsel, by simpa using hidxEq⟩
    have hsh := hshards s hsLt
    rw [RegulaSpecification.ReplayPartition.firstBatchError_reverse_ok_iff] at hsh
    exact hsh p hmemShard
  have hbatches : Regula.Effect.firstBatchError
      (work.toList.reverse.map fun (env, batch) =>
        Task.spawn (prio := .default) fun _ => verifyBatch env plan.units batch cancelTk?) = .ok () := by
    rw [RegulaSpecification.ReplayPartition.firstBatchError_reverse_ok_iff]
    exact hall
  exact RegulaSpecification.ReplayPartition.replayParallel_checks_all_safe hval hspine hbatches

def noBreak (s : String) : Prop :=
  '\n' ∉ s.toList ∧ '\r' ∉ s.toList

theorem detailText_no_break (s : String) : noBreak (detailText s) := by
  unfold noBreak detailText
  simp only [String.toList_ofList, List.mem_flatMap]
  constructor <;> rintro ⟨c, _, hc⟩ <;>
    split at hc <;> (try split at hc) <;> simp_all <;> subst c <;> contradiction

theorem nat_repr_no_break (n : Nat) : noBreak (Nat.repr n) := by
  have hdig : ∀ c ∈ (Nat.repr n).toList, c.isDigit = true := by
    intro c hc
    have hmem : c ∈ Nat.toDigits 10 n := by simpa [Nat.repr] using hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem
  exact ⟨fun h => absurd (hdig '\n' h) (by decide), fun h => absurd (hdig '\r' h) (by decide)⟩

theorem append_no_break {a b : String} (ha : noBreak a) (hb : noBreak b) : noBreak (a ++ b) := by
  unfold noBreak at ha hb ⊢
  simp [String.toList_append, ha.1, ha.2, hb.1, hb.2]

theorem literal_no_break {s : String} (h1 : '\n' ∉ s.toList) (h2 : '\r' ∉ s.toList) : noBreak s :=
  ⟨h1, h2⟩

theorem shardLine_eq_pass (s k : Nat) :
    Verdict.shardLine s k .pass =
      "regula: proof shard " ++ Nat.repr s ++ "/" ++ Nat.repr k ++
        ": pass, incomplete without verify_shards" := by
  rfl

theorem shardLine_eq_fail (s k : Nat) :
    Verdict.shardLine s k .fail =
      "regula: proof shard " ++ Nat.repr s ++ "/" ++ Nat.repr k ++ ": fail" := by
  rfl

theorem shardLine_eq_incomplete (s k : Nat) :
    Verdict.shardLine s k .incomplete =
      "regula: proof shard " ++ Nat.repr s ++ "/" ++ Nat.repr k ++ ": incomplete (RG2001)" := by
  rfl

theorem shardedPassLine_eq (k : Nat) (d : String) :
    Verdict.shardedPassLine k d =
      "regula: sharded proof verdict: pass (" ++ Nat.repr k ++ "/" ++ Nat.repr k ++
        " shards, env " ++ detailText d ++ "), which says nothing about what ran during the build" := by
  rfl

theorem shardLine_no_break (s k : Nat) (v : Verdict) : noBreak (Verdict.shardLine s k v) := by
  cases v with
  | pass =>
    rw [shardLine_eq_pass]
    exact append_no_break
      (append_no_break
        (append_no_break
          (append_no_break (literal_no_break (by simp) (by simp)) (nat_repr_no_break s))
          (literal_no_break (by simp) (by simp)))
        (nat_repr_no_break k))
      (literal_no_break (by simp) (by simp))
  | fail =>
    rw [shardLine_eq_fail]
    exact append_no_break
      (append_no_break
        (append_no_break
          (append_no_break (literal_no_break (by simp) (by simp)) (nat_repr_no_break s))
          (literal_no_break (by simp) (by simp)))
        (nat_repr_no_break k))
      (literal_no_break (by simp) (by simp))
  | incomplete =>
    rw [shardLine_eq_incomplete]
    exact append_no_break
      (append_no_break
        (append_no_break
          (append_no_break (literal_no_break (by simp) (by simp)) (nat_repr_no_break s))
          (literal_no_break (by simp) (by simp)))
        (nat_repr_no_break k))
      (literal_no_break (by simp) (by simp))

theorem shardLineOn_no_break (s k : Nat) (sub : String) (v : Verdict) :
    noBreak (Verdict.shardLineOn s k sub v) := by
  cases v with
  | pass =>
    unfold Verdict.shardLineOn
    exact append_no_break
      (append_no_break (shardLine_no_break s k .pass) (literal_no_break (by simp) (by simp)))
      (detailText_no_break sub)
  | fail => exact shardLine_no_break s k .fail
  | incomplete => exact shardLine_no_break s k .incomplete

theorem shardedPassLine_no_break (k : Nat) (d : String) :
    noBreak (Verdict.shardedPassLine k d) := by
  rw [shardedPassLine_eq]
  exact append_no_break
    (append_no_break
      (append_no_break
        (append_no_break
          (append_no_break
            (append_no_break (literal_no_break (by simp) (by simp)) (nat_repr_no_break k))
            (literal_no_break (by simp) (by simp)))
          (nat_repr_no_break k))
        (literal_no_break (by simp) (by simp)))
      (detailText_no_break d))
    (literal_no_break (by simp) (by simp))

theorem shardedIncompleteLine_no_break : noBreak Verdict.shardedIncompleteLine :=
  literal_no_break (by simp [Verdict.shardedIncompleteLine]) (by simp [Verdict.shardedIncompleteLine])

theorem char_at_ne {s₁ s₂ : String} (idx : Nat) {c₁ c₂ : Char}
    (h₁ : s₁.toList[idx]? = some c₁) (h₂ : s₂.toList[idx]? = some c₂) (hne : c₁ ≠ c₂) :
    s₁ ≠ s₂ := by
  intro heq
  rw [heq, h₂] at h₁
  exact hne (Option.some.inj h₁).symm

theorem prefix_char_at {p t : String} {idx : Nat} {c : Char}
    (h : p.toList[idx]? = some c) : (p ++ t).toList[idx]? = some c := by
  rw [String.toList_append]
  have hlt : idx < p.toList.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hlt]
  exact h

theorem shardLineOn_starts_with (s k : Nat) (sub : String) (v : Verdict) :
    ∃ tail : String, Verdict.shardLineOn s k sub v = "regula: proof shard " ++ tail := by
  cases v with
  | pass =>
    refine ⟨Nat.repr s ++ "/" ++ Nat.repr k ++ ": pass, incomplete without verify_shards, on " ++ detailText sub, ?_⟩
    unfold Verdict.shardLineOn
    rw [shardLine_eq_pass]
    simp only [String.append_assoc]
    rfl
  | fail =>
    refine ⟨Nat.repr s ++ "/" ++ Nat.repr k ++ ": fail", ?_⟩
    dsimp only [Verdict.shardLineOn]
    rw [shardLine_eq_fail]
    simp only [String.append_assoc]
  | incomplete =>
    refine ⟨Nat.repr s ++ "/" ++ Nat.repr k ++ ": incomplete (RG2001)", ?_⟩
    dsimp only [Verdict.shardLineOn]
    rw [shardLine_eq_incomplete]
    simp only [String.append_assoc]

theorem proofLineOn_starts_with (sub : String) (v : Verdict) :
    ∃ tail : String, Verdict.proofLineOn sub v = "regula: proof verdict: " ++ tail := by
  cases v with
  | pass =>
    refine ⟨"pass, which says nothing about what ran during the build, on " ++ detailText sub, ?_⟩
    unfold Verdict.proofLineOn Verdict.proofLine
    have hpre : "regula: proof verdict: pass, which says nothing about what ran during the build" ++ ", on " =
        "regula: proof verdict: " ++ "pass, which says nothing about what ran during the build, on " := by rfl
    rw [← String.append_assoc, hpre, String.append_assoc]
  | fail => exact ⟨"fail", rfl⟩
  | incomplete => exact ⟨"incomplete (RG2001)", rfl⟩

theorem fullLabelOn_char8 (sub : String) (r : Regula.Language.Report) :
    (r.labelOn sub).toList[8]? = some 'f' ∨
    (r.labelOn sub).toList[8]? = some 'o' ∨
    (r.labelOn sub).toList[8]? = some 'r' ∨
    (r.labelOn sub).toList[8]? = some 'i' := by
  cases r with
  | full v =>
    cases v with
    | pass =>
      left
      unfold Regula.Language.Report.labelOn Regula.Language.Report.label
      have h8 : ("regula: full verdict: pass, under the hypotheses H1 to H5 and the trusted base of its specification, at Lean 4.37.1").toList[8]? = some 'f' := by
        simp
      have h1 := prefix_char_at (t := ", on ") h8
      exact prefix_char_at (t := detailText sub) h1
    | fail =>
      left
      have h : (Regula.Language.Report.full .fail).labelOn sub = "regula: full verdict: fail" := rfl
      rw [h]; simp
    | incomplete =>
      left
      have h : (Regula.Language.Report.full .incomplete).labelOn sub = "regula: full verdict: incomplete" := rfl
      rw [h]; simp
  | proofOnly =>
    right; left
    have hsw : (Regula.Language.Report.proofOnly.labelOn sub).startsWith "regula: o" = true := by
      simp [Regula.Language.Report.labelOn, Regula.Language.Report.label]
    obtain ⟨tail, htail⟩ := String.startsWith_string_iff.mp hsw
    rw [← htail]
    have h8 : "regula: o".toList[8]? = some 'o' := by simp
    have hlt : 8 < "regula: o".toList.length := (List.getElem?_eq_some_iff.mp h8).1
    rw [List.getElem?_append_left hlt]
    exact h8
  | refused =>
    right; right; left
    have hsw : (Regula.Language.Report.refused.labelOn sub).startsWith "regula: r" = true := by
      simp [Regula.Language.Report.labelOn, Regula.Language.Report.label]
    obtain ⟨tail, htail⟩ := String.startsWith_string_iff.mp hsw
    rw [← htail]
    have h8 : "regula: r".toList[8]? = some 'r' := by simp
    have hlt : 8 < "regula: r".toList.length := (List.getElem?_eq_some_iff.mp h8).1
    rw [List.getElem?_append_left hlt]
    exact h8
  | incomplete =>
    right; right; right
    have hsw : (Regula.Language.Report.incomplete.labelOn sub).startsWith "regula: i" = true := by
      simp [Regula.Language.Report.labelOn, Regula.Language.Report.label]
    obtain ⟨tail, htail⟩ := String.startsWith_string_iff.mp hsw
    rw [← htail]
    have h8 : "regula: i".toList[8]? = some 'i' := by simp
    have hlt : 8 < "regula: i".toList.length := (List.getElem?_eq_some_iff.mp h8).1
    rw [List.getElem?_append_left hlt]
    exact h8

theorem shardedPassLine_starts_with (k : Nat) (d : String) :
    ∃ tail : String, Verdict.shardedPassLine k d = "regula: sharded proof verdict: " ++ tail := by
  refine ⟨"pass (" ++ Nat.repr k ++ "/" ++ Nat.repr k ++ " shards, env " ++ detailText d ++ "), which says nothing about what ran during the build", ?_⟩
  rw [shardedPassLine_eq]
  have hpre : "regula: sharded proof verdict: pass (" = "regula: sharded proof verdict: " ++ "pass (" := rfl
  rw [hpre]
  simp only [String.append_assoc]

theorem shardedIncompleteLine_starts_with :
    ∃ tail : String, Verdict.shardedIncompleteLine = "regula: sharded proof verdict: " ++ tail :=
  ⟨"incomplete (RG2001)", rfl⟩

theorem shard_verdict_distinct_from_proof (s k : Nat) (sub₁ sub₂ : String) (v₁ v₂ : Verdict) :
    Verdict.shardLineOn s k sub₁ v₁ ≠ Verdict.proofLineOn sub₂ v₂ := by
  obtain ⟨t₁, h₁⟩ := shardLineOn_starts_with s k sub₁ v₁
  obtain ⟨t₂, h₂⟩ := proofLineOn_starts_with sub₂ v₂
  rw [h₁, h₂]
  have hc1 : ("regula: proof shard ").toList[14]? = some 's' := by simp
  have hc2 : ("regula: proof verdict: ").toList[14]? = some 'v' := by simp
  exact char_at_ne 14 (prefix_char_at hc1) (prefix_char_at hc2) (by decide)

theorem shard_verdict_distinct_from_full (s k : Nat) (sub₁ sub₂ : String)
    (v : Verdict) (r : Regula.Language.Report) :
    Verdict.shardLineOn s k sub₁ v ≠ r.labelOn sub₂ := by
  obtain ⟨t₁, h₁⟩ := shardLineOn_starts_with s k sub₁ v
  have hc0 : ("regula: proof shard ").toList[8]? = some 'p' := by simp
  have hc1 : (Verdict.shardLineOn s k sub₁ v).toList[8]? = some 'p' := by
    rw [h₁]
    exact prefix_char_at hc0
  rcases fullLabelOn_char8 sub₂ r with hc2 | hc2 | hc2 | hc2
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)

theorem sharded_pass_distinct_from_proof (k : Nat) (d sub : String) (v : Verdict) :
    Verdict.shardedPassLine k d ≠ Verdict.proofLineOn sub v := by
  obtain ⟨t₁, h₁⟩ := shardedPassLine_starts_with k d
  obtain ⟨t₂, h₂⟩ := proofLineOn_starts_with sub v
  rw [h₁, h₂]
  have hc1 : ("regula: sharded proof verdict: ").toList[8]? = some 's' := by simp
  have hc2 : ("regula: proof verdict: ").toList[8]? = some 'p' := by simp
  exact char_at_ne 8 (prefix_char_at hc1) (prefix_char_at hc2) (by decide)

theorem sharded_incomplete_distinct_from_proof (sub : String) (v : Verdict) :
    Verdict.shardedIncompleteLine ≠ Verdict.proofLineOn sub v := by
  obtain ⟨t₁, h₁⟩ := shardedIncompleteLine_starts_with
  obtain ⟨t₂, h₂⟩ := proofLineOn_starts_with sub v
  rw [h₁, h₂]
  have hc1 : ("regula: sharded proof verdict: ").toList[8]? = some 's' := by simp
  have hc2 : ("regula: proof verdict: ").toList[8]? = some 'p' := by simp
  exact char_at_ne 8 (prefix_char_at hc1) (prefix_char_at hc2) (by decide)

theorem sharded_pass_distinct_from_full (k : Nat) (d sub : String) (r : Regula.Language.Report) :
    Verdict.shardedPassLine k d ≠ r.labelOn sub := by
  obtain ⟨t₁, h₁⟩ := shardedPassLine_starts_with k d
  have hc0 : ("regula: sharded proof verdict: ").toList[8]? = some 's' := by simp
  have hc1 : (Verdict.shardedPassLine k d).toList[8]? = some 's' := by
    rw [h₁]
    exact prefix_char_at hc0
  rcases fullLabelOn_char8 sub r with hc2 | hc2 | hc2 | hc2
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)

theorem sharded_incomplete_distinct_from_full (sub : String) (r : Regula.Language.Report) :
    Verdict.shardedIncompleteLine ≠ r.labelOn sub := by
  obtain ⟨t₁, h₁⟩ := shardedIncompleteLine_starts_with
  have hc0 : ("regula: sharded proof verdict: ").toList[8]? = some 's' := by simp
  have hc1 : Verdict.shardedIncompleteLine.toList[8]? = some 's' := by
    rw [h₁]
    exact prefix_char_at hc0
  rcases fullLabelOn_char8 sub r with hc2 | hc2 | hc2 | hc2
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)
  · exact char_at_ne 8 hc1 hc2 (by decide)

theorem sharded_pass_distinct_from_shard (k₁ : Nat) (d : String) (s k₂ : Nat) (sub : String)
    (v : Verdict) :
    Verdict.shardedPassLine k₁ d ≠ Verdict.shardLineOn s k₂ sub v := by
  obtain ⟨t₁, h₁⟩ := shardedPassLine_starts_with k₁ d
  obtain ⟨t₂, h₂⟩ := shardLineOn_starts_with s k₂ sub v
  rw [h₁, h₂]
  have hc1 : ("regula: sharded proof verdict: ").toList[8]? = some 's' := by simp
  have hc2 : ("regula: proof shard ").toList[8]? = some 'p' := by simp
  exact char_at_ne 8 (prefix_char_at hc1) (prefix_char_at hc2) (by decide)

theorem sharded_incomplete_distinct_from_shard (s k : Nat) (sub : String) (v : Verdict) :
    Verdict.shardedIncompleteLine ≠ Verdict.shardLineOn s k sub v := by
  obtain ⟨t₁, h₁⟩ := shardedIncompleteLine_starts_with
  obtain ⟨t₂, h₂⟩ := shardLineOn_starts_with s k sub v
  rw [h₁, h₂]
  have hc1 : ("regula: sharded proof verdict: ").toList[8]? = some 's' := by simp
  have hc2 : ("regula: proof shard ").toList[8]? = some 'p' := by simp
  exact char_at_ne 8 (prefix_char_at hc1) (prefix_char_at hc2) (by decide)

theorem parseShardSpec_valid {raw : String} {shard : ShardSpec}
    (_h : parseShardSpec raw = some shard) :
    0 < shard.count ∧ shard.count ≤ maxShardCount ∧ shard.index < shard.count :=
  ⟨shard.hCountPos, shard.hCountLe, shard.hIndexLt⟩

theorem parseShardSpec_accepts_examples :
    (parseShardSpec "0/1").isSome = true ∧
    (parseShardSpec "0/6").isSome = true ∧
    (parseShardSpec "5/6").isSome = true ∧
    (parseShardSpec "1023/1024").isSome = true := by
  unfold parseShardSpec parseNatStrict parsePosNatStrict
  simp only [String.toList_ofList]
  have h1 : "0/1".toList = ['0', '/', '1'] := by simp
  have h2 : "0/6".toList = ['0', '/', '6'] := by simp
  have h3 : "5/6".toList = ['5', '/', '6'] := by simp
  have h4 : "1023/1024".toList = ['1', '0', '2', '3', '/', '1', '0', '2', '4'] := by simp
  rw [h1, h2, h3, h4]
  simp only [List.splitOn, List.splitOnP, isNonZeroAsciiDigit, maxShardCount]
  decide

theorem parseShardSpec_refuses_malformed :
    parseShardSpec "" = none ∧
    parseShardSpec "0/0" = none ∧
    parseShardSpec "6/6" = none ∧
    parseShardSpec "7/6" = none ∧
    parseShardSpec "00/6" = none ∧
    parseShardSpec "0/06" = none ∧
    parseShardSpec "0/1025" = none ∧
    parseShardSpec "0/6/1" = none ∧
    parseShardSpec "+0/6" = none ∧
    parseShardSpec "-1/6" = none ∧
    parseShardSpec "0/ 6" = none := by
  unfold parseShardSpec parseNatStrict parsePosNatStrict
  simp only [String.toList_ofList]
  have h0 : "".toList = [] := by simp
  have h1 : "0/0".toList = ['0', '/', '0'] := by simp
  have h2 : "6/6".toList = ['6', '/', '6'] := by simp
  have h3 : "7/6".toList = ['7', '/', '6'] := by simp
  have h4 : "00/6".toList = ['0', '0', '/', '6'] := by simp
  have h5 : "0/06".toList = ['0', '/', '0', '6'] := by simp
  have h6 : "0/1025".toList = ['0', '/', '1', '0', '2', '5'] := by simp
  have h7 : "0/6/1".toList = ['0', '/', '6', '/', '1'] := by simp
  have h8 : "+0/6".toList = ['+', '0', '/', '6'] := by simp
  have h9 : "-1/6".toList = ['-', '1', '/', '6'] := by simp
  have h10 : "0/ 6".toList = ['0', '/', ' ', '6'] := by simp
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [List.splitOn, List.splitOnP, isNonZeroAsciiDigit, maxShardCount]
  decide

theorem parseExpectedShardCount_valid {raw : String} {k : Nat}
    (h : parseExpectedShardCount raw = some k) :
    0 < k ∧ k ≤ maxShardCount := by
  unfold parseExpectedShardCount at h
  cases hp : parsePosNatStrict raw with
  | none => rw [hp] at h; cases h
  | some n =>
    rw [hp] at h
    by_cases hle : n ≤ maxShardCount
    · simp only [hle, ↓reduceIte] at h
      have hEq : n = k := Option.some.inj h
      subst hEq
      have hpos : 0 < n := by
        unfold parsePosNatStrict at hp
        cases hcs : raw.toList with
        | nil => rw [hcs] at hp; cases hp
        | cons c rest =>
          rw [hcs] at hp
          by_cases hnz : isNonZeroAsciiDigit c = true
          · simp only [hnz, ↓reduceIte] at hp
            have hge : 1 ≤ c.toNat - '0'.toNat := by
              unfold isNonZeroAsciiDigit at hnz
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hnz
              have h1 : '1'.toNat ≤ c.toNat := hnz.1
              have h0 : '0'.toNat = 48 := rfl
              have h1' : '1'.toNat = 49 := rfl
              omega
            have hmono : ∀ (xs : List Char) (acc m : Nat),
                0 < acc → parseDigitsGo xs acc = some m → 0 < m := by
              intro xs
              induction xs with
              | nil =>
                intro acc m hacc hm
                cases hm
                exact hacc
              | cons d ds ih =>
                intro acc m hacc hm
                unfold parseDigitsGo at hm
                by_cases hd : isAsciiDigit d = true
                · simp only [hd, ↓reduceIte] at hm
                  exact ih _ m (by omega) hm
                · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
                  cases hm
            exact hmono rest (c.toNat - '0'.toNat) n (by omega) hp
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hp
            cases hp
      exact ⟨hpos, hle⟩
    · simp only [hle, ↓reduceIte] at h
      cases h

theorem parseVerifyShardsArgs_ok_iff (version commit : String) (args : List String)
    (profile : Profile) (expectedK : Nat) (paths : List String) :
    parseVerifyShardsArgs version commit args = .ok (profile, expectedK, paths) ↔
      (version, commit) = pinnedLean ∧
      ∃ profileStr kStr,
        args = profileStr :: kStr :: paths ∧
        Profile.ofSpelling? profileStr = some profile ∧
        parseExpectedShardCount kStr = some expectedK ∧
        paths.length = expectedK ∧
        ∀ p ∈ paths, p ≠ "" := by
  unfold parseVerifyShardsArgs
  by_cases hv : (version, commit) = pinnedLean
  · have hne : ((version, commit) != pinnedLean) = false := by rw [hv]; rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, hv, true_and]
    cases args with
    | nil => simp
    | cons profileStr tail =>
      cases tail with
      | nil => simp
      | cons kStr rest =>
        simp only [List.cons.injEq]
        cases hp : Profile.ofSpelling? profileStr with
        | none =>
          dsimp only
          constructor
          · intro h; cases h
          · rintro ⟨_, _, ⟨rfl, _, _⟩, hp', _⟩
            rw [hp] at hp'; cases hp'
        | some pr =>
          dsimp only
          cases hk : parseExpectedShardCount kStr with
          | none =>
            dsimp only
            constructor
            · intro h; cases h
            · rintro ⟨_, _, ⟨_, rfl, _⟩, _, hk', _⟩
              rw [hk] at hk'; cases hk'
          | some k =>
            dsimp only
            by_cases hlen : rest.length = k
            · have hnel : (rest.length != k) = false := by rw [hlen, bne_self_eq_false]
              rw [hnel]
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hemp : List.any rest (·.isEmpty) = true
              · simp only [hemp, ↓reduceIte]
                constructor
                · intro h; cases h
                · rintro ⟨_, _, ⟨_, _, rfl⟩, _, _, _, hneP⟩
                  obtain ⟨p, hpMem, hpEmp⟩ := List.any_eq_true.mp hemp
                  exact absurd (String.isEmpty_iff.mp hpEmp) (hneP p hpMem)
              · have hne' : List.any rest (·.isEmpty) = false := Bool.eq_false_iff.mpr hemp
                rw [hne']
                simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨rfl, rfl, rfl⟩
                  refine ⟨profileStr, kStr, ⟨rfl, rfl, rfl⟩, hp, hk, hlen, ?_⟩
                  intro p hpMem hpe
                  exact hemp (List.any_eq_true.mpr ⟨p, hpMem, String.isEmpty_iff.mpr hpe⟩)
                · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, hp', hk', _, _⟩
                  rw [hp] at hp'
                  rw [hk] at hk'
                  exact ⟨Option.some.inj hp', Option.some.inj hk', rfl⟩
            · have hnel : (rest.length != k) = true := by simp [bne_iff_ne, hlen]
              rw [hnel]
              simp only [↓reduceIte]
              constructor
              · intro h; cases h
              · rintro ⟨_, _, ⟨_, rfl, rfl⟩, _, hk', hlen', _⟩
                rw [hk] at hk'
                cases hk'
                exact absurd hlen' hlen
  · have hne : ((version, commit) != pinnedLean) = true := by simp [bne_iff_ne, hv]
    rw [hne]
    simp only [↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hpin, _⟩; exact absurd hpin hv

private theorem est_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {w w₁ : ST.Internal.Void IO.RealWorld} {a : α}
    (h : x w = .ok a w₁) : (x >>= f) w = f a w₁ := by
  show EST.bind x f w = _
  simp [EST.bind, h]

private theorem est_bind_error {α β : Type} {x : IO α} {f : α → IO β} {w w₁ : ST.Internal.Void IO.RealWorld} {e : IO.Error}
    (h : x w = .error e w₁) : (x >>= f) w = .error e w₁ := by
  show EST.bind x f w = _
  simp [EST.bind, h]

theorem failIncomplete_ne_zero (why : String) (w w' : ST.Internal.Void IO.RealWorld) (code : UInt32)
    (h : Regula.VerifyShards.failIncomplete why w = .ok code w') : code = 2 := by
  unfold Regula.VerifyShards.failIncomplete at h
  cases h1 : IO.println ("  " ++ detailText s!"RG2001: {why}") w with
  | error e w₁ => rw [est_bind_error h1] at h; cases h
  | ok u w₁ =>
    cases u
    rw [est_bind_ok h1] at h
    cases h2 : IO.println Verdict.shardedIncompleteLine w₁ with
    | error e w₂ => rw [est_bind_error h2] at h; cases h
    | ok u₂ w₂ =>
      cases u₂
      rw [est_bind_ok h2] at h
      exact (EST.Out.ok.inj h).1.symm

theorem verifyShardsMain_zero (version commit : String) (args : List String)
    (w w' : ST.Internal.Void IO.RealWorld)
    (h : Regula.VerifyShards.runWith version commit args w = .ok 0 w') :
    (version, commit) = pinnedLean ∧
    ∃ profile expectedK paths rawTexts jsons verified w₁ w₂,
      parseVerifyShardsArgs version commit args = .ok (profile, expectedK, paths) ∧
      Regula.VerifyShards.readReceipts paths w = .ok (.ok rawTexts) w₁ ∧
      ListRel (fun raw j => Json.parse raw = .ok j) rawTexts jsons ∧
      ValidShardJsonSet profile expectedK jsons verified ∧
      IO.println ("  " ++ detailText
        s!"regula: verified {verified.shardCount} shards ({verified.claimedModuleCount} claimed modules, {verified.claimedConstantCount} constants, {verified.totalBatches} batches, route {verified.route.spelling})") w₁ = .ok () w₂ ∧
      IO.println verified.passLine w₂ = .ok () w' := by
  unfold Regula.VerifyShards.runWith at h
  generalize hargs : parseVerifyShardsArgs version commit args = parsed at h
  cases parsed with
  | error why =>
    have hc := failIncomplete_ne_zero why w w' 0 h
    cases hc
  | ok p =>
    rcases p with ⟨profile, expectedK, paths⟩
    dsimp only at h
    have hpin := ((parseVerifyShardsArgs_ok_iff version commit args profile expectedK paths).mp hargs).1
    cases hread : Regula.VerifyShards.readReceipts paths w with
    | error e w₁ => rw [est_bind_error hread] at h; cases h
    | ok res w₁ =>
      rw [est_bind_ok hread] at h
      cases res with
      | error why =>
        dsimp only at h
        have hc := failIncomplete_ne_zero why w₁ w' 0 h
        cases hc
      | ok rawTexts =>
        dsimp only at h
        cases hver : verifyShardReceipts profile expectedK rawTexts with
        | error why =>
          rw [hver] at h
          have hc := failIncomplete_ne_zero why w₁ w' 0 h
          cases hc
        | ok verified =>
          rw [hver] at h
          dsimp only at h
          obtain ⟨jsons, hparse, hvalid⟩ :=
            (verifyShardReceipts_ok_iff profile expectedK rawTexts verified).mp hver
          cases hp1 : IO.println ("  " ++ detailText
            s!"regula: verified {verified.shardCount} shards ({verified.claimedModuleCount} claimed modules, {verified.claimedConstantCount} constants, {verified.totalBatches} batches, route {verified.route.spelling})") w₁ with
          | error e w₂ => rw [est_bind_error hp1] at h; cases h
          | ok u₁ w₂ =>
            cases u₁
            rw [est_bind_ok hp1] at h
            cases hp2 : IO.println verified.passLine w₂ with
            | error e w₃ => rw [est_bind_error hp2] at h; cases h
            | ok u₂ w₃ =>
              cases u₂
              rw [est_bind_ok hp2] at h
              obtain ⟨_, rfl⟩ := EST.Out.ok.inj h
              exact ⟨hpin, profile, expectedK, paths, rawTexts, jsons, verified, w₁, w₂,
                rfl, hread, hparse, hvalid, hp1, hp2⟩

def sampleHexA : String :=
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

def sampleHexB : String :=
  "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"

def sampleHexC : String :=
  "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"

def sampleHexD : String :=
  "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd"

def sampleReceipt0 : Regula.ShardReceipt.Receipt where
  schemaVersion := 1
  regulaVersion := expectedRegulaVersion
  leanVersion := pinnedLean.1
  leanGithash := pinnedLean.2
  route := ShardRoute.proof.spelling
  profile := Profile.standardLogical.spelling
  subjectDir := "/work/pkg"
  claimedModuleCount := 10
  claimedConstantCount := 200
  claimedModulesDigest := sampleHexA
  envTableDigest := sampleHexB
  chunkPlanDigest := sampleHexC
  totalUnits := 200
  totalBatches := 5
  shardIndex := 0
  shardCount := 2
  checkedBatchCount := 3
  verdict := Verdict.pass.label

def sampleReceipt1 : Regula.ShardReceipt.Receipt :=
  { sampleReceipt0 with
    subjectDir := "/runner2/pkg"
    shardIndex := 1
    checkedBatchCount := 2 }

def sampleVerified : VerifiedShards where
  route := .proof
  profile := .standardLogical
  shardCount := 2
  envTableDigest := sampleHexB
  claimedModuleCount := 10
  claimedConstantCount := 200
  totalUnits := 200
  totalBatches := 5

def shardReceiptRecord :
    IntentRecord (Profile → Nat → List Json → Except String VerifiedShards) where
  shape := .function Profile fun _ => Nat → List Json → Except String VerifiedShards
  dom := []
  props := [
    ⟨"accepts a receipt JSON list with verified summary v if and only if every receipt is a strict 18-key JSON object satisfying all 12 shard consistency, bijection, digest, and batch-count invariants",
      fun f => ∀ p k js v, f p k js = .ok v ↔ ValidShardJsonSet p k js v⟩]
  vocab := [
    ⟨"valid shard JSON set",
      Profile × Nat × List Json × VerifiedShards,
      fun q => ValidShardJsonSet q.1 q.2.1 q.2.2.1 q.2.2.2⟩]

theorem shardReceipt_meets_iff (f : Profile → Nat → List Json → Except String VerifiedShards) :
    shardReceiptRecord.Meets f ↔
      ∀ p k js v, f p k js = .ok v ↔ ValidShardJsonSet p k js v := by
  simp [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, shardReceiptRecord]

theorem shardReceipt_meets : shardReceiptRecord.Meets verifyShardReceiptsJson := by
  rw [shardReceipt_meets_iff]
  exact verifyShardReceiptsJson_ok_iff

theorem sampleHexA_valid : isHex64 sampleHexA = true := by
  simp [isHex64, isLowerHexChar, sampleHexA]

theorem sampleHexB_valid : isHex64 sampleHexB = true := by
  simp [isHex64, isLowerHexChar, sampleHexB]

theorem sampleHexC_valid : isHex64 sampleHexC = true := by
  simp [isHex64, isLowerHexChar, sampleHexC]

theorem shardReceipt_admits_valid_2_shards :
    verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs sampleReceipt0), Json.mkObj (receiptPairs sampleReceipt1)] =
      .ok sampleVerified := by
  change verifyShardReceiptsJson .standardLogical 2
    ([sampleReceipt0, sampleReceipt1].map fun r => Json.mkObj (receiptPairs r)) = _
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs, verifyDecodedReceipts_ok_iff]
  refine ⟨by decide, by decide, rfl, sampleReceipt0, [sampleReceipt1], rfl, rfl, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide,
        sampleHexA_valid, sampleHexB_valid, sampleHexC_valid,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide,
        sampleHexA_valid, sampleHexB_valid, sampleHexC_valid,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
  · intro s hs
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> decide

private theorem isOk_false_of_not_ok {ε α : Type} {x : Except ε α}
    (h : ∀ v, x ≠ .ok v) : x.isOk = false := by
  cases x with
  | error _ => rfl
  | ok v => exact absurd rfl (h v)

theorem shardReceipt_refuses_k_zero :
    (verifyShardReceiptsJson .standardLogical 0 []).isOk = false := by
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyShardReceiptsJson_ok_iff] at hv
  rcases hv with ⟨_, _, hpos, _⟩
  omega

theorem shardReceipt_refuses_k_too_large :
    (verifyShardReceiptsJson .standardLogical 1025 []).isOk = false := by
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyShardReceiptsJson_ok_iff] at hv
  rcases hv with ⟨_, _, _, hle, _⟩
  unfold maxShardCount at hle
  omega

theorem shardReceipt_refuses_missing_shard :
    (verifyShardReceiptsJson .standardLogical 2 [Json.mkObj (receiptPairs sampleReceipt0)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([sampleReceipt0].map fun r => Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, hlen, _⟩
  cases hlen

theorem shardReceipt_refuses_duplicate_shard :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs sampleReceipt0), Json.mkObj (receiptPairs sampleReceipt0)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([sampleReceipt0, sampleReceipt0].map fun r => Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, _, _, heq, _, _, hbij, _⟩
  have h0 := hbij 0 (by decide)
  simp [sampleReceipt0] at h0

theorem shardReceipt_refuses_digest_mismatch :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs sampleReceipt0),
        Json.mkObj (receiptPairs { sampleReceipt1 with envTableDigest := sampleHexD })]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([sampleReceipt0, { sampleReceipt1 with envTableDigest := sampleHexD }].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h1 := hall { sampleReceipt1 with envTableDigest := sampleHexD } (by simp)
  have het := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp [sampleReceipt0, sampleHexB, sampleHexD] at het

theorem shardReceipt_refuses_profile_mismatch :
    (verifyShardReceiptsJson .kernelOnly 2
      [Json.mkObj (receiptPairs sampleReceipt0), Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .kernelOnly 2
    ([sampleReceipt0, sampleReceipt1].map fun r => Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall sampleReceipt0 (by simp)
  have hp := h0.2.2.2.1
  simp [sampleReceipt0, Profile.spelling] at hp

theorem shardReceipt_refuses_non_pass_verdict :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs sampleReceipt0),
        Json.mkObj (receiptPairs { sampleReceipt1 with verdict := "fail" })]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([sampleReceipt0, { sampleReceipt1 with verdict := "fail" }].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h1 := hall { sampleReceipt1 with verdict := "fail" } (by simp)
  have hvd := h1.2.2.2.2.1
  simp [Verdict.label] at hvd

theorem shardReceipt_refuses_route_mismatch :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs sampleReceipt0),
        Json.mkObj (receiptPairs { sampleReceipt1 with route := ShardRoute.outOfTreeProof.spelling })]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([sampleReceipt0, { sampleReceipt1 with route := ShardRoute.outOfTreeProof.spelling }].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, hrt, hall, _⟩
  cases heq
  have hrtEq : v.route = .proof := by
    simp [sampleReceipt0, ShardRoute.spelling, ShardRoute.ofSpelling?] at hrt
    exact hrt.symm
  have h1 := hall { sampleReceipt1 with route := ShardRoute.outOfTreeProof.spelling } (by simp)
  have hr1 := h1.2.2.2.2.2.1
  rw [hrtEq] at hr1
  simp [ShardRoute.spelling] at hr1

theorem shardReceipt_refuses_bad_checked_batch_count :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with checkedBatchCount := 2 }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with checkedBatchCount := 2 }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with checkedBatchCount := 2 } (by simp)
  have hcbc := h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hexp : expectedCheckedBatches 0 2 5 = 3 := by decide
  simp [sampleReceipt0, hexp] at hcbc

theorem shardReceipt_refuses_bad_lean_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with leanVersion := "4.35.0" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with leanVersion := "4.35.0" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with leanVersion := "4.35.0" } (by simp)
  have hlv := h0.2.1
  simp [pinnedLean] at hlv

theorem shardReceipt_refuses_bad_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.16.2" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.16.2" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.16.2" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0170_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.17.0" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.17.0" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.17.0" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0171_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.17.1" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.17.1" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.17.1" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0172_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.17.2" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.17.2" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.17.2" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0173_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.17.3" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.17.3" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.17.3" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0174_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.17.4" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.17.4" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.17.4" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0180_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.18.0" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.18.0" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.18.0" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0190_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.19.0" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.19.0" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.19.0" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0191_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.19.1" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.19.1" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.19.1" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem shardReceipt_refuses_v0200_regula_version :
    (verifyShardReceiptsJson .standardLogical 2
      [Json.mkObj (receiptPairs { sampleReceipt0 with regulaVersion := "0.20.0" }),
        Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  change (verifyShardReceiptsJson .standardLogical 2
    ([{ sampleReceipt0 with regulaVersion := "0.20.0" }, sampleReceipt1].map fun r =>
      Json.mkObj (receiptPairs r))).isOk = false
  rw [verifyShardReceiptsJson_map_mkObj_receiptPairs]
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyDecodedReceipts_ok_iff] at hv
  rcases hv with ⟨_, _, _, r0, rest, heq, _, hall, _⟩
  cases heq
  have h0 := hall { sampleReceipt0 with regulaVersion := "0.20.0" } (by simp)
  have hrv := h0.2.2.1
  simp [expectedRegulaVersion] at hrv

theorem envTableDigest_eq_seq (constants : Std.HashMap Name ConstantInfo) :
    envTableDigest constants = envTableDigestSeq constants := by
  unfold envTableDigest envTableDigestSeq
  dsimp only
  have hmap : ∀ (xs : List Nat) (f : Nat → ByteArray),
      (xs.map fun i => Task.spawn (prio := .default) fun _ => f i).map Task.get = xs.map f := by
    intro xs f
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, ih]
      rfl
  exact congrArg (foldEnvChunkDigests (sortConstants constants).size)
    (hmap (List.range (envChunkCount (sortConstants constants).size))
      (fun chunkIdx =>
        let start := chunkIdx * envDigestChunkSize
        let count := min envDigestChunkSize ((sortConstants constants).size - start)
        hashEnvChunk (sortConstants constants) chunkIdx start count))

theorem envChunk_partition (n i : Nat) (hi : i < n) :
    ∃ chunkIdx,
      (chunkIdx < envChunkCount n ∧
        chunkIdx * envDigestChunkSize ≤ i ∧
        i < min (chunkIdx * envDigestChunkSize + envDigestChunkSize) n) ∧
      ∀ other,
        (other < envChunkCount n ∧
          other * envDigestChunkSize ≤ i ∧
          i < min (other * envDigestChunkSize + envDigestChunkSize) n) →
        other = chunkIdx := by
  refine ⟨i / envDigestChunkSize, ?_, ?_⟩
  · unfold envChunkCount envDigestChunkSize
    omega
  · intro other h
    unfold envChunkCount at h
    unfold envDigestChunkSize at h ⊢
    omega

def sampleReceipt0ExtraKey : Json :=
  match Json.mkObj (receiptPairs sampleReceipt0) with
  | .obj kvs => .obj (kvs.insert "extra_key" (.str "nope"))
  | j => j

def sampleReceipt0WrongType : Json :=
  match Json.mkObj (receiptPairs sampleReceipt0) with
  | .obj kvs => .obj (kvs.insert "schema_version" (.str "1"))
  | j => j

theorem shardReceipt_refuses_extra_json_key :
    (verifyShardReceiptsJson .standardLogical 2
      [sampleReceipt0ExtraKey, Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyShardReceiptsJson_ok_iff] at hv
  rcases hv with ⟨rs, hrel, _⟩
  cases hrel with
  | cons h0 _ =>
    unfold sampleReceipt0ExtraKey Json.mkObj at h0
    dsimp only at h0
    rcases h0 with ⟨kvs, heq, _, hiff, _⟩
    cases heq
    have hwf : (Std.TreeMap.Raw.ofList (receiptPairs sampleReceipt0) compare).WF :=
      Std.TreeMap.Raw.WF.ofList
    have hwf' : ((Std.TreeMap.Raw.ofList (receiptPairs sampleReceipt0) compare).insert "extra_key" (.str "nope")).WF :=
      Std.TreeMap.Raw.WF.insert hwf
    have hget : ((Std.TreeMap.Raw.ofList (receiptPairs sampleReceipt0) compare).insert "extra_key" (.str "nope"))["extra_key"]? =
        some (.str "nope") := by
      rw [Std.TreeMap.Raw.getElem?_insert_self hwf]
    have hmem := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf').mpr hget
    have hin : "extra_key" ∈ expectedReceiptKeys :=
      (hiff "extra_key").mp (List.mem_map.mpr ⟨("extra_key", .str "nope"), hmem, rfl⟩)
    simp [expectedReceiptKeys] at hin

theorem shardReceipt_refuses_wrong_json_type :
    (verifyShardReceiptsJson .standardLogical 2
      [sampleReceipt0WrongType, Json.mkObj (receiptPairs sampleReceipt1)]).isOk = false := by
  apply isOk_false_of_not_ok
  intro v hv
  rw [verifyShardReceiptsJson_ok_iff] at hv
  rcases hv with ⟨rs, hrel, _⟩
  cases hrel with
  | cons h0 _ =>
    unfold sampleReceipt0WrongType Json.mkObj at h0
    dsimp only at h0
    rcases h0 with ⟨kvs, heq, hnd, _, hsv, _⟩
    cases heq
    have hwf : (Std.TreeMap.Raw.ofList (receiptPairs sampleReceipt0) compare).WF :=
      Std.TreeMap.Raw.WF.ofList
    have hwf' : ((Std.TreeMap.Raw.ofList (receiptPairs sampleReceipt0) compare).insert "schema_version" (.str "1")).WF :=
      Std.TreeMap.Raw.WF.insert hwf
    have hget : ((Std.TreeMap.Raw.ofList (receiptPairs sampleReceipt0) compare).insert "schema_version" (.str "1"))["schema_version"]? =
        some (.str "1") := by
      rw [Std.TreeMap.Raw.getElem?_insert_self hwf]
    have hmem := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf').mpr hget
    have hlook := lookup_eq_some_of_nodup hnd hmem
    rw [hlook] at hsv
    cases hsv

theorem shardReceipt_always_error_fails :
    ¬ shardReceiptRecord.Meets (fun _ _ _ => .error "refuse all") := by
  rw [shardReceipt_meets_iff]
  intro h
  have hvalid : ValidShardJsonSet .standardLogical 2
      [Json.mkObj (receiptPairs sampleReceipt0), Json.mkObj (receiptPairs sampleReceipt1)] sampleVerified :=
    (verifyShardReceiptsJson_ok_iff _ _ _ _).mp shardReceipt_admits_valid_2_shards
  have heq := (h .standardLogical 2
    [Json.mkObj (receiptPairs sampleReceipt0), Json.mkObj (receiptPairs sampleReceipt1)] sampleVerified).mpr hvalid
  cases heq

theorem shardReceipt_always_ok_fails :
    ¬ shardReceiptRecord.Meets (fun _ _ _ => .ok sampleVerified) := by
  rw [shardReceipt_meets_iff]
  intro h
  have hvalid := (h .standardLogical 0 [] sampleVerified).mp rfl
  have hok := (verifyShardReceiptsJson_ok_iff .standardLogical 0 [] sampleVerified).mpr hvalid
  have hbad := shardReceipt_refuses_k_zero
  rw [hok] at hbad
  cases hbad

theorem shardReceipt_o2 : O2 shardReceiptRecord := by
  rw [o2_correct]
  refine ⟨⟨verifyShardReceiptsJson, by simp [shardReceiptRecord]⟩, ?_⟩
  intro p hp
  simp only [shardReceiptRecord, List.mem_singleton] at hp
  subst hp
  exact ⟨(.standardLogical, 2,
      [Json.mkObj (receiptPairs sampleReceipt0), Json.mkObj (receiptPairs sampleReceipt1)], sampleVerified),
    (verifyShardReceiptsJson_ok_iff _ _ _ _).mp shardReceipt_admits_valid_2_shards⟩

theorem shardReceipt_o2Run : O2Run shardReceiptRecord :=
  o2Run_of_meets shardReceipt_meets

theorem shardReceipt_o3 : O3 shardReceiptRecord := by
  rw [o3_correct]
  intro p hp
  simp only [shardReceiptRecord, List.mem_singleton] at hp
  subst hp
  refine ⟨fun _ _ _ => .error "refuse all", fun h => ?_⟩
  exact shardReceipt_always_error_fails ((shardReceipt_meets_iff _).mpr h)

theorem shardReceipt_o4 : O4 shardReceiptRecord :=
  o4_function _ rfl

theorem shardReceipt_o5 : O5 shardReceiptRecord .widest :=
  o5_widest _

end RegulaSpecification.ShardReceipt
