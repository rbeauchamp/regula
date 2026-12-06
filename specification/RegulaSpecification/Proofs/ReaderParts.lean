module

public import RegulaSpecification.Proofs.Effects
public import RegulaSpecification.Proofs.Language
public import RegulaSpecification.Proofs.Preparation
import all Init.Meta.Defs
import all Lake.Toml.Data.Dict
import all Lake.Toml.Data.Value
import all Lean.Data.Name
import all Regula.Language
import all Regula.LanguageSet
import all Regula.Reader

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name Syntax Import MessageLog)
open Lean.Parser (InputContext ModuleParserState isTerminalCommand)
open System (FilePath)
open Regula.Effect
open Regula.Language
open Regula.Reader
open RegulaSpecification.Language

variable {L E : Type}

def Clean (t : List (Event L E)) : Prop :=
  ∀ e ∈ t, ¬ e.failed

theorem clean_nil : Clean (L := L) (E := E) [] := fun _ h => nomatch h

theorem clean_one {e : Event L E} (h : ¬ e.failed) : Clean [e] := by
  intro x hx; rw [List.mem_singleton.mp hx]; exact h

macro "clean_events" : tactic =>
  `(tactic| (
    intro x hx
    simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    (repeat' rcases hx with rfl | hx) <;> subst_vars <;> (rintro ⟨y, hy⟩; cases hy)))

theorem Clean.append {a b : List (Event L E)} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) := by
  intro e he; rcases List.mem_append.mp he with he | he
  · exact ha e he
  · exact hb e he

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup_cons] at h
    cases hk : a == k <;> simp_all [List.mem_cons]

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (hn : (l.map (·.1)).Nodup) (h : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.lookup_cons, List.mem_cons] at hn h ⊢
    rcases h with he | h
    · cases he; simp
    · have hne : (a == k) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨(a, b), h, rfl⟩)
      rw [hne]; exact ih hn.2 h

theorem mem_tablesIn {xs : Array Lake.Toml.Value} {sub : Lake.Toml.Table} :
    sub ∈ tablesIn xs ↔ ∃ r, Lake.Toml.Value.table r sub ∈ xs := by
  simp only [tablesIn, List.mem_filterMap, Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, h⟩; cases x <;> simp_all; exact ⟨_, hx⟩
  · rintro ⟨r, h⟩; exact ⟨_, h, rfl⟩

theorem keysOf_sound (fuel : Nat) (pre : Name) (t : Lake.Toml.Table) (k : Name)
    (h : k ∈ keysOf fuel pre t) : KeyPath pre t k ∨ Deeper fuel t := by
  induction fuel generalizing pre t k with
  | zero => exact .inr .zero
  | succ fuel ih =>
    simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff] at h
    obtain ⟨⟨tk, v⟩, hm, hk⟩ := h
    have under_sound (sub : Lake.Toml.Table)
        (hs : k ∈ if sub.items.isEmpty then [pre ++ tk] else keysOf fuel (pre ++ tk) sub) :
        (sub.items.isEmpty = true ∧ k = pre ++ tk) ∨ KeyPath (pre ++ tk) sub k ∨
          (sub.items.isEmpty = false ∧ Deeper fuel sub) := by
      cases he : sub.items.isEmpty <;> simp_all
    cases v with
    | table' r sub =>
      rcases under_sound sub hk with ⟨he, rfl⟩ | h' | ⟨he, h'⟩
      · exact .inl (.empty hm he)
      · exact .inl (.under hm h')
      · exact .inr (.table hm he h')
    | array r xs =>
      simp only at hk
      split at hk
      · rename_i hempty
        have : k = pre ++ tk := by simpa using hk
        subst this
        refine .inl (.leaf hm (by simp) ?_)
        rintro _ _ he _ sub hin
        cases he
        have hmem := mem_tablesIn.mpr ⟨_, hin⟩
        rw [List.isEmpty_iff.mp hempty] at hmem; cases hmem
      · obtain ⟨sub, hsub, hu⟩ := List.mem_flatMap.mp hk
        obtain ⟨_, hx⟩ := mem_tablesIn.mp hsub
        rcases under_sound _ hu with ⟨he, rfl⟩ | h' | ⟨he, h'⟩
        · exact .inl (.emptyIn hm hx he)
        · exact .inl (.underIn hm hx h')
        · exact .inr (.array hm hx he h')
    | string _ _ | integer _ _ | float _ _ | boolean _ _ | dateTime _ _ =>
      have : k = pre ++ tk := by simpa using hk
      subst this; exact .inl (.leaf hm (by simp) (by simp))

def IsDeepKey (k : Name) : Prop :=
  ∃ pre, k = .str pre "too deep"

theorem keysOf_deep {fuel : Nat} {pre : Name} {t : Lake.Toml.Table} (h : Deeper fuel t) :
    ∃ k ∈ keysOf fuel pre t, IsDeepKey k := by
  induction h generalizing pre with
  | zero => exact ⟨.str pre "too deep", by simp [keysOf], pre, rfl⟩
  | @table _ k r sub _ hm he _ ih =>
    obtain ⟨d, hd, hdeep⟩ := ih (pre := pre ++ k)
    exact ⟨d, by simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]; exact ⟨(k, .table r sub), hm, by simpa [he] using hd⟩, hdeep⟩
  | @array _ k r xs _ sub _ hm hx he _ ih =>
    obtain ⟨d, hd, hdeep⟩ := ih (pre := pre ++ k)
    have hsub := mem_tablesIn.mpr ⟨_, hx⟩
    have hne : (tablesIn xs).isEmpty = false := by cases hl : tablesIn xs <;> simp_all
    refine ⟨d, ?_, hdeep⟩
    simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]
    exact ⟨(k, .array r xs), hm, by simp only [hne, Bool.false_eq_true, ite_false, List.mem_flatMap]; exact ⟨sub, hsub, by simpa [he] using hd⟩⟩

theorem KeyPath.nonempty {pre : Name} {t : Lake.Toml.Table} {n : Name} (h : KeyPath pre t n) : t.items.isEmpty = false := by
  cases he : t.items.isEmpty with
  | false => rfl
  | true => have := Array.isEmpty_iff.mp he; cases h <;> simp_all

theorem keysOf_complete {pre : Name} {t : Lake.Toml.Table} {n : Name} (h : KeyPath pre t n) :
    ∀ fuel, n ∈ keysOf fuel pre t ∨ ∃ k ∈ keysOf fuel pre t, IsDeepKey k := by
  have zero {pre : Name} {t : Lake.Toml.Table} : ∃ k ∈ keysOf 0 pre t, IsDeepKey k :=
    ⟨.str pre "too deep", by simp [keysOf], pre, rfl⟩
  induction h with
  | @leaf pre k v t hm hv ha =>
    rintro (_ | fuel)
    · exact .inr zero
    · left; simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]; refine ⟨(k, v), hm, ?_⟩
      cases v with
      | table' r sub => exact absurd rfl (hv r sub)
      | array r xs =>
        have hnone : tablesIn xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ hs =>
          let ⟨_, hx⟩ := mem_tablesIn.mp hs; ha r xs rfl _ _ hx
        simp [hnone]
      | string | integer | float | boolean | dateTime => simp
  | @empty pre k r sub t hm he =>
    rintro (_ | fuel)
    · exact .inr zero
    · exact .inl (by simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]; exact ⟨(k, .table r sub), hm, by simp [he]⟩)
  | @under pre k r sub t n hm hn ih =>
    rintro (_ | fuel)
    · exact .inr zero
    · have hin {x} (hx : x ∈ keysOf fuel (pre ++ k) sub) : x ∈ keysOf (fuel + 1) pre t := by
        simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]
        exact ⟨(k, .table r sub), hm, by simpa [hn.nonempty] using hx⟩
      exact (ih fuel).imp hin fun ⟨d, hd, hdeep⟩ => ⟨d, hin hd, hdeep⟩
  | @emptyIn pre k r xs _ sub t hm hx he =>
    rintro (_ | fuel)
    · exact .inr zero
    · left; simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]; refine ⟨(k, .array r xs), hm, ?_⟩
      have hsub := mem_tablesIn.mpr ⟨_, hx⟩
      dsimp only
      split
      · simp
      · exact List.mem_flatMap.mpr ⟨sub, hsub, by simp [he]⟩
  | @underIn pre k r xs _ sub t n hm hx hn ih =>
    rintro (_ | fuel)
    · exact .inr zero
    · have hsub := mem_tablesIn.mpr ⟨_, hx⟩
      have hin {x} (hx' : x ∈ keysOf fuel (pre ++ k) sub) : x ∈ keysOf (fuel + 1) pre t := by
        simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff]; refine ⟨(k, .array r xs), hm, ?_⟩
        dsimp only; split
        · rename_i he; rw [List.isEmpty_iff.mp he] at hsub; cases hsub
        · exact List.mem_flatMap.mpr ⟨sub, hsub, by simpa [hn.nonempty] using hx'⟩
      exact (ih fuel).imp hin fun ⟨d, hd, hdeep⟩ => ⟨d, hin hd, hdeep⟩

theorem deepKey_not_admitted {k : Name} (h : IsDeepKey k) : ¬ ConfigKeyAdmitted k := by
  obtain ⟨pre, rfl⟩ := h
  rintro (h | h | ⟨o, ho, he⟩)
  · exact (by decide +kernel : ∀ k ∈ configKeys, k.getString! ≠ "too deep") _ h rfl
  · exact (by decide +kernel : ∀ k ∈ leancArgKeys, k.getString! ≠ "too deep") _ h rfl
  · exact (by decide +kernel : ∀ o ∈ options, (`leanOptions ++ o).getString! ≠ "too deep") o ho (he ▸ rfl)

theorem stringItems?_eq_some_iff (vs : List Lake.Toml.Value) (ss : List String) :
    stringItems? vs = some ss ↔ TomlStringList vs ss := by
  induction vs generalizing ss with
  | nil =>
    constructor
    · intro h; simp [stringItems?] at h; subst h; exact .nil
    · intro h; cases h; rfl
  | cons v rest ih =>
    cases v with
    | string r s =>
      simp only [stringItems?]
      cases hrest : stringItems? rest with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h with
          | cons htl => rw [(ih _).mpr htl] at hrest; cases hrest
      | some tl =>
        constructor
        · intro h; cases Option.some.inj h; exact .cons ((ih tl).mp hrest)
        · intro h; cases h with
          | cons htl =>
            have he := (ih _).mpr htl
            rw [hrest] at he
            cases Option.some.inj he
            rfl
    | integer _ _ | float _ _ | boolean _ _ | dateTime _ _ | array _ _ | table' _ _ =>
      constructor
      · intro h; simp [stringItems?] at h
      · intro h; cases h

theorem leancArgValueOf_rep (v : Lake.Toml.Value) : TomlValueRep v (leancArgValueOf v) := by
  cases v with
  | array r xs =>
    simp only [leancArgValueOf]
    cases hs : stringItems? xs.toList with
    | some args => exact ⟨r, xs, rfl, (stringItems?_eq_some_iff xs.toList args).mp hs⟩
    | none =>
      intro r' xs' args heq hsl
      cases heq
      rw [(stringItems?_eq_some_iff xs.toList args).mpr hsl] at hs
      cases hs
  | string _ _ | integer _ _ | float _ _ | boolean _ _ | dateTime _ _ | table' _ _ =>
    intro r' xs' args heq; cases heq

theorem tomlStringList_all_iff {vs : List Lake.Toml.Value} {ss : List String}
    (h : TomlStringList vs ss) :
    (∀ s ∈ ss, s ∈ leancArgs) ↔ ∀ x ∈ vs, ∃ r s, x = .string r s ∧ s ∈ leancArgs := by
  induction h with
  | nil => simp
  | cons _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, ih]
    exact and_congr ⟨fun hs => ⟨_, _, rfl, hs⟩, fun ⟨_, _, heq, hs⟩ => by cases heq; exact hs⟩ Iff.rfl

theorem leancArgValueOf_admitted_iff (v : Lake.Toml.Value) :
    leancArgValueAdmitted (leancArgValueOf v) = true ↔ TomlLeancArgAdmitted v := by
  rw [leancArgValueAdmitted_iff]
  cases v with
  | array r xs =>
    simp only [leancArgValueOf, TomlLeancArgAdmitted]
    cases hs : stringItems? xs.toList with
    | some args =>
      have hsl := (stringItems?_eq_some_iff xs.toList args).mp hs
      simp only [LeancArgValueAdmitted, tomlStringList_all_iff hsl]
      constructor
      · intro h; exact ⟨r, xs, rfl, fun x hx => h x (Array.mem_toList_iff.mpr hx)⟩
      · rintro ⟨_, _, heq, h⟩ x hx; cases heq; exact h x (Array.mem_toList_iff.mp hx)
    | none =>
      simp only [LeancArgValueAdmitted, false_iff]
      rintro ⟨_, _, heq, hall⟩
      cases heq
      have hex : ∃ args, TomlStringList xs.toList args := by
        have hgo : ∀ l : List Lake.Toml.Value, (∀ x ∈ l, ∃ r' s, x = .string r' s) → ∃ args, TomlStringList l args := by
          intro l
          induction l with
          | nil => intro _; exact ⟨[], .nil⟩
          | cons x rest ih =>
            intro h
            obtain ⟨r', s, rfl⟩ := h x (List.mem_cons_self ..)
            obtain ⟨args, hargs⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
            exact ⟨s :: args, .cons hargs⟩
        exact hgo xs.toList fun x hx =>
          let ⟨r', s, hx', _⟩ := hall x (Array.mem_toList_iff.mp hx)
          ⟨r', s, hx'⟩
      obtain ⟨args, hargs⟩ := hex
      rw [(stringItems?_eq_some_iff xs.toList args).mpr hargs] at hs
      cases hs
  | string _ _ | integer _ _ | float _ _ | boolean _ _ | dateTime _ _ | table' _ _ =>
    simp [leancArgValueOf, LeancArgValueAdmitted, TomlLeancArgAdmitted]

theorem ValueAt.nonempty {pre : Name} {t : Lake.Toml.Table} {k : Name} {v : Lake.Toml.Value}
    (h : ValueAt pre t k v) : t.items.isEmpty = false := by
  cases he : t.items.isEmpty with
  | false => rfl
  | true => have := Array.isEmpty_iff.mp he; cases h <;> simp_all

theorem leancArgEntriesOf_sound (fuel : Nat) (pre : Name) (t : Lake.Toml.Table) (k : Name) (val : LeancArgValue)
    (h : (k, val) ∈ leancArgEntriesOf fuel pre t) :
    k ∈ leancArgKeys ∧ ∃ v, ValueAt pre t k v ∧ val = leancArgValueOf v := by
  induction fuel generalizing pre t k val with
  | zero => simp [leancArgEntriesOf] at h
  | succ fuel ih =>
    simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append] at h
    obtain ⟨⟨tk, v⟩, hm, hhere | hbelow⟩ := h
    · split at hhere
      · rename_i hct
        have heq := List.mem_singleton.mp hhere
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨List.contains_iff_mem.mp hct, v, .here hm, rfl⟩
      · cases hhere
    · cases v with
      | table' r sub =>
        dsimp only at hbelow
        split at hbelow
        · cases hbelow
        · obtain ⟨hkm, v', hv', hval⟩ := ih (pre ++ tk) sub k val hbelow
          exact ⟨hkm, v', .under hm hv', hval⟩
      | array r xs =>
        dsimp only at hbelow
        obtain ⟨sub, hsub, hmem⟩ := List.mem_flatMap.mp hbelow
        obtain ⟨_, hx⟩ := mem_tablesIn.mp hsub
        split at hmem
        · cases hmem
        · obtain ⟨hkm, v', hv', hval⟩ := ih (pre ++ tk) sub k val hmem
          exact ⟨hkm, v', .underIn hm hx hv', hval⟩
      | string _ _ | integer _ _ | float _ _ | boolean _ _ | dateTime _ _ =>
        cases hbelow

theorem leancArgEntriesOf_complete {pre : Name} {t : Lake.Toml.Table} {k : Name} {v : Lake.Toml.Value}
    (h : ValueAt pre t k v) (hk : k ∈ leancArgKeys) :
    ∀ fuel, (k, leancArgValueOf v) ∈ leancArgEntriesOf fuel pre t ∨ Deeper fuel t := by
  induction h with
  | @here pre tk v t hm =>
    rintro (_ | fuel)
    · exact .inr .zero
    · left
      simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append]
      exact ⟨(tk, v), hm, .inl (by simp [hk])⟩
  | @under pre tk r sub t n v hm hv ih =>
    rintro (_ | fuel)
    · exact .inr .zero
    · rcases ih hk fuel with hin | hdeep
      · left
        simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append]
        exact ⟨(tk, .table r sub), hm, .inr (by simpa [hv.nonempty] using hin)⟩
      · exact .inr (.table hm hv.nonempty hdeep)
  | @underIn pre tk r xs r' sub t n v hm hx hv ih =>
    rintro (_ | fuel)
    · exact .inr .zero
    · rcases ih hk fuel with hin | hdeep
      · left
        simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append]
        refine ⟨(tk, .array r xs), hm, .inr ?_⟩
        exact List.mem_flatMap.mpr ⟨sub, mem_tablesIn.mpr ⟨_, hx⟩, by simpa [hv.nonempty] using hin⟩
      · exact .inr (.array hm hx hv.nonempty hdeep)

theorem keysOf_leancArg_in_entries (fuel : Nat) (pre : Name) (t : Lake.Toml.Table) (k : Name)
    (hk : k ∈ keysOf fuel pre t) (hl : k ∈ leancArgKeys) :
    ∃ val, (k, val) ∈ leancArgEntriesOf fuel pre t := by
  induction fuel generalizing pre t k with
  | zero =>
    simp only [keysOf, List.mem_singleton] at hk
    subst hk
    exact absurd rfl ((by decide +kernel : ∀ n ∈ leancArgKeys, n.getString! ≠ "too deep") _ hl)
  | succ fuel ih =>
    simp only [keysOf, List.mem_flatMap, Array.mem_toList_iff] at hk
    obtain ⟨⟨tk, v⟩, hm, hmem⟩ := hk
    have hhere (heq : k = pre ++ tk) : ∃ val, (k, val) ∈ leancArgEntriesOf (fuel + 1) pre t := by
      subst heq
      refine ⟨leancArgValueOf v, ?_⟩
      simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append]
      exact ⟨(tk, v), hm, .inl (by simp [hl])⟩
    cases v with
    | table' r sub =>
      dsimp only at hmem
      cases he : sub.items.isEmpty with
      | true =>
        simp only [he, ↓reduceIte, List.mem_singleton] at hmem
        exact hhere hmem
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨val, hval⟩ := ih (pre ++ tk) sub k hmem hl
        refine ⟨val, ?_⟩
        simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append]
        exact ⟨(tk, .table r sub), hm, .inr (by simpa [he] using hval)⟩
    | array r xs =>
      dsimp only at hmem
      split at hmem
      · exact hhere (List.mem_singleton.mp hmem)
      · obtain ⟨sub, hsub, hu⟩ := List.mem_flatMap.mp hmem
        cases he : sub.items.isEmpty with
        | true =>
          simp only [he, ↓reduceIte, List.mem_singleton] at hu
          exact hhere hu
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at hu
          obtain ⟨val, hval⟩ := ih (pre ++ tk) sub k hu hl
          refine ⟨val, ?_⟩
          simp only [leancArgEntriesOf, List.mem_flatMap, Array.mem_toList_iff, List.mem_append]
          exact ⟨(tk, .array r xs), hm, .inr (List.mem_flatMap.mpr ⟨sub, hsub, by simpa [he] using hval⟩)⟩
    | string _ _ | integer _ _ | float _ _ | boolean _ _ | dateTime _ _ =>
      exact hhere (List.mem_singleton.mp hmem)

def tomlTable (items : Array (Name × Lake.Toml.Value)) : Lake.Toml.Table :=
  { items := items, indices := {} }

def tomlConfigAdmitted (t : Lake.Toml.Table) : Bool :=
  (Stage.ofConfig (some leanToolchain) (keysOf 8 .anonymous t) (leancArgEntriesOf 8 .anonymous t)).isOk

theorem toml_moreLeancArgs_admitted_cases :
    tomlConfigAdmitted (tomlTable #[(`name, .string .missing "pkg"),
      (`moreLeancArgs, .array .missing #[.string .missing "-ffp-contract=off", .string .missing "-fno-fast-math"])]) = true ∧
    tomlConfigAdmitted (tomlTable #[(`name, .string .missing "pkg"),
      (`lean_lib, .array .missing #[.table .missing (tomlTable #[(`name, .string .missing "Lib"),
        (`moreLeancArgs, .array .missing #[.string .missing "-ffp-contract=off", .string .missing "-fno-fast-math"])])])]) = true ∧
    tomlConfigAdmitted (tomlTable #[(`name, .string .missing "pkg"),
      (`moreLeancArgs, .array .missing #[])]) = true := by
  decide +kernel

theorem toml_moreLeancArgs_refused_attacks :
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .string .missing "-ffp-contract=off")]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .integer .missing 1)]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .array .missing #[.array .missing #[.string .missing "-ffp-contract=off"]])]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .array .missing #[.string .missing "-ffp-contract=off", .integer .missing 1])]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .table .missing (tomlTable #[]))]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .table .missing (tomlTable #[(.str .anonymous "-ffp-contract=off", .integer .missing 1)]))]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .array .missing #[.table .missing (tomlTable #[])])]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`moreLeancArgs, .array .missing #[.string .missing "-ffp-contract=off", .string .missing "-include", .string .missing "evil.h"])]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`lean_lib, .array .missing #[
      .table .missing (tomlTable #[(`name, .string .missing "A"), (`moreLeancArgs, .array .missing #[.string .missing "-ffp-contract=off"])]),
      .table .missing (tomlTable #[(`name, .string .missing "B"), (`moreLeancArgs, .array .missing #[.string .missing "-ffast-math"])])])]) = false ∧
    tomlConfigAdmitted (tomlTable #[(`lean_exe, .array .missing #[
      .table .missing (tomlTable #[(`name, .string .missing "exe"), (`moreLeancArgs, .array .missing #[.string .missing "-ffp-contract=off"])])])]) = false := by
  decide +kernel

def remaining : List (Name × Array Import) → List Name → Nat
  | [], _ => 0
  | (k, v) :: hs, seen => (if seen.contains k then 0 else v.size) + remaining hs seen

theorem remaining_nil (hs : List (Name × Array Import)) :
    remaining hs [] = (hs.map (·.2.size)).sum := by
  induction hs with
  | nil => rfl
  | cons x hs ih => simp [remaining, ih]

theorem remaining_mono (hs : List (Name × Array Import)) (seen : List Name) (m : Name) :
    remaining hs (m :: seen) ≤ remaining hs seen := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons x hs ih =>
    simp only [remaining]
    split <;> split <;> simp_all
    omega

theorem remaining_step (hs : List (Name × Array Import)) (seen : List Name) (m : Name)
    (hm : seen.contains m = false) :
    ((hs.lookup m).getD #[]).size + remaining hs (m :: seen) ≤ remaining hs seen := by
  induction hs with
  | nil => simp [remaining]
  | cons x hs ih =>
    obtain ⟨k, v⟩ := x
    simp only [remaining, List.lookup_cons]
    by_cases hk : m = k
    · subst hk; have := remaining_mono hs seen m
      simp only [Option.getD_some, List.contains_cons, beq_self_eq_true, Bool.true_or,
        ite_true, hm, Bool.false_eq_true, ite_false]; omega
    · have hne : (m == k) = false := by simpa using hk
      rw [hne]; split <;> split <;> simp_all <;> omega

theorem visible_closed (hs : List (Name × Array Import)) (held : List Name) (fuel : Nat)
    (todo seen : List Name) (hf : todo.length + remaining hs seen ≤ fuel) :
    (∀ x ∈ visibleToolchain (fun n => hs.lookup n) held.contains todo seen fuel, x ∈ held) ∧
    ∃ S : List Name, (∀ m ∈ seen, m ∈ S) ∧
      (∀ m ∈ todo, m ∈ visibleToolchain (fun n => hs.lookup n) held.contains todo seen fuel ∨ m ∈ S) ∧
      ∀ s ∈ S, s ∉ seen → s ∉ held ∧ ∀ i ∈ (hs.lookup s).getD #[], i.isExported = true →
        i.module ∈ visibleToolchain (fun n => hs.lookup n) held.contains todo seen fuel ∨
          i.module ∈ S := by
  induction fuel generalizing todo seen with
  | zero =>
    cases todo with
    | nil => exact ⟨by simp [visibleToolchain], seen, fun _ h => h, by simp, fun _ h h' => absurd h h'⟩
    | cons _ _ => simp at hf
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨by simp [visibleToolchain], seen, fun _ h => h, by simp, fun _ h h' => absurd h h'⟩
    | cons m rest =>
      simp only [List.length_cons] at hf
      simp only [visibleToolchain]
      by_cases hm : held.contains m = true
      · simp only [hm, ite_true]
        obtain ⟨h1, S, h2, h3, h4⟩ := ih rest seen (by omega)
        refine ⟨List.forall_mem_cons.mpr ⟨List.contains_iff_mem.mp hm, h1⟩, S, h2,
          List.forall_mem_cons.mpr ⟨.inl (List.mem_cons_self ..),
            fun n hn => (h3 n hn).imp_left (List.mem_cons_of_mem m)⟩, fun s hs' hns => ?_⟩
        obtain ⟨h5, h6⟩ := h4 s hs' hns
        exact ⟨h5, fun i hi he => (h6 i hi he).imp_left (List.mem_cons_of_mem m)⟩
      · simp only [hm, Bool.false_eq_true, ite_false]
        by_cases hsn : seen.contains m = true
        · simp only [hsn, ite_true]
          obtain ⟨h1, S, h2, h3, h4⟩ := ih rest seen (by omega)
          exact ⟨h1, S, h2, List.forall_mem_cons.mpr ⟨.inr (h2 m (List.contains_iff_mem.mp hsn)), h3⟩, h4⟩
        · simp only [hsn, Bool.false_eq_true, ite_false]
          have hstep := remaining_step hs seen m (by simpa using hsn)
          have hlen : (((hs.lookup m).getD #[]).toList.filter (·.isExported) |>.map (·.module)).length ≤
              ((hs.lookup m).getD #[]).size := by
            simp only [List.length_map]
            exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          obtain ⟨h1, S, h2, h3, h4⟩ := ih
            ((((hs.lookup m).getD #[]).toList.filter (·.isExported) |>.map (·.module)) ++ rest) (m :: seen)
            (by simp only [List.length_append]; omega)
          refine ⟨h1, S, fun n hn => h2 n (List.mem_cons_of_mem m hn),
            List.forall_mem_cons.mpr ⟨.inr (h2 m (List.mem_cons_self ..)),
              fun n hn => h3 n (List.mem_append_right _ hn)⟩, fun s hs' hns => ?_⟩
          by_cases hsm : s = m
          · subst hsm
            refine ⟨by simpa using hm, fun i hi he => h3 _ (List.mem_append_left _ ?_)⟩
            exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hi, he⟩, rfl⟩
          · exact h4 s hs' (by simpa [hsm] using hns)

theorem visible_sound (hs : List (Name × Array Import)) (held : List Name) (fuel : Nat)
    (todo seen : List Name) (x : Name)
    (h : x ∈ visibleToolchain (fun n => hs.lookup n) held.contains todo seen fuel) :
    ∃ m ∈ todo, Sees hs held m x := by
  induction fuel generalizing todo seen with
  | zero => simp [visibleToolchain] at h
  | succ fuel ih =>
    cases todo with
    | nil => simp [visibleToolchain] at h
    | cons m rest =>
      simp only [visibleToolchain] at h
      by_cases hm : held.contains m = true
      · simp only [hm, ite_true] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨x, List.mem_cons_self .., .self (by simpa using hm)⟩
        · obtain ⟨n, hn, hs'⟩ := ih rest seen h; exact ⟨n, List.mem_cons_of_mem _ hn, hs'⟩
      · simp only [hm, Bool.false_eq_true, ite_false] at h
        by_cases hsn : seen.contains m = true
        · simp only [hsn, ite_true] at h
          obtain ⟨n, hn, hs'⟩ := ih rest seen h; exact ⟨n, List.mem_cons_of_mem _ hn, hs'⟩
        · simp only [hsn, Bool.false_eq_true, ite_false] at h
          obtain ⟨n, hn, hs'⟩ := ih _ _ h
          rcases List.mem_append.mp hn with hn | hn
          · simp only [List.mem_map, List.mem_filter] at hn
            obtain ⟨i, ⟨hi, he⟩, rfl⟩ := hn
            cases hl : hs.lookup m with
            | none => simp [hl] at hi
            | some imports =>
              simp only [hl, Option.getD_some] at hi
              exact ⟨m, List.mem_cons_self .., .through (by simpa using hm) hl
                (Array.mem_toList_iff.mp hi) he hs'⟩
          · exact ⟨n, List.mem_cons_of_mem _ hn, hs'⟩

theorem mem_visible_iff (hs : List (Name × Array Import)) (held direct : List Name) (fuel : Nat)
    (hf : direct.length + (hs.map (·.2.size)).sum ≤ fuel) (x : Name) :
    x ∈ visibleToolchain (fun n => hs.lookup n) held.contains direct [] fuel ↔
      ∃ m ∈ direct, Sees hs held m x := by
  refine ⟨visible_sound hs held fuel direct [] x, ?_⟩
  rintro ⟨m, hm, hsees⟩
  obtain ⟨h1, S, -, h3, h4⟩ := visible_closed hs held fuel direct [] (by rw [remaining_nil]; exact hf)
  have key : ∀ a b, Sees hs held a b →
      (a ∈ visibleToolchain (fun n => hs.lookup n) held.contains direct [] fuel ∨ a ∈ S) →
      b ∈ visibleToolchain (fun n => hs.lookup n) held.contains direct [] fuel := by
    intro a b hab
    induction hab with
    | self hn => rintro (h | h); exact h; exact absurd hn (h4 _ h (by simp)).1
    | @through a imports i b hna hl hi he _ ih =>
      rintro (h | h); exact absurd (h1 _ h) hna
      exact ih ((h4 _ h (by simp)).2 i (by simp [hl, hi]) he)
  exact key _ _ hsees (h3 m hm)

theorem parseAll_parsed (input : InputContext) (env : E) (state : ModuleParserState) (messages : MessageLog)
    (fuel : Nat) {t : List (Event L E)} {commands : List Syntax} {final : MessageLog}
    (h : Runs (parseAll input env state messages fuel) t (commands, final)) :
    Parsed input env fuel state messages commands final t := by
  induction fuel generalizing state messages t commands final with
  | zero => obtain ⟨rfl, he⟩ := runs_pure_iff.mp h; cases he; exact .stop
  | succ fuel ih =>
    obtain ⟨t₁, t₂, ⟨stx, state', messages'⟩, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
    obtain rfl := runs_call_iff.mp h₁
    dsimp only at h₂
    split at h₂
    · rename_i hterm; obtain ⟨rfl, he⟩ := runs_pure_iff.mp h₂; cases he; exact .last hterm
    · rename_i hterm
      obtain ⟨t₃, t₄, ⟨rest, final'⟩, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
      obtain ⟨rfl, he⟩ := runs_pure_iff.mp h₄; cases he
      exact .next (by simpa using hterm) (by simpa using ih _ _ h₃)

theorem defaultModules_spec (root : Root L) (targets : List Name) {t T : List (Event L E)}
    {b : Except String (List (Name × FilePath))} (hT : ∀ e ∈ t, e ∈ T)
    (h : Runs (defaultModules root targets : Attempt L E _).run t b) :
    (∀ ms, b = .ok ms → DefaultModules T root targets ms ∧ Clean t) ∧
      ((∃ e, b = .error e) → ∃ target lib x, target ∈ targets ∧ root.findLib target = some lib ∧
        (⟨.libModules lib, .error x⟩ : Event L E) ∈ t) ∧ Quiet t := by
  induction targets generalizing t b with
  | nil =>
    rw [defaultModules] at h; obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h
    exact ⟨fun _ he => by cases he; exact ⟨.nil, clean_nil⟩, by simp, quiet_nil⟩
  | cons target targets ih =>
    rw [defaultModules] at h
    obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
    have hT₁ : ∀ e ∈ t₁, e ∈ T := fun e he => hT e (List.mem_append_left _ he)
    have hT₂ : ∀ e ∈ t₂, e ∈ T := fun e he => hT e (List.mem_append_right _ he)
    have here : (∀ a, r = .ok a → Clean t₁ ∧ ∀ ms, DefaultModules T root targets ms →
        DefaultModules T root (target :: targets) (a ++ ms)) ∧
        ((∃ e, r = .error e) → ∃ lib x, root.findLib target = some lib ∧
          (⟨.libModules lib, .error x⟩ : Event L E) ∈ t₁) ∧ Quiet t₁ := by
      rw [modulesOfTarget] at h₁
      cases hl : root.findLib target with
      | some lib =>
        simp only [hl] at h₁
        obtain ⟨t₃, t₄, r', rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h₁
        obtain ⟨r'', h₅, rfl⟩ := runs_attempt_iff.mp h₃
        obtain rfl := runs_call_iff.mp h₅
        cases r'' with
        | ok listed =>
          obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h₄
          exact ⟨fun _ he => by cases he; exact ⟨by clean_events, fun _ hms => .lib hl (hT₁ _ (by simp)) hms⟩,
            by simp, by quiet_events⟩
        | error e =>
          obtain ⟨rfl, rfl⟩ := h₄
          exact ⟨by simp, fun _ => ⟨lib, e, rfl, by simp⟩, by quiet_events⟩
      | none =>
        simp only [hl] at h₁
        cases he : root.findExe target with
        | some m =>
          simp only [he] at h₁; obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h₁
          exact ⟨fun _ ha => by cases ha; exact ⟨clean_nil, fun _ hms => .exe hl he hms⟩, by simp, quiet_nil⟩
        | none =>
          simp only [he] at h₁; obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h₁
          exact ⟨fun _ ha => by cases ha; exact ⟨clean_nil, fun _ hms => .other hl he hms⟩, by simp, quiet_nil⟩
    cases r with
    | error e =>
      obtain ⟨rfl, rfl⟩ := h₂
      obtain ⟨lib, x, hl, hx⟩ := here.2.1 ⟨e, rfl⟩
      exact ⟨by simp, fun _ => ⟨target, lib, x, List.mem_cons_self .., hl, by simpa using hx⟩, by simpa using here.2.2⟩
    | ok a =>
      obtain ⟨t₃, t₄, r', rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h₂
      obtain ⟨i1, i2, i3⟩ := ih (fun e he => hT₂ e (List.mem_append_left _ he)) h₃
      cases r' with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h₄
        obtain ⟨tg, lib, x, hg, hl, hx⟩ := i2 ⟨e, rfl⟩
        exact ⟨by simp, fun _ => ⟨tg, lib, x, List.mem_cons_of_mem _ hg, hl, by simp [hx]⟩, by simpa using here.2.2.append i3⟩
      | ok rest =>
        obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h₄
        obtain ⟨c1, c2⟩ := here.1 a rfl
        obtain ⟨d1, d2⟩ := i1 rest rfl
        exact ⟨fun _ he => by cases he; exact ⟨c2 rest d1, by simpa using c1.append d2⟩, by simp, by simpa using here.2.2.append i3⟩

end RegulaSpecification.Effects
