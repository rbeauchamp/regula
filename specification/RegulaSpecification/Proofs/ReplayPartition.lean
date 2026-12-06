module

public import LeanIntent.Progress
public import Regula.Table
import all Lean.Declaration
import all Regula.Tables
import all Regula.ReplayPartition
import all Regula.Table

@[expose] public section

namespace RegulaSpecification.ReplayPartition

open Lean (ConstantInfo Name)
open LeanIntent
open Regula.ReplayPartition
open Regula.Effect

theorem validateOrder_parts {n : Nat} {depsOf : Nat → List Nat} {order rank : Array Nat}
    (h : validateOrder n depsOf order = some rank) :
    order.size = n ∧
    (∀ u < n, ∃ pos, rank[u]? = some pos ∧ order[pos]? = some u) ∧
    (∀ pos < order.size, ∀ u, order[pos]? = some u → rank[u]? = some pos) ∧
    (∀ pos < order.size, ∀ u, order[pos]? = some u →
      ∀ dep ∈ depsOf u, dep < n ∧ ∃ dPos, rank[dep]? = some dPos ∧ dPos < pos) := by
  unfold validateOrder at h
  split at h
  · cases h
  · rename_i hne
    have hsize : order.size = n := by simpa using hne
    dsimp only at h
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcond
      obtain ⟨⟨hcov, huniq⟩, hacyc⟩ := hcond
      refine ⟨hsize, ?_, ?_, ?_⟩
      · intro u hu
        have hc := hcov u hu
        cases hr : (buildRank n order)[u]? with
        | none => simp [hr] at hc
        | some pos =>
          simp only [hr, beq_iff_eq] at hc
          exact ⟨pos, rfl, hc⟩
      · intro pos hpos u hu
        have hq := huniq pos hpos
        simp only [hu, beq_iff_eq] at hq
        exact hq
      · intro pos hpos u hu dep hdep
        have ha := hacyc pos hpos
        simp only [hu, List.all_eq_true] at ha
        have hd := ha dep hdep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        cases hr : (buildRank n order)[dep]? with
        | none => simp [hr] at hd
        | some dPos =>
          simp only [hr, decide_eq_true_eq] at hd
          exact ⟨hd.1, dPos, rfl, hd.2⟩
    · cases h

theorem validateOrder_covers {n : Nat} {depsOf : Nat → List Nat} {order rank : Array Nat}
    (h : validateOrder n depsOf order = some rank) :
    ∀ u < n, ∃ pos < order.size, order[pos]? = some u := by
  obtain ⟨_, hcov, _, _⟩ := validateOrder_parts h
  intro u hu
  obtain ⟨pos, _, hord⟩ := hcov u hu
  exact ⟨pos, (Array.getElem?_eq_some_iff.mp hord).1, hord⟩

theorem validateOrder_nodup {n : Nat} {depsOf : Nat → List Nat} {order rank : Array Nat}
    (h : validateOrder n depsOf order = some rank) :
    order.toList.Nodup := by
  obtain ⟨_, _, huniq, _⟩ := validateOrder_parts h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hi' : i < order.size := by simpa using hi
  have hj' : j < order.size := by simpa using hj
  have h1 : order[i]? = some order[i] := Array.getElem?_eq_getElem hi'
  have h2 : order[j]? = some order[j] := Array.getElem?_eq_getElem hj'
  have hEq : order[i] = order[j] := heq
  have r1 := huniq i hi' order[i] h1
  have r2 := huniq j hj' order[i] (hEq ▸ h2)
  have : i = j := Option.some.inj (r1.symm.trans r2)
  omega

theorem validateOrder_acyclic_deps {n : Nat} {depsOf : Nat → List Nat} {order rank : Array Nat}
    (h : validateOrder n depsOf order = some rank) :
    ∀ pos < order.size, ∀ u, order[pos]? = some u →
      ∀ dep ∈ depsOf u, ∃ dPos < pos, order[dPos]? = some dep := by
  obtain ⟨_, hcov, _, hacyc⟩ := validateOrder_parts h
  intro pos hpos u hu dep hdep
  obtain ⟨hdepLt, dPos, hr, hlt⟩ := hacyc pos hpos u hu dep hdep
  obtain ⟨dPos', hr', hord⟩ := hcov dep hdepLt
  have hEq : dPos' = dPos := Option.some.inj (hr'.symm.trans hr)
  subst hEq
  exact ⟨dPos', hlt, hord⟩

theorem validateOrder_refuses_cycle (order : Array Nat) :
    validateOrder 2 (fun u => if u == 0 then [1] else [0]) order = none := by
  cases hv : validateOrder 2 (fun u => if u == 0 then [1] else [0]) order with
  | none => rfl
  | some rank =>
    exfalso
    obtain ⟨_, _, huniq, _⟩ := validateOrder_parts hv
    obtain ⟨p0, hp0, hord0⟩ := validateOrder_covers hv 0 (by decide)
    obtain ⟨p1, hp1, hord1⟩ := validateOrder_acyclic_deps hv p0 hp0 0 hord0 1 (by simp)
    have hp1Lt : p1 < order.size := Nat.lt_trans hp1 hp0
    obtain ⟨p0', hp0', hord0'⟩ := validateOrder_acyclic_deps hv p1 hp1Lt 1 hord1 0 (by simp)
    have hp0'Lt : p0' < order.size := Nat.lt_trans hp0' hp1Lt
    have hr0 := huniq p0 hp0 0 hord0
    have hr0' := huniq p0' hp0'Lt 0 hord0'
    have hEq : p0 = p0' := Option.some.inj (hr0.symm.trans hr0')
    omega

theorem mem_unitDeps_fold_mono (owner : Std.HashMap Name Nat) (l : List Name)
    (s : Std.HashSet Nat) (a : Array Nat) (v : Nat) (hv : v ∈ a.toList) :
    v ∈ (l.foldl (init := (s, a)) fun (s, a) y =>
      match owner[y]? with
      | some z => if s.contains z then (s, a) else (s.insert z, a.push z)
      | none => (s, a)).2.toList := by
  induction l generalizing s a with
  | nil => exact hv
  | cons y ys ihy =>
    simp only [List.foldl_cons]
    cases owner[y]? with
    | none => exact ihy s a hv
    | some z =>
      by_cases hc : s.contains z = true
      · simp only [hc, ↓reduceIte]
        exact ihy s a hv
      · have hcf : s.contains z = false := by simpa using hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact ihy (s.insert z) (a.push z) (by simp [hv])

theorem mem_unitDeps_fold (owner : Std.HashMap Name Nat) (ds : List Name)
    (seen : Std.HashSet Nat) (acc : Array Nat) (d : Name) (du : Nat)
    (hd : d ∈ ds) (ho : owner[d]? = some du) :
    seen.contains du = true ∨ du ∈ (ds.foldl (init := (seen, acc)) fun (s, a) x =>
      match owner[x]? with
      | some y => if s.contains y then (s, a) else (s.insert y, a.push y)
      | none => (s, a)).2.toList := by
  induction ds generalizing seen acc with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | hd'
    · rw [ho]
      by_cases hs : seen.contains du = true
      · exact .inl hs
      · have hsf : seen.contains du = false := by simpa using hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact .inr (mem_unitDeps_fold_mono owner xs (seen.insert du) (acc.push du) du (by simp))
    · cases hox : owner[x]? with
      | none => exact ih seen acc hd'
      | some y =>
        by_cases hsy : seen.contains y = true
        · simp only [hsy, ↓reduceIte]
          exact ih seen acc hd'
        · have hsyf : seen.contains y = false := by simpa using hsy
          simp only [hsyf, Bool.false_eq_true, ↓reduceIte]
          rcases ih (seen.insert y) (acc.push y) hd' with hmem | hmem
          · rw [Std.HashSet.contains_insert] at hmem
            rcases Bool.or_eq_true _ _ ▸ hmem with heq | hs
            · have hy : y = du := beq_iff_eq.mp heq
              subst hy
              exact .inr (mem_unitDeps_fold_mono owner xs (seen.insert y) (acc.push y) y (by simp))
            · exact .inl hs
          · exact .inr hmem

theorem mem_unitDeps {units : Array ReplayUnit} {owner : Std.HashMap Name Nat} {u : Nat}
    {unit : ReplayUnit} (hu : units[u]? = some unit) {d : Name} {du : Nat}
    (hd : d ∈ unit.deps) (ho : owner[d]? = some du) :
    du ∈ unitDeps units owner u := by
  unfold unitDeps
  rw [hu]
  rcases mem_unitDeps_fold owner unit.deps {} #[] d du hd ho with h | h
  · simp at h
  · exact h

theorem buildBatchesGo_flatten (units : Array ReplayUnit) (cap : Nat)
    (xs : List Nat) (done : Array Batch) (cur : Array Nat) :
    (buildBatchesGo units cap xs done cur).toList.flatMap (·.unitIndices.toList) =
      done.toList.flatMap (·.unitIndices.toList) ++ cur.toList ++
        xs.filter (isDeclUnit units) := by
  induction xs generalizing done cur with
  | nil =>
    simp only [buildBatchesGo, List.filter_nil, List.append_nil]
    split
    · rename_i he
      have hc : cur.toList = [] := by simpa [Array.isEmpty_iff] using he
      simp [hc]
    · simp [List.flatMap_append]
  | cons u rest ih =>
    simp only [buildBatchesGo, List.filter_cons]
    cases hd : isDeclUnit units u with
    | true =>
      simp only [↓reduceIte]
      split
      · rw [ih]
        simp [List.flatMap_append, List.append_assoc]
      · rw [ih]
        simp [List.append_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      split
      · rename_i he
        have hc : cur.toList = [] := by simpa [Array.isEmpty_iff] using he
        simp [hc]
      · simp [List.flatMap_append, List.append_assoc]

theorem buildBatches_partition (units : Array ReplayUnit) (order : Array Nat) (batchSize : Nat) :
    (buildBatches units order batchSize).toList.flatMap (·.unitIndices.toList) =
      order.toList.filter (isDeclUnit units) := by
  unfold buildBatches
  simpa using buildBatchesGo_flatten units (max 1 batchSize) order.toList #[] #[]

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem listRel_forall_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨b, hb, hrb⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

theorem mem_quotOwnedNames (entries : List (Name × Lean.QuotVal)) (k : Name) :
    k ∈ quotOwnedNames entries ↔ k ∈ entries.map (·.1) ∨ k ∈ quotCompanions := by
  unfold quotOwnedNames
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
  by_cases h : k ∈ entries.map (·.1)
  · simp [h]
  · simp [h]

def CtorMatches (constants : Std.HashMap Name ConstantInfo) (tName cName : Name)
    (c : Lean.Constructor) : Prop :=
  ∃ cv : Lean.ConstructorVal,
    constants[cName]? = some (.ctorInfo cv) ∧
    isSafeReplayable (.ctorInfo cv) = true ∧
    cv.name = cName ∧
    cv.induct = tName ∧
    c = { name := cv.name, type := cv.type }

def InductTypeMatches (constants : Std.HashMap Name ConstantInfo)
    (lparams : List Name) (nparams : Nat) (all : List Name)
    (tName : Name) (it : Lean.InductiveType) : Prop :=
  ∃ ti : Lean.InductiveVal,
    constants[tName]? = some (.inductInfo ti) ∧
    isSafeReplayable (.inductInfo ti) = true ∧
    ti.name = tName ∧
    ti.all = all ∧
    ti.levelParams = lparams ∧
    ti.numParams = nparams ∧
    it.name = ti.name ∧
    it.type = ti.type ∧
    ListRel (CtorMatches constants tName) ti.ctors it.ctors

def UnitFidelity (constants : Std.HashMap Name ConstantInfo) : ReplayUnit → Prop
  | .decl n d deps =>
    (∃ v, constants[n]? = some (.axiomInfo v) ∧ isSafeReplayable (.axiomInfo v) = true ∧
      v.name = n ∧ d = .axiomDecl v ∧ ∀ x ∈ infoDeps (.axiomInfo v), x ∈ deps) ∨
    (∃ v, constants[n]? = some (.defnInfo v) ∧ isSafeReplayable (.defnInfo v) = true ∧
      v.name = n ∧ d = .defnDecl v ∧ ∀ x ∈ infoDeps (.defnInfo v), x ∈ deps) ∨
    (∃ v, constants[n]? = some (.thmInfo v) ∧ isSafeReplayable (.thmInfo v) = true ∧
      v.name = n ∧ d = .thmDecl v ∧ ∀ x ∈ infoDeps (.thmInfo v), x ∈ deps) ∨
    (∃ v, constants[n]? = some (.opaqueInfo v) ∧ isSafeReplayable (.opaqueInfo v) = true ∧
      v.name = n ∧ d = .opaqueDecl v ∧ ∀ x ∈ infoDeps (.opaqueInfo v), x ∈ deps)
  | .induct rep all d ctors recs deps =>
    all.head? = some rep ∧
    (∃ lparams nparams indTypes,
      d = .inductDecl lparams nparams indTypes false ∧
      ListRel (InductTypeMatches constants lparams nparams all) all indTypes) ∧
    (∀ p ∈ ctors, constants[p.1]? = some (.ctorInfo p.2) ∧
      isSafeReplayable (.ctorInfo p.2) = true ∧ p.2.name = p.1 ∧ p.2.induct ∈ all) ∧
    (∀ tName ∈ all, ∀ ti, constants[tName]? = some (.inductInfo ti) →
      ∀ cName ∈ ti.ctors, ∃ cv, (cName, cv) ∈ ctors) ∧
    (∀ p ∈ recs, constants[p.1]? = some (.recInfo p.2) ∧
      isSafeReplayable (.recInfo p.2) = true ∧ p.2.name = p.1 ∧ p.2.all = all) ∧
    (∀ rName rv, constants[rName]? = some (.recInfo rv) →
      isSafeReplayable (.recInfo rv) = true → rv.all = all → (rName, rv) ∈ recs) ∧
    (∀ tName ∈ all, ∀ ti, constants[tName]? = some (.inductInfo ti) →
      (∀ x ∈ ti.type.getUsedConstants.toList,
        x ∉ (ReplayUnit.induct rep all d ctors recs deps).ownedNames → x ∈ deps) ∧
      (∀ cName ∈ ti.ctors, ∀ cv, constants[cName]? = some (.ctorInfo cv) →
        ∀ x ∈ cv.type.getUsedConstants.toList,
          x ∉ (ReplayUnit.induct rep all d ctors recs deps).ownedNames → x ∈ deps))
  | .quot entries deps =>
    entries ≠ [] ∧
    (∀ p ∈ entries, constants[p.1]? = some (.quotInfo p.2) ∧ p.2.name = p.1) ∧
    (∀ qName qv, constants[qName]? = some (.quotInfo qv) → (qName, qv) ∈ entries) ∧
    `Eq ∈ deps

def UnitCoversConstant (k : Name) : ConstantInfo → ReplayUnit → Prop
  | .axiomInfo v, unit => ∃ deps, unit = .decl k (.axiomDecl v) deps
  | .defnInfo v, unit => ∃ deps, unit = .decl k (.defnDecl v) deps
  | .thmInfo v, unit => ∃ deps, unit = .decl k (.thmDecl v) deps
  | .opaqueInfo v, unit => ∃ deps, unit = .decl k (.opaqueDecl v) deps
  | .inductInfo _, unit => ∃ rep all d ctors recs deps,
      unit = .induct rep all d ctors recs deps ∧ k ∈ all
  | .ctorInfo cv, unit => ∃ rep all d ctors recs deps,
      unit = .induct rep all d ctors recs deps ∧ (k, cv) ∈ ctors
  | .recInfo rv, unit => ∃ rep all d ctors recs deps,
      unit = .induct rep all d ctors recs deps ∧ (k, rv) ∈ recs
  | .quotInfo qv, unit => ∃ entries deps, unit = .quot entries deps ∧ (k, qv) ∈ entries

theorem unitCoversConstant_owned {k : Name} {ci : ConstantInfo} {unit : ReplayUnit}
    (h : UnitCoversConstant k ci unit) : k ∈ unit.ownedNames := by
  cases ci with
  | axiomInfo v =>
    obtain ⟨deps, rfl⟩ := h
    simp [ReplayUnit.ownedNames]
  | defnInfo v =>
    obtain ⟨deps, rfl⟩ := h
    simp [ReplayUnit.ownedNames]
  | thmInfo v =>
    obtain ⟨deps, rfl⟩ := h
    simp [ReplayUnit.ownedNames]
  | opaqueInfo v =>
    obtain ⟨deps, rfl⟩ := h
    simp [ReplayUnit.ownedNames]
  | inductInfo iv =>
    obtain ⟨rep, all, d, ctors, recs, deps, rfl, hk⟩ := h
    simp [ReplayUnit.ownedNames, hk]
  | ctorInfo cv =>
    obtain ⟨rep, all, d, ctors, recs, deps, rfl, hk⟩ := h
    simp only [ReplayUnit.ownedNames, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(k, cv), hk, rfl⟩)
  | recInfo rv =>
    obtain ⟨rep, all, d, ctors, recs, deps, rfl, hk⟩ := h
    simp only [ReplayUnit.ownedNames, List.mem_append, List.mem_map]
    exact .inr ⟨(k, rv), hk, rfl⟩
  | quotInfo qv =>
    obtain ⟨entries, deps, rfl, hk⟩ := h
    rw [ReplayUnit.ownedNames, mem_quotOwnedNames]
    exact .inl (List.mem_map.mpr ⟨(k, qv), hk, rfl⟩)

def PlanValid (constants : Std.HashMap Name ConstantInfo) (plan : ReplayPlan) : Prop :=
  plan.order.size = plan.units.size ∧
  (∀ u < plan.units.size, ∀ unit, plan.units[u]? = some unit → UnitFidelity constants unit) ∧
  (∀ k ci, constants[k]? = some ci → isSafeReplayable ci = true →
    ci.name = k ∧ ∃ i < plan.order.size, ∃ u unit,
      plan.order[i]? = some u ∧ plan.units[u]? = some unit ∧ UnitCoversConstant k ci unit) ∧
  (∀ (u₁ u₂ : Nat) (unit₁ unit₂ : ReplayUnit) (k : Name),
    plan.units[u₁]? = some unit₁ → plan.units[u₂]? = some unit₂ →
    k ∈ unit₁.ownedNames → k ∈ unit₂.ownedNames → u₁ = u₂) ∧
  plan.order.toList.Nodup ∧
  (∀ i < plan.order.size, ∀ u unit,
    plan.order[i]? = some u → plan.units[u]? = some unit →
    ∀ d ∈ unit.deps,
      ((∃ ci, constants[d]? = some ci ∧ isSafeReplayable ci = true) ∨
        (d ∈ quotCompanions ∧ ∃ (qk : Name) (qv : Lean.QuotVal), constants[qk]? = some (.quotInfo qv))) →
      ∃ j < i, ∃ du dUnit,
        plan.order[j]? = some du ∧ plan.units[du]? = some dUnit ∧ d ∈ dUnit.ownedNames) ∧
  (plan.batches.toList.flatMap (·.unitIndices.toList) =
    plan.order.toList.filter (isDeclUnit plan.units))

theorem safeCovered_spec {constants : Std.HashMap Name ConstantInfo}
    {owner : Std.HashMap Name Nat} {units : Array ReplayUnit}
    (h : safeCovered constants owner units = true) {k : Name} {ci : ConstantInfo}
    (hk : constants[k]? = some ci) (hs : isSafeReplayable ci = true) :
    ci.name = k ∧ ∃ u unit, owner[k]? = some u ∧ units[u]? = some unit ∧ k ∈ unit.ownedNames := by
  unfold safeCovered at h
  rw [List.all_eq_true] at h
  have hmem : (k, ci) ∈ constants.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hk
  have hkc := h (k, ci) hmem
  simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists] at hkc
  obtain ⟨hname, u, hu⟩ := hkc
  refine ⟨hname, u, ?_⟩
  unfold unitOf at hu
  cases ho : owner[k]? with
  | none => simp [ho] at hu
  | some u' =>
    simp only [ho] at hu
    cases hun : units[u']? with
    | none => simp [hun] at hu
    | some unit =>
      simp only [hun] at hu
      split at hu
      · rename_i hown
        cases hu
        exact ⟨unit, rfl, hun, List.contains_iff_mem.mp hown⟩
      · cases hu

theorem ownersUnique_spec {owner : Std.HashMap Name Nat} {units : Array ReplayUnit}
    (h : ownersUnique owner units = true) {u : Nat} {unit : ReplayUnit}
    (hu : units[u]? = some unit) {k : Name} (hk : k ∈ unit.ownedNames) :
    owner[k]? = some u := by
  unfold ownersUnique at h
  rw [List.all_eq_true] at h
  have huLt : u < units.size := (Array.getElem?_eq_some_iff.mp hu).1
  have h1 := h u (List.mem_range.mpr huLt)
  simp only [hu, List.all_eq_true, beq_iff_eq] at h1
  exact h1 k hk

theorem foldl_push_toList {α : Type} (xs : List α) (init : Array α) :
    (xs.foldl (init := init) Array.push).toList = init.toList ++ xs := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Array.toList_push, List.append_assoc, List.singleton_append]

theorem array_foldl_push_toList {α : Type} (xs init : Array α) :
    (xs.foldl (init := init) Array.push).toList = init.toList ++ xs.toList := by
  rw [← Array.foldl_toList]
  exact foldl_push_toList xs.toList init

theorem safeEntries_foldlM {xs : List (Name × ConstantInfo)} {acc out : Array (Name × ConstantInfo)}
    (h : xs.foldlM (m := Except String) (init := acc) (fun acc pair =>
      if pair.2.name == pair.1 then
        Except.ok (acc.push pair)
      else
        Except.error s!"replay constant key {pair.1} disagrees with declaration name {pair.2.name}") =
      Except.ok out) :
    out.toList = acc.toList ++ xs ∧ ∀ pair ∈ xs, pair.2.name = pair.1 := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons p rest ih =>
    simp only [List.foldlM_cons] at h
    split at h
    · rename_i heq
      simp only [bind, Except.bind] at h
      obtain ⟨hout, hall⟩ := ih h
      refine ⟨?_, ?_⟩
      · simpa [Array.toList_push, List.append_assoc] using hout
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact beq_iff_eq.mp heq
        · exact hall q hq'
    · simp only [bind, Except.bind] at h
      cases h

theorem safeEntries_spec {constants : Std.HashMap Name ConstantInfo}
    {entries : Array (Name × ConstantInfo)} (h : safeEntries constants = .ok entries) :
    (∀ k ci, (k, ci) ∈ entries.toList ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true) ∧
    (∀ p ∈ entries.toList, p.2.name = p.1) := by
  unfold safeEntries at h
  obtain ⟨hout, hnames⟩ := safeEntries_foldlM h
  simp only [List.nil_append] at hout
  refine ⟨fun k ci => ?_, fun p hp => hnames p (hout ▸ hp)⟩
  rw [hout, List.mem_mergeSort, List.mem_filter, Std.HashMap.mem_toList_iff_getElem?_eq_some]

theorem safeMap_fold_getElem? {constants : Std.HashMap Name ConstantInfo}
    (xs : List (Name × ConstantInfo)) (hxs : ∀ p ∈ xs, constants[p.1]? = some p.2)
    (init : Std.HashMap Name ConstantInfo) (k : Name) (ci : ConstantInfo) :
    (xs.foldl (init := init) fun m (k, ci) => m.insert k ci)[k]? = some ci ↔
      (k, ci) ∈ xs ∨ (k ∉ xs.map (·.1) ∧ init[k]? = some ci) := by
  induction xs generalizing init with
  | nil => simp
  | cons p rest ih =>
    have hrest : ∀ q ∈ rest, constants[q.1]? = some q.2 :=
      fun q hq => hxs q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, ih hrest, Std.HashMap.getElem?_insert, List.mem_cons,
      List.map_cons, not_or]
    by_cases hpk : p.1 = k
    · subst hpk
      have hpc : constants[p.1]? = some p.2 := hxs p (List.mem_cons_self ..)
      constructor
      · rintro (hr | ⟨_, heq⟩)
        · exact .inl (.inr hr)
        · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at heq
          subst heq
          exact .inl (.inl rfl)
      · rintro ((heq | hr) | ⟨hne, _⟩)
        · have hci : ci = p.2 := congrArg Prod.snd heq
          subst hci
          by_cases hm : p.1 ∈ rest.map (·.1)
          · obtain ⟨q, hq, hqk⟩ := List.mem_map.mp hm
            have hqc : constants[q.1]? = some q.2 := hrest q hq
            have hq2 : q.2 = p.2 := Option.some.inj (hqc.symm.trans (hqk ▸ hpc))
            have hqp : q = (p.1, p.2) := Prod.ext hqk hq2
            exact .inl (hqp ▸ hq)
          · exact .inr ⟨hm, by simp⟩
        · exact .inl hr
        · exact absurd rfl hne.1
    · have hb : (p.1 == k) = false := beq_false_of_ne hpk
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hr | ⟨h1, h2⟩)
        · exact .inl (.inr hr)
        · exact .inr ⟨⟨fun h => hpk h.symm, h1⟩, h2⟩
      · rintro ((heq | hr) | ⟨h1, h2⟩)
        · exact absurd (congrArg Prod.fst heq).symm hpk
        · exact .inl hr
        · exact .inr ⟨h1.2, h2⟩

theorem safeMap_spec {constants : Std.HashMap Name ConstantInfo}
    {entries : Array (Name × ConstantInfo)}
    (hent : ∀ k ci, (k, ci) ∈ entries.toList ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true)
    (k : Name) (ci : ConstantInfo) :
    (entries.foldl (init := ({} : Std.HashMap Name ConstantInfo)) fun m (k, ci) => m.insert k ci)[k]? = some ci ↔
      constants[k]? = some ci ∧ isSafeReplayable ci = true := by
  rw [← Array.foldl_toList, safeMap_fold_getElem? entries.toList (fun p hp => ((hent p.1 p.2).mp hp).1)]
  simp [hent]

theorem recsByAll_fold_mem (xs : List (Name × ConstantInfo))
    (init : Std.HashMap (List Name) (Array (Name × Lean.RecursorVal)))
    (all : List Name) (k : Name) (rv : Lean.RecursorVal) :
    (k, rv) ∈ ((xs.foldl (init := init) fun m (k, ci) =>
      match ci with
      | .recInfo rv => m.insert rv.all ((m.getD rv.all #[]).push (k, rv))
      | _ => m).getD all #[]).toList ↔
      ((k, .recInfo rv) ∈ xs ∧ rv.all = all) ∨ (k, rv) ∈ (init.getD all #[]).toList := by
  induction xs generalizing init with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨pk, pci⟩
    simp only [List.foldl_cons, List.mem_cons]
    cases pci with
    | recInfo prv =>
      rw [ih, Std.HashMap.getD_insert]
      by_cases hall : prv.all = all
      · subst hall
        simp only [beq_self_eq_true, ↓reduceIte, Array.toList_push, List.mem_append,
          List.mem_singleton, Prod.mk.injEq, ConstantInfo.recInfo.injEq]
        constructor
        · rintro (⟨h1, h2⟩ | h | ⟨rfl, rfl⟩)
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inr h
          · exact .inl ⟨.inl ⟨rfl, rfl⟩, rfl⟩
        · rintro (⟨⟨rfl, rfl⟩ | h1, h2⟩ | h)
          · exact .inr (.inr ⟨rfl, rfl⟩)
          · exact .inl ⟨h1, h2⟩
          · exact .inr (.inl h)
      · have hb : (prv.all == all) = false := beq_false_of_ne hall
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, ConstantInfo.recInfo.injEq]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inr h
        · rintro (⟨⟨_, rfl⟩ | h1, h2⟩ | h)
          · exact absurd h2 hall
          · exact .inl ⟨h1, h2⟩
          · exact .inr h
    | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | ctorInfo _ | quotInfo _ =>
      rw [ih]
      simp

theorem recsByAll_spec {entries : Array (Name × ConstantInfo)}
    (all : List Name) (k : Name) (rv : Lean.RecursorVal) :
    (k, rv) ∈ ((entries.foldl (init := ({} : Std.HashMap (List Name) (Array (Name × Lean.RecursorVal))))
      fun m (k, ci) =>
        match ci with
        | .recInfo rv => m.insert rv.all ((m.getD rv.all #[]).push (k, rv))
        | _ => m).getD all #[]).toList ↔
      (k, .recInfo rv) ∈ entries.toList ∧ rv.all = all := by
  rw [← Array.foldl_toList, recsByAll_fold_mem]
  simp

theorem quotEntries_fold_mem (xs : List (Name × ConstantInfo)) (init : Array (Name × Lean.QuotVal))
    (k : Name) (qv : Lean.QuotVal) :
    (k, qv) ∈ (xs.foldl (init := init) fun acc (k, ci) =>
      match ci with
      | .quotInfo qv => acc.push (k, qv)
      | _ => acc).toList ↔
      (k, .quotInfo qv) ∈ xs ∨ (k, qv) ∈ init.toList := by
  induction xs generalizing init with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨pk, pci⟩
    simp only [List.foldl_cons, List.mem_cons]
    cases pci with
    | quotInfo pqv =>
      rw [ih]
      simp only [Array.toList_push, List.mem_append, List.mem_singleton, Prod.mk.injEq,
        ConstantInfo.quotInfo.injEq]
      constructor
      · rintro (h | h | ⟨rfl, rfl⟩)
        · exact .inl (.inr h)
        · exact .inr h
        · exact .inl (.inl ⟨rfl, rfl⟩)
      · rintro ((⟨rfl, rfl⟩ | h) | h)
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inl h
        · exact .inr (.inl h)
    | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
      rw [ih]
      simp

theorem quotEntries_spec {entries : Array (Name × ConstantInfo)} (k : Name) (qv : Lean.QuotVal) :
    (k, qv) ∈ (entries.foldl (init := (#[] : Array (Name × Lean.QuotVal))) fun acc (k, ci) =>
      match ci with
      | .quotInfo qv => acc.push (k, qv)
      | _ => acc).toList ↔ (k, .quotInfo qv) ∈ entries.toList := by
  rw [← Array.foldl_toList, quotEntries_fold_mem]
  simp

theorem collectCtorTypes_foldlM {constants safeMap : Std.HashMap Name ConstantInfo}
    (hsafe : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true)
    (hnames : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci → ci.name = k)
    (tName : Name) (ctorNames : List Name)
    (cAcc : Array Lean.Constructor) (aAcc : Array (Name × Lean.ConstructorVal)) (dAcc : Array Name)
    (ctors : Array Lean.Constructor) (allCtors : Array (Name × Lean.ConstructorVal)) (deps : Array Name)
    (h : ctorNames.foldlM (m := Except String) (init := (cAcc, aAcc, dAcc)) (fun (ctors, allCtors, deps) cName =>
      match (safeMap[cName]? : Option ConstantInfo) with
      | some (.ctorInfo cv) =>
        if cv.induct != tName then
          Except.error s!"constructor {cName} does not belong to inductive {tName}"
        else
          let deps' := cv.type.getUsedConstants.foldl (init := deps) Array.push
          Except.ok (ctors.push { name := cv.name, type := cv.type }, allCtors.push (cName, cv), deps')
      | _ => Except.error s!"missing or invalid constructor {cName} for inductive {tName}") =
        Except.ok (ctors, allCtors, deps)) :
    (∃ newCtors, ctors.toList = cAcc.toList ++ newCtors ∧
      ListRel (CtorMatches constants tName) ctorNames newCtors) ∧
    (∀ p ∈ allCtors.toList, p ∈ aAcc.toList ∨
      (p.1 ∈ ctorNames ∧ constants[p.1]? = some (.ctorInfo p.2) ∧
        isSafeReplayable (.ctorInfo p.2) = true ∧ p.2.name = p.1 ∧ p.2.induct = tName)) ∧
    (∀ p ∈ aAcc.toList, p ∈ allCtors.toList) ∧
    (∀ cName ∈ ctorNames, ∃ cv, (cName, cv) ∈ allCtors.toList) ∧
    (∀ x ∈ dAcc.toList, x ∈ deps.toList) ∧
    (∀ cName ∈ ctorNames, ∀ cv, constants[cName]? = some (.ctorInfo cv) →
      ∀ x ∈ cv.type.getUsedConstants.toList, x ∈ deps.toList) := by
  induction ctorNames generalizing cAcc aAcc dAcc with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨⟨[], by simp, .nil⟩, fun p hp => .inl hp, fun _ hp => hp,
      (fun _ hc => by cases hc), fun _ hx => hx, (fun _ hc => by cases hc)⟩
  | cons cName rest ih =>
    simp only [List.foldlM_cons] at h
    cases hfind : (safeMap[cName]? : Option ConstantInfo) with
    | none => simp [hfind, bind, Except.bind] at h
    | some ci =>
      cases ci with
      | ctorInfo cv =>
        simp only [hfind] at h
        split at h
        · simp [bind, Except.bind] at h
        · rename_i hind
          have hindEq : cv.induct = tName := by simpa using hind
          have hkv := (hsafe cName (.ctorInfo cv)).mp hfind
          have hcvName : cv.name = cName := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hnames cName (.ctorInfo cv) hfind
          simp only [bind, Except.bind] at h
          obtain ⟨⟨newRest, hct, hf2⟩, hall, haSub, hcov, hdSub, hdUses⟩ :=
            ih (cAcc.push { name := cv.name, type := cv.type }) (aAcc.push (cName, cv))
              (cv.type.getUsedConstants.foldl (init := dAcc) Array.push) h
          refine ⟨⟨{ name := cv.name, type := cv.type } :: newRest, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [Array.toList_push, List.append_assoc] using hct
          · exact .cons ⟨cv, hkv.1, hkv.2, hcvName, hindEq, rfl⟩ hf2
          · intro p hp
            rcases hall p hp with hpA | hpR
            · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hpA
              rcases hpA with hpOld | rfl
              · exact .inl hpOld
              · exact .inr ⟨List.mem_cons_self .., hkv.1, hkv.2, hcvName, hindEq⟩
            · exact .inr ⟨List.mem_cons_of_mem _ hpR.1, hpR.2⟩
          · intro p hp
            exact haSub p (by simp [hp])
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨cv, haSub (c, cv) (by simp)⟩
            · exact hcov c hc'
          · intro x hx
            exact hdSub x (by rw [array_foldl_push_toList]; exact List.mem_append_left _ hx)
          · intro c hc cv' hcv' x hx
            rcases List.mem_cons.mp hc with rfl | hc'
            · have hEq : cv' = cv := ConstantInfo.ctorInfo.inj (Option.some.inj (hcv'.symm.trans hkv.1))
              subst hEq
              exact hdSub x (by rw [array_foldl_push_toList]; exact List.mem_append_right _ hx)
            · exact hdUses c hc' cv' hcv' x hx
      | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | recInfo _ | quotInfo _ =>
        simp [hfind, bind, Except.bind] at h

theorem collectCtorTypes_spec {constants safeMap : Std.HashMap Name ConstantInfo}
    (hsafe : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true)
    (hnames : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci → ci.name = k)
    {tName : Name} {ctorNames : List Name}
    {ctors : Array Lean.Constructor} {allCtors : Array (Name × Lean.ConstructorVal)} {deps : Array Name}
    (h : collectCtorTypes safeMap tName ctorNames = .ok (ctors, allCtors, deps)) :
    ListRel (CtorMatches constants tName) ctorNames ctors.toList ∧
    (∀ p ∈ allCtors.toList, constants[p.1]? = some (.ctorInfo p.2) ∧
      isSafeReplayable (.ctorInfo p.2) = true ∧ p.2.name = p.1 ∧ p.2.induct = tName) ∧
    (∀ cName ∈ ctorNames, ∃ cv, (cName, cv) ∈ allCtors.toList) ∧
    (∀ cName ∈ ctorNames, ∀ cv, constants[cName]? = some (.ctorInfo cv) →
      ∀ x ∈ cv.type.getUsedConstants.toList, x ∈ deps.toList) := by
  unfold collectCtorTypes at h
  obtain ⟨⟨newCtors, hct, hf2⟩, hall, _, hcov, _, hdUses⟩ :=
    collectCtorTypes_foldlM hsafe hnames tName ctorNames #[] #[] #[] ctors allCtors deps h
  simp only [List.nil_append] at hct
  rw [hct]
  refine ⟨hf2, fun p hp => ?_, hcov, hdUses⟩
  rcases hall p hp with hpEmpty | hpOk
  · simp at hpEmpty
  · exact hpOk.2

theorem buildInductUnit_foldlM {constants safeMap : Std.HashMap Name ConstantInfo}
    (hsafe : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true)
    (hnames : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci → ci.name = k)
    (iv : Lean.InductiveVal) (rep : Name) (xs : List Name) (hxs : ∀ t ∈ xs, t ∈ iv.all)
    (iAcc : Array Lean.InductiveType) (cAcc : Array (Name × Lean.ConstructorVal)) (dAcc : Array Name)
    (indTypes : Array Lean.InductiveType) (allCtors : Array (Name × Lean.ConstructorVal))
    (rawDeps : Array Name)
    (h : xs.foldlM (m := Except String) (init := (iAcc, cAcc, dAcc)) (fun (inds, ctorsAcc, depsAcc) tName =>
      match safeMap[tName]? with
      | some (.inductInfo ti) =>
        if ti.all != iv.all || ti.levelParams != iv.levelParams ||
            ti.numParams != iv.numParams then
          Except.error s!"inconsistent mutual inductive block at {tName}"
        else do
          let deps1 := ti.type.getUsedConstants.foldl (init := depsAcc) Array.push
          let (tCtors, tAllCtors, deps2) ← collectCtorTypes safeMap tName ti.ctors
          let ctorsAcc' := tAllCtors.foldl (init := ctorsAcc) Array.push
          let deps3 := deps2.foldl (init := deps1) Array.push
          Except.ok (inds.push { name := ti.name, type := ti.type, ctors := tCtors.toList },
            ctorsAcc', deps3)
      | _ => Except.error s!"missing or invalid inductive {tName} in mutual block {rep}") =
        Except.ok (indTypes, allCtors, rawDeps)) :
    (∃ newInds, indTypes.toList = iAcc.toList ++ newInds ∧
      ListRel (InductTypeMatches constants iv.levelParams iv.numParams iv.all) xs newInds) ∧
    (∀ p ∈ allCtors.toList, p ∈ cAcc.toList ∨
      (constants[p.1]? = some (.ctorInfo p.2) ∧ isSafeReplayable (.ctorInfo p.2) = true ∧
        p.2.name = p.1 ∧ p.2.induct ∈ iv.all)) ∧
    (∀ p ∈ cAcc.toList, p ∈ allCtors.toList) ∧
    (∀ tName ∈ xs, ∀ ti, constants[tName]? = some (.inductInfo ti) →
      ∀ cName ∈ ti.ctors, ∃ cv, (cName, cv) ∈ allCtors.toList) ∧
    (∀ x ∈ dAcc.toList, x ∈ rawDeps.toList) ∧
    (∀ tName ∈ xs, ∀ ti, constants[tName]? = some (.inductInfo ti) →
      (∀ x ∈ ti.type.getUsedConstants.toList, x ∈ rawDeps.toList) ∧
      (∀ cName ∈ ti.ctors, ∀ cv, constants[cName]? = some (.ctorInfo cv) →
        ∀ x ∈ cv.type.getUsedConstants.toList, x ∈ rawDeps.toList)) := by
  induction xs generalizing iAcc cAcc dAcc with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨⟨[], by simp, .nil⟩, fun p hp => .inl hp, fun _ hp => hp,
      (fun _ ht => by cases ht), fun _ hx => hx, (fun _ ht => by cases ht)⟩
  | cons tName rest ih =>
    simp only [List.foldlM_cons] at h
    have htInAll : tName ∈ iv.all := hxs tName (List.mem_cons_self ..)
    have hrestInAll : ∀ t ∈ rest, t ∈ iv.all := fun t ht => hxs t (List.mem_cons_of_mem _ ht)
    cases hfind : safeMap[tName]? with
    | none => simp [hfind, bind, Except.bind] at h
    | some ci =>
      cases ci with
      | inductInfo ti =>
        simp only [hfind] at h
        split at h
        · simp [bind, Except.bind] at h
        · rename_i hcons
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcons
          obtain ⟨⟨hallEq, hlpEq⟩, hnpEq⟩ := hcons
          have htiKv := (hsafe tName (.inductInfo ti)).mp hfind
          have htiName : ti.name = tName := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hnames tName (.inductInfo ti) hfind
          cases hctors : collectCtorTypes safeMap tName ti.ctors with
          | error e => simp [hctors, bind, Except.bind] at h
          | ok triple =>
            rcases triple with ⟨tCtors, tAllCtors, deps2⟩
            simp only [hctors, bind, Except.bind] at h
            obtain ⟨hf2c, hallc, hcovc, husesc⟩ := collectCtorTypes_spec hsafe hnames hctors
            let deps1 := ti.type.getUsedConstants.foldl (init := dAcc) Array.push
            let ctorsAcc' := tAllCtors.foldl (init := cAcc) Array.push
            let deps3 := deps2.foldl (init := deps1) Array.push
            obtain ⟨⟨newRest, hindEq, hf2Rest⟩, hallC, hcSub, hcovC, hdSub, hdUses⟩ :=
              ih hrestInAll
                (iAcc.push { name := ti.name, type := ti.type, ctors := tCtors.toList })
                ctorsAcc' deps3 h
            refine ⟨⟨{ name := ti.name, type := ti.type, ctors := tCtors.toList } :: newRest, ?_, ?_⟩,
              ?_, ?_, ?_, ?_, ?_⟩
            · simpa [Array.toList_push, List.append_assoc] using hindEq
            · exact .cons ⟨ti, htiKv.1, htiKv.2, htiName, hallEq, hlpEq, hnpEq, rfl, rfl, hf2c⟩ hf2Rest
            · intro p hp
              rcases hallC p hp with hpC | hpR
              · rw [show ctorsAcc'.toList = cAcc.toList ++ tAllCtors.toList from
                    array_foldl_push_toList tAllCtors cAcc, List.mem_append] at hpC
                rcases hpC with hpOld | hpNew
                · exact .inl hpOld
                · obtain ⟨hc1, hc2, hc3, hc4⟩ := hallc p hpNew
                  exact .inr ⟨hc1, hc2, hc3, hc4 ▸ htInAll⟩
              · exact .inr hpR
            · intro p hp
              exact hcSub p (by
                rw [show ctorsAcc'.toList = cAcc.toList ++ tAllCtors.toList from
                  array_foldl_push_toList tAllCtors cAcc]
                exact List.mem_append_left _ hp)
            · intro t ht ti' hti' cName hcName
              rcases List.mem_cons.mp ht with rfl | ht'
              · have hEq : ti' = ti :=
                  ConstantInfo.inductInfo.inj (Option.some.inj (hti'.symm.trans htiKv.1))
                subst hEq
                obtain ⟨cv, hcv⟩ := hcovc cName hcName
                exact ⟨cv, hcSub (cName, cv) (by
                  rw [show ctorsAcc'.toList = cAcc.toList ++ tAllCtors.toList from
                    array_foldl_push_toList tAllCtors cAcc]
                  exact List.mem_append_right _ hcv)⟩
              · exact hcovC t ht' ti' hti' cName hcName
            · intro x hx
              exact hdSub x (by
                rw [show deps3.toList = deps1.toList ++ deps2.toList from
                  array_foldl_push_toList deps2 deps1]
                apply List.mem_append_left
                rw [show deps1.toList = dAcc.toList ++ ti.type.getUsedConstants.toList from
                  array_foldl_push_toList ti.type.getUsedConstants dAcc]
                exact List.mem_append_left _ hx)
            · intro t ht ti' hti'
              rcases List.mem_cons.mp ht with rfl | ht'
              · have hEq : ti' = ti :=
                  ConstantInfo.inductInfo.inj (Option.some.inj (hti'.symm.trans htiKv.1))
                subst hEq
                refine ⟨fun x hx => hdSub x ?_, fun cName hcName cv hcv x hx => hdSub x ?_⟩
                · rw [show deps3.toList = deps1.toList ++ deps2.toList from
                    array_foldl_push_toList deps2 deps1]
                  apply List.mem_append_left
                  rw [show deps1.toList = dAcc.toList ++ ti'.type.getUsedConstants.toList from
                    array_foldl_push_toList ti'.type.getUsedConstants dAcc]
                  exact List.mem_append_right _ hx
                · rw [show deps3.toList = deps1.toList ++ deps2.toList from
                    array_foldl_push_toList deps2 deps1]
                  exact List.mem_append_right _ (husesc cName hcName cv hcv x hx)
              · exact hdUses t ht' ti' hti'
      | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | ctorInfo _ | recInfo _ | quotInfo _ =>
        simp [hfind, bind, Except.bind] at h

theorem buildInductUnit_spec {constants safeMap : Std.HashMap Name ConstantInfo}
    {recsByAll : Std.HashMap (List Name) (Array (Name × Lean.RecursorVal))}
    (hsafe : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true)
    (hnames : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci → ci.name = k)
    (hrecs : ∀ (all : List Name) (k : Name) (rv : Lean.RecursorVal),
      (k, rv) ∈ (recsByAll.getD all #[]).toList ↔
      constants[k]? = some (.recInfo rv) ∧ isSafeReplayable (.recInfo rv) = true ∧ rv.all = all)
    {iv : Lean.InductiveVal} {u : ReplayUnit}
    (h : buildInductUnit safeMap recsByAll iv = .ok u) :
    ∃ rep d ctors recs deps,
      u = .induct rep iv.all d ctors recs deps ∧
      iv.all.head? = some rep ∧
      iv.name ∈ iv.all ∧
      UnitFidelity constants u := by
  unfold buildInductUnit at h
  cases hall : iv.all with
  | nil => rw [hall] at h; cases h
  | cons rep rest =>
    simp only [hall] at h
    split at h
    · cases h
    · rename_i hmemIv
      have hivInAll : iv.name ∈ iv.all := by
        rw [hall]
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] at hmemIv
        exact hmemIv
      rw [← hall] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i triple hfold
        rcases triple with ⟨indTypes, allCtors, rawDeps⟩
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨⟨newInds, hindEq, hf2⟩, hallC, _, hcovC, _, hdUses⟩ :=
          buildInductUnit_foldlM hsafe hnames iv rep iv.all (fun _ ht => ht)
            #[] #[] #[] indTypes allCtors rawDeps hfold
        simp only [List.nil_append] at hindEq
        rw [← hall]
        refine ⟨rep, _, _, _, _, rfl, by simp [hall], hivInAll, ?_⟩
        refine ⟨by simp [hall], ⟨iv.levelParams, iv.numParams, indTypes.toList, rfl, hindEq ▸ hf2⟩,
          ?_, hcovC, ?_, ?_, ?_⟩
        · intro p hp
          rcases hallC p hp with hpEmpty | hpOk
          · simp at hpEmpty
          · exact hpOk
        · intro p hp
          rw [List.mem_mergeSort] at hp
          obtain ⟨h1, h2, h3⟩ := (hrecs iv.all p.1 p.2).mp hp
          have hpName : p.2.name = p.1 := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using
              hnames p.1 (.recInfo p.2) ((hsafe p.1 (.recInfo p.2)).mpr ⟨h1, h2⟩)
          exact ⟨h1, h2, hpName, h3⟩
        · intro rName rv hr1 hr2 hr3
          rw [List.mem_mergeSort]
          exact (hrecs iv.all rName rv).mpr ⟨hr1, hr2, hr3⟩
        · intro tName ht ti hti
          obtain ⟨htUse, hcUse⟩ := hdUses tName ht ti hti
          refine ⟨fun x hx hnot => ?_, fun cName hc cv hcv x hx hnot => ?_⟩
          · rw [List.mem_filter]
            refine ⟨htUse x hx, ?_⟩
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Regula.Closed.mem_setOf]
            exact hnot
          · rw [List.mem_filter]
            refine ⟨hcUse cName hc cv hcv x hx, ?_⟩
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Regula.Closed.mem_setOf]
            exact hnot

def SeenRepsInv (safeMap : Std.HashMap Name ConstantInfo) (acc : Array ReplayUnit)
    (seenReps : Std.HashSet Name) : Prop :=
  ∀ rep, seenReps.contains rep = true →
    ∃ repIv, safeMap[rep]? = some (.inductInfo repIv) ∧
      ∃ d ctors recs deps, ReplayUnit.induct rep repIv.all d ctors recs deps ∈ acc.toList

def EntryRecorded (safeMap : Std.HashMap Name ConstantInfo) (acc : Array ReplayUnit)
    (seenReps : Std.HashSet Name) (p : Name × ConstantInfo) : Prop :=
  match p.2 with
  | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
    ∃ u ∈ acc.toList, UnitCoversConstant p.1 p.2 u
  | .inductInfo iv =>
    ∃ rep repIv, iv.all.head? = some rep ∧ seenReps.contains rep = true ∧
      safeMap[rep]? = some (.inductInfo repIv) ∧ repIv.all = iv.all ∧ p.1 ∈ iv.all
  | .ctorInfo cv =>
    ∃ iv, safeMap[cv.induct]? = some (.inductInfo iv) ∧ p.1 ∈ iv.ctors
  | .recInfo rv =>
    ∃ rep iv, rv.all.head? = some rep ∧ safeMap[rep]? = some (.inductInfo iv) ∧ iv.all = rv.all
  | .quotInfo _ => True

theorem collectUnits_foldlM {constants safeMap : Std.HashMap Name ConstantInfo}
    {recsByAll : Std.HashMap (List Name) (Array (Name × Lean.RecursorVal))}
    (hsafe : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true)
    (hnames : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci → ci.name = k)
    (hrecs : ∀ (all : List Name) (k : Name) (rv : Lean.RecursorVal),
      (k, rv) ∈ (recsByAll.getD all #[]).toList ↔
      constants[k]? = some (.recInfo rv) ∧ isSafeReplayable (.recInfo rv) = true ∧ rv.all = all)
    (xs : List (Name × ConstantInfo))
    (hxs : ∀ p ∈ xs, constants[p.1]? = some p.2 ∧ isSafeReplayable p.2 = true ∧ p.2.name = p.1)
    (acc : Array ReplayUnit) (seenReps : Std.HashSet Name)
    (hfid0 : ∀ u ∈ acc.toList, UnitFidelity constants u)
    (hinv0 : SeenRepsInv safeMap acc seenReps)
    {units0 : Array ReplayUnit} {seenFin : Std.HashSet Name}
    (h : xs.foldlM (m := Except String) (init := (acc, seenReps)) (fun (acc, seenReps) (k, ci) =>
      match ci with
      | .axiomInfo v => Except.ok (acc.push (.decl k (.axiomDecl v) (infoDeps ci)), seenReps)
      | .defnInfo v => Except.ok (acc.push (.decl k (.defnDecl v) (infoDeps ci)), seenReps)
      | .thmInfo v => Except.ok (acc.push (.decl k (.thmDecl v) (infoDeps ci)), seenReps)
      | .opaqueInfo v => Except.ok (acc.push (.decl k (.opaqueDecl v) (infoDeps ci)), seenReps)
      | .inductInfo iv =>
        match iv.all with
        | [] => Except.error s!"inductive {k} has empty mutual block"
        | rep :: _ =>
          if seenReps.contains rep then
            match safeMap[rep]? with
            | some (.inductInfo repIv) =>
              if repIv.all == iv.all && repIv.all.contains k then
                Except.ok (acc, seenReps)
              else
                Except.error s!"inconsistent mutual inductive block at {k}"
            | _ => Except.error s!"missing or invalid inductive {rep} in mutual block"
          else do
            let u ← buildInductUnit safeMap recsByAll iv
            Except.ok (acc.push u, seenReps.insert rep)
      | .ctorInfo cv =>
        match safeMap[cv.induct]? with
        | some (.inductInfo iv) =>
          if iv.ctors.contains k then
            Except.ok (acc, seenReps)
          else
            Except.error s!"orphan constructor {k} not listed by inductive {cv.induct}"
        | _ => Except.error s!"no inductive {cv.induct} for constructor {k}"
      | .recInfo rv =>
        match rv.all with
        | rep :: _ =>
          match safeMap[rep]? with
          | some (.inductInfo iv) =>
            if iv.all == rv.all then
              Except.ok (acc, seenReps)
            else
              Except.error s!"recursor {k} mutual block disagrees with inductive {rep}"
          | _ => Except.error s!"no inductive block {rep} for recursor {k}"
        | [] => Except.error s!"recursor {k} has empty mutual block"
      | .quotInfo _ => Except.ok (acc, seenReps)) = Except.ok (units0, seenFin)) :
    (∀ u ∈ units0.toList, UnitFidelity constants u) ∧
    (∀ u ∈ acc.toList, u ∈ units0.toList) ∧
    (∀ r, seenReps.contains r = true → seenFin.contains r = true) ∧
    SeenRepsInv safeMap units0 seenFin ∧
    (∀ p ∈ xs, EntryRecorded safeMap units0 seenFin p) := by
  induction xs generalizing acc seenReps with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hfid0, fun _ hu => hu, fun _ hr => hr, hinv0, fun _ hp => by cases hp⟩
  | cons p rest ih =>
    rcases p with ⟨k, ci⟩
    have hp := hxs (k, ci) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, constants[q.1]? = some q.2 ∧ isSafeReplayable q.2 = true ∧ q.2.name = q.1 :=
      fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    simp only [List.foldlM_cons] at h
    cases ci with
    | axiomInfo v =>
      simp only [bind, Except.bind] at h
      have hfid1 : ∀ u ∈ (acc.push (.decl k (.axiomDecl v) (infoDeps (.axiomInfo v)))).toList,
          UnitFidelity constants u := by
        intro u hu
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hfid0 u hu
        · exact .inl ⟨v, hp.1, hp.2.1, hp.2.2, rfl, fun _ hx => hx⟩
      have hinv1 : SeenRepsInv safeMap (acc.push (.decl k (.axiomDecl v) (infoDeps (.axiomInfo v)))) seenReps := by
        intro rep hr
        obtain ⟨repIv, h1, d, ctors, recs, deps, hmem⟩ := hinv0 rep hr
        exact ⟨repIv, h1, d, ctors, recs, deps, by simp [hmem]⟩
      obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest _ seenReps hfid1 hinv1 h
      refine ⟨hfid, fun u hu => hsub u (by simp [hu]), hseen, hinv, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨.decl k (.axiomDecl v) (infoDeps (.axiomInfo v)), hsub _ (by simp), ⟨_, rfl⟩⟩
      · exact hrec q hq'
    | defnInfo v =>
      simp only [bind, Except.bind] at h
      have hfid1 : ∀ u ∈ (acc.push (.decl k (.defnDecl v) (infoDeps (.defnInfo v)))).toList,
          UnitFidelity constants u := by
        intro u hu
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hfid0 u hu
        · exact .inr (.inl ⟨v, hp.1, hp.2.1, hp.2.2, rfl, fun _ hx => hx⟩)
      have hinv1 : SeenRepsInv safeMap (acc.push (.decl k (.defnDecl v) (infoDeps (.defnInfo v)))) seenReps := by
        intro rep hr
        obtain ⟨repIv, h1, d, ctors, recs, deps, hmem⟩ := hinv0 rep hr
        exact ⟨repIv, h1, d, ctors, recs, deps, by simp [hmem]⟩
      obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest _ seenReps hfid1 hinv1 h
      refine ⟨hfid, fun u hu => hsub u (by simp [hu]), hseen, hinv, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨.decl k (.defnDecl v) (infoDeps (.defnInfo v)), hsub _ (by simp), ⟨_, rfl⟩⟩
      · exact hrec q hq'
    | thmInfo v =>
      simp only [bind, Except.bind] at h
      have hfid1 : ∀ u ∈ (acc.push (.decl k (.thmDecl v) (infoDeps (.thmInfo v)))).toList,
          UnitFidelity constants u := by
        intro u hu
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hfid0 u hu
        · exact .inr (.inr (.inl ⟨v, hp.1, hp.2.1, hp.2.2, rfl, fun _ hx => hx⟩))
      have hinv1 : SeenRepsInv safeMap (acc.push (.decl k (.thmDecl v) (infoDeps (.thmInfo v)))) seenReps := by
        intro rep hr
        obtain ⟨repIv, h1, d, ctors, recs, deps, hmem⟩ := hinv0 rep hr
        exact ⟨repIv, h1, d, ctors, recs, deps, by simp [hmem]⟩
      obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest _ seenReps hfid1 hinv1 h
      refine ⟨hfid, fun u hu => hsub u (by simp [hu]), hseen, hinv, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨.decl k (.thmDecl v) (infoDeps (.thmInfo v)), hsub _ (by simp), ⟨_, rfl⟩⟩
      · exact hrec q hq'
    | opaqueInfo v =>
      simp only [bind, Except.bind] at h
      have hfid1 : ∀ u ∈ (acc.push (.decl k (.opaqueDecl v) (infoDeps (.opaqueInfo v)))).toList,
          UnitFidelity constants u := by
        intro u hu
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hfid0 u hu
        · exact .inr (.inr (.inr ⟨v, hp.1, hp.2.1, hp.2.2, rfl, fun _ hx => hx⟩))
      have hinv1 : SeenRepsInv safeMap (acc.push (.decl k (.opaqueDecl v) (infoDeps (.opaqueInfo v)))) seenReps := by
        intro rep hr
        obtain ⟨repIv, h1, d, ctors, recs, deps, hmem⟩ := hinv0 rep hr
        exact ⟨repIv, h1, d, ctors, recs, deps, by simp [hmem]⟩
      obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest _ seenReps hfid1 hinv1 h
      refine ⟨hfid, fun u hu => hsub u (by simp [hu]), hseen, hinv, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨.decl k (.opaqueDecl v) (infoDeps (.opaqueInfo v)), hsub _ (by simp), ⟨_, rfl⟩⟩
      · exact hrec q hq'
    | inductInfo iv =>
      cases hall : iv.all with
      | nil => simp [hall, bind, Except.bind] at h
      | cons rep restAll =>
        simp only [hall] at h
        split at h
        · rename_i hseenRep
          cases hfind : safeMap[rep]? with
          | none => simp [hfind, bind, Except.bind] at h
          | some rci =>
            cases rci with
            | inductInfo repIv =>
              simp only [hfind] at h
              split at h
              · rename_i hmatch
                simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hmatch
                rw [← hall] at hmatch
                simp only [bind, Except.bind] at h
                obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest acc seenReps hfid0 hinv0 h
                refine ⟨hfid, hsub, hseen, hinv, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact ⟨rep, repIv, by simp [hall], hseen rep hseenRep, hfind, hmatch.1, hmatch.1 ▸ hmatch.2⟩
                · exact hrec q hq'
              · simp [bind, Except.bind] at h
            | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | ctorInfo _ | recInfo _ | quotInfo _ =>
              simp [hfind, bind, Except.bind] at h
        · rename_i hnotSeen
          cases hbu : buildInductUnit safeMap recsByAll iv with
          | error e => simp [hbu, bind, Except.bind] at h
          | ok u =>
            simp only [hbu, bind, Except.bind] at h
            obtain ⟨rep', d, ctors, recs, deps, rfl, hhead, hivIn, hufid⟩ :=
              buildInductUnit_spec hsafe hnames hrecs hbu
            have hrepEq : rep' = rep := by
              rw [hall] at hhead
              exact Option.some.inj hhead.symm
            subst hrepEq
            have hrepInAll : rep' ∈ iv.all := by simp [hall]
            have ⟨_, ⟨lparams, nparams, indTypes, _, hf2⟩, _⟩ := hufid
            obtain ⟨it, _, hmatch⟩ := listRel_forall_left hf2 hrepInAll
            obtain ⟨repIv, hrepConst, hrepSafe, _, hrepAll, _⟩ := hmatch
            have hrepFind : safeMap[rep']? = some (.inductInfo repIv) :=
              (hsafe rep' (.inductInfo repIv)).mpr ⟨hrepConst, hrepSafe⟩
            have hfid1 : ∀ u' ∈ (acc.push (.induct rep' iv.all d ctors recs deps)).toList,
                UnitFidelity constants u' := by
              intro u' hu'
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu'
              rcases hu' with hu' | rfl
              · exact hfid0 u' hu'
              · exact hufid
            have hinv1 : SeenRepsInv safeMap (acc.push (.induct rep' iv.all d ctors recs deps))
                (seenReps.insert rep') := by
              intro r hr
              rw [Std.HashSet.contains_insert] at hr
              rcases Bool.or_eq_true _ _ ▸ hr with heq | hrOld
              · have hrEq : rep' = r := beq_iff_eq.mp heq
                subst hrEq
                exact ⟨repIv, hrepFind, d, ctors, recs, deps, by rw [hrepAll]; simp⟩
              · obtain ⟨rIv, h1, d', c', rc', dp', hmem⟩ := hinv0 r hrOld
                exact ⟨rIv, h1, d', c', rc', dp', by simp [hmem]⟩
            obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest _ _ hfid1 hinv1 h
            refine ⟨hfid, fun u' hu' => hsub u' (by simp [hu']),
              fun r hr => hseen r (by simp [Std.HashSet.contains_insert, hr]), hinv, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · have hkIn : k ∈ iv.all := by
                have hkEq : iv.name = k := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hp.2.2
                exact hkEq ▸ hivIn
              exact ⟨rep', repIv, hhead, hseen rep' (by simp [Std.HashSet.contains_insert]),
                hrepFind, hrepAll, hkIn⟩
            · exact hrec q hq'
    | ctorInfo cv =>
      cases hfind : safeMap[cv.induct]? with
      | none => simp [hfind, bind, Except.bind] at h
      | some ici =>
        cases ici with
        | inductInfo iv =>
          simp only [hfind] at h
          split at h
          · rename_i hct
            simp only [bind, Except.bind] at h
            obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest acc seenReps hfid0 hinv0 h
            refine ⟨hfid, hsub, hseen, hinv, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨iv, hfind, List.contains_iff_mem.mp hct⟩
            · exact hrec q hq'
          · simp [bind, Except.bind] at h
        | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | ctorInfo _ | recInfo _ | quotInfo _ =>
          simp [hfind, bind, Except.bind] at h
    | recInfo rv =>
      cases hall : rv.all with
      | nil => simp [hall, bind, Except.bind] at h
      | cons rep restAll =>
        simp only [hall] at h
        cases hfind : safeMap[rep]? with
        | none => simp [hfind, bind, Except.bind] at h
        | some ici =>
          cases ici with
          | inductInfo iv =>
            simp only [hfind] at h
            split at h
            · rename_i heq
              have hallEq : iv.all = rv.all := by rw [hall]; exact beq_iff_eq.mp heq
              simp only [bind, Except.bind] at h
              obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest acc seenReps hfid0 hinv0 h
              refine ⟨hfid, hsub, hseen, hinv, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨rep, iv, by simp [hall], hfind, hallEq⟩
              · exact hrec q hq'
            · simp [bind, Except.bind] at h
          | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | ctorInfo _ | recInfo _ | quotInfo _ =>
            simp [hfind, bind, Except.bind] at h
    | quotInfo _ =>
      simp only [bind, Except.bind] at h
      obtain ⟨hfid, hsub, hseen, hinv, hrec⟩ := ih hrest acc seenReps hfid0 hinv0 h
      refine ⟨hfid, hsub, hseen, hinv, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · trivial
      · exact hrec q hq'

theorem collectUnits_spec {constants : Std.HashMap Name ConstantInfo}
    {units : Array ReplayUnit} {owner : Std.HashMap Name Nat}
    (h : collectUnits constants = .ok (units, owner)) :
    (∀ u ∈ units.toList, UnitFidelity constants u) ∧
    (∀ k ci, constants[k]? = some ci → isSafeReplayable ci = true →
      ci.name = k ∧ ∃ u ∈ units.toList, UnitCoversConstant k ci u) ∧
    ((∃ (qk : Name) (qv : Lean.QuotVal), constants[qk]? = some (.quotInfo qv)) →
      ∃ entries deps, ReplayUnit.quot entries deps ∈ units.toList) := by
  rw [collectUnits_eq_seq] at h
  unfold collectUnitsSeq at h
  cases hsafeE : safeEntries constants with
  | error e => simp [hsafeE, bind, Except.bind] at h
  | ok entries =>
    simp only [hsafeE, bind, Except.bind] at h
    obtain ⟨hent, henames⟩ := safeEntries_spec hsafeE
    let safeMap : Std.HashMap Name ConstantInfo :=
      entries.foldl (init := {}) fun m (k, ci) => m.insert k ci
    let recsByAll : Std.HashMap (List Name) (Array (Name × Lean.RecursorVal)) :=
      entries.foldl (init := {}) fun m (k, ci) =>
        match ci with
        | .recInfo rv => m.insert rv.all ((m.getD rv.all #[]).push (k, rv))
        | _ => m
    let quotEntries : Array (Name × Lean.QuotVal) :=
      entries.foldl (init := #[]) fun acc (k, ci) =>
        match ci with
        | .quotInfo qv => acc.push (k, qv)
        | _ => acc
    have hsafeMap : ∀ (k : Name) (ci : ConstantInfo),
        safeMap[k]? = some ci ↔ constants[k]? = some ci ∧ isSafeReplayable ci = true :=
      safeMap_spec hent
    have hsafeNames : ∀ (k : Name) (ci : ConstantInfo), safeMap[k]? = some ci → ci.name = k := fun k ci hm =>
      henames (k, ci) ((hent k ci).mpr ((hsafeMap k ci).mp hm))
    have hrecsMap : ∀ (all : List Name) (k : Name) (rv : Lean.RecursorVal),
        (k, rv) ∈ (recsByAll.getD all #[]).toList ↔
        constants[k]? = some (.recInfo rv) ∧ isSafeReplayable (.recInfo rv) = true ∧ rv.all = all := by
      intro all k rv
      exact (recsByAll_spec all k rv).trans (by rw [hent, and_assoc])
    have hquotMap : ∀ (k : Name) (qv : Lean.QuotVal),
        (k, qv) ∈ quotEntries.toList ↔ constants[k]? = some (.quotInfo qv) := by
      intro k qv
      exact (quotEntries_spec k qv).trans
        (by rw [hent]; simp [isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
    split at h
    · cases h
    · rename_i pair0 hloop
      rcases pair0 with ⟨units0, seenFin⟩
      let units1 := if quotEntries.isEmpty then units0 else units0.push (.quot quotEntries.toList [`Eq])
      let sortedUnits := (units1.toList.mergeSort fun a b => nameLe a.key b.key).toArray
      split at h
      · cases h
      · rename_i owner' hown
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hunitsEq, _⟩
        have hunitsDef : sortedUnits = units := hunitsEq
        subst hunitsDef
        rw [← Array.foldlM_toList] at hloop
        have hxs : ∀ p ∈ entries.toList,
            constants[p.1]? = some p.2 ∧ isSafeReplayable p.2 = true ∧ p.2.name = p.1 := by
          intro p hp
          have h1 := (hent p.1 p.2).mp hp
          exact ⟨h1.1, h1.2, henames p hp⟩
        obtain ⟨hfid0, _, _, hinvFin, hrecFin⟩ :=
          collectUnits_foldlM hsafeMap hsafeNames hrecsMap entries.toList hxs #[] {}
            (by simp) (fun r hr => by simp at hr) hloop
        have hfid1 : ∀ u ∈ units1.toList, UnitFidelity constants u := by
          intro u hu
          unfold units1 at hu
          split at hu
          · exact hfid0 u hu
          · rename_i hne
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu0 | rfl
            · exact hfid0 u hu0
            · refine ⟨?_, ?_, fun qName qv hqv => (hquotMap qName qv).mpr hqv, List.mem_singleton.mpr rfl⟩
              · intro hemp
                apply hne
                simpa [Array.isEmpty_iff] using hemp
              · intro p hp
                have hqv := (hquotMap p.1 p.2).mp hp
                have hpn : p.2.name = p.1 := by
                  simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using
                    hsafeNames p.1 (.quotInfo p.2) ((hsafeMap p.1 (.quotInfo p.2)).mpr ⟨hqv, by simp [isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial]⟩)
                exact ⟨hqv, hpn⟩
        have hmemSorted : ∀ u, u ∈ sortedUnits.toList ↔ u ∈ units1.toList := by
          intro u
          simp [sortedUnits]
        have hsub0 : ∀ u ∈ units0.toList, u ∈ units1.toList := by
          intro u hu
          unfold units1
          split
          · exact hu
          · simp [hu]
        have hquotIn : (∃ (qk : Name) (qv : Lean.QuotVal), constants[qk]? = some (.quotInfo qv)) →
            ReplayUnit.quot quotEntries.toList [`Eq] ∈ units1.toList := by
          rintro ⟨qk, qv, hqv⟩
          have hqMem : (qk, qv) ∈ quotEntries.toList := (hquotMap qk qv).mpr hqv
          have hne : quotEntries.isEmpty = false := by
            cases he : quotEntries.isEmpty with
            | false => rfl
            | true =>
              have hnil : quotEntries.toList = [] := by simpa [Array.isEmpty_iff] using he
              rw [hnil] at hqMem
              cases hqMem
          unfold units1
          simp [hne]
        have hindCov : ∀ k iv, (k, .inductInfo iv) ∈ entries.toList →
            ∃ rep d ctors recs deps,
              ReplayUnit.induct rep iv.all d ctors recs deps ∈ units0.toList ∧ k ∈ iv.all := by
          intro k iv hmem
          obtain ⟨rep, repIv, _, hseen, hrepFind, hrepAll, hkIn⟩ := hrecFin (k, .inductInfo iv) hmem
          obtain ⟨repIv', hrepFind', d, ctors, recs, deps, huMem⟩ := hinvFin rep hseen
          have hEq : repIv' = repIv :=
            ConstantInfo.inductInfo.inj (Option.some.inj (hrepFind'.symm.trans hrepFind))
          subst hEq
          rw [hrepAll] at huMem
          exact ⟨rep, d, ctors, recs, deps, huMem, hkIn⟩
        refine ⟨fun u hu => hfid1 u ((hmemSorted u).mp hu), ?_, ?_⟩
        · intro k ci hk hs
          have hmem : (k, ci) ∈ entries.toList := (hent k ci).mpr ⟨hk, hs⟩
          refine ⟨henames (k, ci) hmem, ?_⟩
          cases ci with
          | axiomInfo v | defnInfo v | thmInfo v | opaqueInfo v =>
            obtain ⟨u, hu, hc⟩ := hrecFin (k, _) hmem
            exact ⟨u, (hmemSorted u).mpr (hsub0 u hu), hc⟩
          | inductInfo iv =>
            obtain ⟨rep, d, ctors, recs, deps, hu, hkIn⟩ := hindCov k iv hmem
            exact ⟨_, (hmemSorted _).mpr (hsub0 _ hu), rep, iv.all, d, ctors, recs, deps, rfl, hkIn⟩
          | ctorInfo cv =>
            obtain ⟨iv, hivFind, hkCt⟩ := hrecFin (k, .ctorInfo cv) hmem
            have hivMem : (cv.induct, .inductInfo iv) ∈ entries.toList :=
              (hent cv.induct (.inductInfo iv)).mpr ((hsafeMap cv.induct (.inductInfo iv)).mp hivFind)
            obtain ⟨rep, d, ctors, recs, deps, hu, hindIn⟩ := hindCov cv.induct iv hivMem
            have hufid := hfid0 _ hu
            have hivConst := ((hsafeMap cv.induct (.inductInfo iv)).mp hivFind).1
            obtain ⟨cv', hcv'Mem⟩ := hufid.2.2.2.1 cv.induct hindIn iv hivConst k hkCt
            have hcv'Const := (hufid.2.2.1 (k, cv') hcv'Mem).1
            have hEq : cv' = cv := ConstantInfo.ctorInfo.inj (Option.some.inj (hcv'Const.symm.trans hk))
            subst hEq
            exact ⟨_, (hmemSorted _).mpr (hsub0 _ hu), rep, iv.all, d, ctors, recs, deps, rfl, hcv'Mem⟩
          | recInfo rv =>
            obtain ⟨rep, iv, _, hivFind, hallEq⟩ := hrecFin (k, .recInfo rv) hmem
            have hivMem : (rep, .inductInfo iv) ∈ entries.toList :=
              (hent rep (.inductInfo iv)).mpr ((hsafeMap rep (.inductInfo iv)).mp hivFind)
            obtain ⟨rep', d, ctors, recs, deps, hu, _⟩ := hindCov rep iv hivMem
            have hufid := hfid0 _ hu
            have hrvMem : (k, rv) ∈ recs := hufid.2.2.2.2.2.1 k rv hk hs hallEq.symm
            exact ⟨_, (hmemSorted _).mpr (hsub0 _ hu), rep', iv.all, d, ctors, recs, deps, rfl, hrvMem⟩
          | quotInfo qv =>
            have hu := hquotIn ⟨k, qv, hk⟩
            exact ⟨_, (hmemSorted _).mpr hu, quotEntries.toList, [`Eq], rfl, (hquotMap k qv).mpr hk⟩
        · intro hq
          exact ⟨quotEntries.toList, [`Eq], (hmemSorted _).mpr (hquotIn hq)⟩

theorem buildPlanWithBatchSize_valid {constants : Std.HashMap Name ConstantInfo} {bs : Nat}
    {plan : ReplayPlan} (h : buildPlanWithBatchSize constants bs = .ok plan) :
    PlanValid constants plan := by
  rw [buildPlanWithBatchSize_eq_seq] at h
  unfold buildPlanWithBatchSizeSeq at h
  rw [← collectUnits_eq_seq] at h
  cases hc : collectUnits constants with
  | error e => simp [hc, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨units, owner⟩ := pair
    simp only [hc, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hguard
      have hcov : safeCovered constants owner units = true := by
        cases h1 : safeCovered constants owner units with
        | true => rfl
        | false => simp [h1] at hguard
      have huniqOwn : ownersUnique owner units = true := by
        cases h2 : ownersUnique owner units with
        | true => rfl
        | false => simp [h2] at hguard
      obtain ⟨hcolFid, hcolCov, hcolQuot⟩ := collectUnits_spec hc
      cases hv : validateOrder units.size
          (fun u => ((Array.range units.size).map (unitDeps units owner)).getD u [])
          (kahnWaves units
            (fun u => ((Array.range units.size).map (unitDeps units owner)).getD u [])
            ((List.range units.size).foldl (init := Array.replicate units.size []) fun s u =>
              (((Array.range units.size).map (unitDeps units owner)).getD u []).foldl
                (init := s) fun s' d => s'.setIfInBounds d (u :: s'.getD d []))
            (backReach
              (fun u => ((Array.range units.size).map (unitDeps units owner)).getD u [])
              (((Regula.Closed.Input.kernelNames ++ [`Eq, `Quot]).filterMap (owner[·]?)).length +
                (((Array.range units.size).map (unitDeps units owner)).map (·.length)).toList.sum)
              {}
              ((Regula.Closed.Input.kernelNames ++ [`Eq, `Quot]).filterMap (owner[·]?)))) with
      | none => rw [hv] at h; cases h
      | some rank =>
        rw [hv] at h
        cases h
        have hparts := validateOrder_parts hv
        refine ⟨hparts.1, ?_, ?_, ?_, validateOrder_nodup hv, ?_, buildBatches_partition units _ bs⟩
        · intro u _ unit hun
          exact hcolFid unit (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hun))
        · intro k ci hk hs
          obtain ⟨hname, unit, hmem, hcovU⟩ := hcolCov k ci hk hs
          obtain ⟨u, huLt, huEq⟩ := List.getElem_of_mem hmem
          have hun : units[u]? = some unit := by
            rw [Array.getElem?_eq_getElem (by simpa using huLt)]
            exact congrArg some huEq
          obtain ⟨i, hi, hord⟩ := validateOrder_covers hv u (by simpa using huLt)
          exact ⟨hname, i, hi, u, unit, hord, hun, hcovU⟩
        · intro u₁ u₂ unit₁ unit₂ k hu₁ hu₂ hk₁ hk₂
          have ho₁ := ownersUnique_spec huniqOwn hu₁ hk₁
          have ho₂ := ownersUnique_spec huniqOwn hu₂ hk₂
          exact Option.some.inj (ho₁.symm.trans ho₂)
        · intro i hi u unit hord hun d hd hdepKind
          have huLt : u < units.size := (Array.getElem?_eq_some_iff.mp hun).1
          have hownDep : ∃ du dUnit, owner[d]? = some du ∧ units[du]? = some dUnit ∧
              d ∈ dUnit.ownedNames := by
            rcases hdepKind with ⟨ci, hci, hsafe⟩ | ⟨hcomp, hqEx⟩
            · obtain ⟨_, du, dUnit, ho, hdun, hdown⟩ := safeCovered_spec hcov hci hsafe
              exact ⟨du, dUnit, ho, hdun, hdown⟩
            · obtain ⟨qEntries, qDeps, hqMem⟩ := hcolQuot hqEx
              obtain ⟨qu, hquLt, hquEq⟩ := List.getElem_of_mem hqMem
              have hqun : units[qu]? = some (.quot qEntries qDeps) := by
                rw [Array.getElem?_eq_getElem (by simpa using hquLt)]
                exact congrArg some hquEq
              have hdown : d ∈ (ReplayUnit.quot qEntries qDeps).ownedNames := by
                rw [ReplayUnit.ownedNames, mem_quotOwnedNames]
                exact .inr hcomp
              exact ⟨qu, .quot qEntries qDeps, ownersUnique_spec huniqOwn hqun hdown, hqun, hdown⟩
          obtain ⟨du, dUnit, ho, hdun, hdown⟩ := hownDep
          have hdepIn : du ∈ ((Array.range units.size).map (unitDeps units owner)).getD u [] := by
            have hget : ((Array.range units.size).map (unitDeps units owner))[u]? =
                some (unitDeps units owner u) := by
              simp [huLt]
            rw [Array.getD_eq_getD_getElem?, hget]
            exact mem_unitDeps hun hd ho
          obtain ⟨j, hj, hordJ⟩ := validateOrder_acyclic_deps hv i hi u hord du hdepIn
          exact ⟨j, hj, du, dUnit, hordJ, hdun, hdown⟩

theorem planValid_unit_fidelity {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (hval : PlanValid constants plan) {u : Nat} (hu : u < plan.units.size) {unit : ReplayUnit}
    (hun : plan.units[u]? = some unit) :
    UnitFidelity constants unit :=
  hval.2.1 u hu unit hun

theorem planValid_covers_constant {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (hval : PlanValid constants plan) {k : Name} {ci : ConstantInfo}
    (hk : constants[k]? = some ci) (hs : isSafeReplayable ci = true) :
    ci.name = k ∧ ∃ i < plan.order.size, ∃ u unit,
      plan.order[i]? = some u ∧ plan.units[u]? = some unit ∧ UnitCoversConstant k ci unit :=
  hval.2.2.1 k ci hk hs

theorem partition_covers {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (h : buildPlan constants = .ok plan) {k : Name} {ci : ConstantInfo}
    (hk : constants[k]? = some ci) (hs : isSafeReplayable ci = true) :
    ci.name = k ∧ ∃ i < plan.order.size, ∃ u unit,
      plan.order[i]? = some u ∧ plan.units[u]? = some unit ∧ k ∈ unit.ownedNames := by
  obtain ⟨hname, i, hi, u, unit, hord, hun, hcov⟩ :=
    planValid_covers_constant (buildPlanWithBatchSize_valid h) hk hs
  exact ⟨hname, i, hi, u, unit, hord, hun, unitCoversConstant_owned hcov⟩

theorem partition_unique_pos {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (hval : PlanValid constants plan)
    {i₁ i₂ : Nat} (hi₁ : i₁ < plan.order.size) (hi₂ : i₂ < plan.order.size)
    {u₁ u₂ : Nat} {unit₁ unit₂ : ReplayUnit}
    (hord₁ : plan.order[i₁]? = some u₁) (hord₂ : plan.order[i₂]? = some u₂)
    (hun₁ : plan.units[u₁]? = some unit₁) (hun₂ : plan.units[u₂]? = some unit₂)
    {k : Name} (hk₁ : k ∈ unit₁.ownedNames) (hk₂ : k ∈ unit₂.ownedNames) :
    i₁ = i₂ := by
  have huEq : u₁ = u₂ := hval.2.2.2.1 u₁ u₂ unit₁ unit₂ k hun₁ hun₂ hk₁ hk₂
  subst huEq
  have hnd := hval.2.2.2.2.1
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hnd
  have hi₁' : i₁ < plan.order.toList.length := by simpa using hi₁
  have hi₂' : i₂ < plan.order.toList.length := by simpa using hi₂
  have h1 : plan.order[i₁]? = some plan.order[i₁] := Array.getElem?_eq_getElem hi₁
  have h2 : plan.order[i₂]? = some plan.order[i₂] := Array.getElem?_eq_getElem hi₂
  have hv₁ : plan.order.toList[i₁] = u₁ := by
    simpa using Option.some.inj (h1.symm.trans hord₁)
  have hv₂ : plan.order.toList[i₂] = u₁ := by
    simpa using Option.some.inj (h2.symm.trans hord₂)
  by_cases hlt : i₁ < i₂
  · exact False.elim (hnd i₁ i₂ hi₁' hi₂' hlt (hv₁.trans hv₂.symm))
  · by_cases hgt : i₂ < i₁
    · exact False.elim (hnd i₂ i₁ hi₂' hi₁' hgt (hv₂.trans hv₁.symm))
    · omega

theorem partition_acyclic_deps {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (h : buildPlan constants = .ok plan) {i : Nat} (hi : i < plan.order.size)
    {u : Nat} {unit : ReplayUnit} (hord : plan.order[i]? = some u) (hun : plan.units[u]? = some unit)
    {d : Name} (hd : d ∈ unit.deps) {ci : ConstantInfo} (hci : constants[d]? = some ci)
    (hsafe : isSafeReplayable ci = true) :
    ∃ j < i, ∃ du dUnit,
      plan.order[j]? = some du ∧ plan.units[du]? = some dUnit ∧ d ∈ dUnit.ownedNames :=
  (buildPlanWithBatchSize_valid h).2.2.2.2.2.1 i hi u unit hord hun d hd (.inl ⟨ci, hci, hsafe⟩)

theorem partition_acyclic_quot_companions {constants : Std.HashMap Name ConstantInfo}
    {plan : ReplayPlan} (h : buildPlan constants = .ok plan)
    {qv : Lean.QuotVal} (hquot : constants[`Quot]? = some (.quotInfo qv))
    {i : Nat} (hi : i < plan.order.size) {u : Nat} {unit : ReplayUnit}
    (hord : plan.order[i]? = some u) (hun : plan.units[u]? = some unit)
    {d : Name} (hd : d ∈ unit.deps) (hc : d ∈ quotCompanions) :
    ∃ j < i, ∃ du entries deps,
      plan.order[j]? = some du ∧ plan.units[du]? = some (.quot entries deps) ∧
      d ∈ (ReplayUnit.quot entries deps).ownedNames := by
  have hval := buildPlanWithBatchSize_valid h
  obtain ⟨j, hj, du, dUnit, hordJ, hunJ, hownJ⟩ :=
    hval.2.2.2.2.2.1 i hi u unit hord hun d hd (.inr ⟨hc, `Quot, qv, hquot⟩)
  obtain ⟨_, _, _, qu, qUnit, _, hqun, hqCov⟩ :=
    planValid_covers_constant hval hquot
      (by simp [isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
  obtain ⟨entries, deps, rfl, _⟩ := hqCov
  have hqOwn : d ∈ (ReplayUnit.quot entries deps).ownedNames := by
    rw [ReplayUnit.ownedNames, mem_quotOwnedNames]
    exact .inr hc
  have hduEq : du = qu := hval.2.2.2.1 du qu dUnit (.quot entries deps) d hunJ hqun hownJ hqOwn
  subst hduEq
  have hunitEq : dUnit = .quot entries deps := Option.some.inj (hunJ.symm.trans hqun)
  subst hunitEq
  exact ⟨j, hj, du, entries, deps, hordJ, hqun, hqOwn⟩

theorem planValid_no_two_cycle {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (hval : PlanValid constants plan)
    {i₁ i₂ : Nat} (hi₁ : i₁ < plan.order.size) (hi₂ : i₂ < plan.order.size)
    {u₁ u₂ : Nat} {unit₁ unit₂ : ReplayUnit}
    (hord₁ : plan.order[i₁]? = some u₁) (hord₂ : plan.order[i₂]? = some u₂)
    (hun₁ : plan.units[u₁]? = some unit₁) (hun₂ : plan.units[u₂]? = some unit₂)
    {k₁ k₂ : Name} {ci₁ ci₂ : ConstantInfo}
    (hk₁ : constants[k₁]? = some ci₁) (hs₁ : isSafeReplayable ci₁ = true)
    (hk₂ : constants[k₂]? = some ci₂) (hs₂ : isSafeReplayable ci₂ = true)
    (hown₁ : k₁ ∈ unit₁.ownedNames) (hown₂ : k₂ ∈ unit₂.ownedNames)
    (hdep₁₂ : k₂ ∈ unit₁.deps) (hdep₂₁ : k₁ ∈ unit₂.deps) :
    False := by
  obtain ⟨j₂, hj₂, du₂, dUnit₂, hordJ₂, hunJ₂, hownJ₂⟩ :=
    hval.2.2.2.2.2.1 i₁ hi₁ u₁ unit₁ hord₁ hun₁ k₂ hdep₁₂ (.inl ⟨ci₂, hk₂, hs₂⟩)
  have hj₂Lt : j₂ < plan.order.size := Nat.lt_trans hj₂ hi₁
  have hEq₂ : j₂ = i₂ :=
    partition_unique_pos hval hj₂Lt hi₂ hordJ₂ hord₂ hunJ₂ hun₂ hownJ₂ hown₂
  obtain ⟨j₁, hj₁, du₁, dUnit₁, hordJ₁, hunJ₁, hownJ₁⟩ :=
    hval.2.2.2.2.2.1 i₂ hi₂ u₂ unit₂ hord₂ hun₂ k₁ hdep₂₁ (.inl ⟨ci₁, hk₁, hs₁⟩)
  have hj₁Lt : j₁ < plan.order.size := Nat.lt_trans hj₁ hi₂
  have hEq₁ : j₁ = i₁ :=
    partition_unique_pos hval hj₁Lt hi₁ hordJ₁ hord₁ hunJ₁ hun₁ hownJ₁ hown₁
  omega

theorem decl_unit_infoDeps_subset {constants : Std.HashMap Name ConstantInfo}
    {k : Name} {ci : ConstantInfo} {d : Lean.Declaration} {deps : List Name}
    (hk : constants[k]? = some ci)
    (hfid : UnitFidelity constants (.decl k d deps)) :
    ∀ x ∈ infoDeps ci, x ∈ deps := by
  rcases hfid with ⟨v, h1, _, _, _, hsub⟩ | ⟨v, h1, _, _, _, hsub⟩ |
      ⟨v, h1, _, _, _, hsub⟩ | ⟨v, h1, _, _, _, hsub⟩ <;>
    (have hEq : ci = _ := Option.some.inj (hk.symm.trans h1); subst hEq; exact hsub)

theorem planValid_no_constant_two_cycle {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (hval : PlanValid constants plan)
    {k₁ k₂ : Name} {ci₁ ci₂ : ConstantInfo}
    (hk₁ : constants[k₁]? = some ci₁) (hs₁ : isSafeReplayable ci₁ = true)
    (hk₂ : constants[k₂]? = some ci₂) (hs₂ : isSafeReplayable ci₂ = true)
    (hdecl₁ : ∃ d₁ : Lean.Declaration, ∀ u, UnitCoversConstant k₁ ci₁ u → ∃ deps, u = .decl k₁ d₁ deps)
    (hdecl₂ : ∃ d₂ : Lean.Declaration, ∀ u, UnitCoversConstant k₂ ci₂ u → ∃ deps, u = .decl k₂ d₂ deps)
    (hdep₁₂ : k₂ ∈ infoDeps ci₁) (hdep₂₁ : k₁ ∈ infoDeps ci₂) :
    False := by
  obtain ⟨_, i₁, hi₁, u₁, unit₁, hord₁, hun₁, hcov₁⟩ := planValid_covers_constant hval hk₁ hs₁
  obtain ⟨_, i₂, hi₂, u₂, unit₂, hord₂, hun₂, hcov₂⟩ := planValid_covers_constant hval hk₂ hs₂
  obtain ⟨d₁, hd₁⟩ := hdecl₁
  obtain ⟨d₂, hd₂⟩ := hdecl₂
  obtain ⟨deps₁, rfl⟩ := hd₁ unit₁ hcov₁
  obtain ⟨deps₂, rfl⟩ := hd₂ unit₂ hcov₂
  have hfid₁ := planValid_unit_fidelity hval (Array.getElem?_eq_some_iff.mp hun₁).1 hun₁
  have hfid₂ := planValid_unit_fidelity hval (Array.getElem?_eq_some_iff.mp hun₂).1 hun₂
  exact planValid_no_two_cycle hval hi₁ hi₂ hord₁ hord₂ hun₁ hun₂ hk₁ hs₁ hk₂ hs₂
    (by simp [ReplayUnit.ownedNames]) (by simp [ReplayUnit.ownedNames])
    (decl_unit_infoDeps_subset hk₁ hfid₁ k₂ hdep₁₂)
    (decl_unit_infoDeps_subset hk₂ hfid₂ k₁ hdep₂₁)

theorem replayPlan_quot_companion_ordered {constants : Std.HashMap Name ConstantInfo}
    {plan : ReplayPlan} (h : buildPlan constants = .ok plan)
    {qv : Lean.QuotVal} (hquot : constants[`Quot]? = some (.quotInfo qv))
    {k : Name} {tv : Lean.TheoremVal} (hthm : constants[k]? = some (.thmInfo tv))
    {d : Name} (hc : d ∈ quotCompanions) (hd : d ∈ infoDeps (.thmInfo tv)) :
    ∃ i < plan.order.size, ∃ j < i, ∃ u qu entries qDeps deps,
      plan.order[i]? = some u ∧ plan.units[u]? = some (.decl k (.thmDecl tv) deps) ∧
      plan.order[j]? = some qu ∧ plan.units[qu]? = some (.quot entries qDeps) ∧
      d ∈ (ReplayUnit.quot entries qDeps).ownedNames := by
  have hval := buildPlanWithBatchSize_valid h
  obtain ⟨_, i, hi, u, unit, hord, hun, hcov⟩ :=
    planValid_covers_constant hval hthm
      (by simp [isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
  obtain ⟨deps, rfl⟩ := hcov
  have hfid := planValid_unit_fidelity hval (Array.getElem?_eq_some_iff.mp hun).1 hun
  have hdIn : d ∈ deps := decl_unit_infoDeps_subset hthm hfid d hd
  obtain ⟨j, hj, qu, entries, qDeps, hordJ, hqun, hqOwn⟩ :=
    partition_acyclic_quot_companions h hquot hi hord hun hdIn hc
  exact ⟨i, hi, j, hj, u, qu, entries, qDeps, deps, hord, hun, hordJ, hqun, hqOwn⟩

theorem buildPlan_refuses_name_mismatch {constants : Std.HashMap Name ConstantInfo}
    {k : Name} {ci : ConstantInfo}
    (hk : constants[k]? = some ci) (hs : isSafeReplayable ci = true) (hne : ci.name ≠ k) :
    (buildPlan constants).isOk = false := by
  cases h : buildPlan constants with
  | error _ => rfl
  | ok plan => exact False.elim (hne (partition_covers h hk hs).1)

theorem shard_union_unique {K b : Nat} (hK : 0 < K) :
    (∃ s < K, shardSelects s K b = true) ∧
    (∀ s₁ s₂, s₁ < K → s₂ < K →
      shardSelects s₁ K b = true → shardSelects s₂ K b = true → s₁ = s₂) := by
  refine ⟨⟨b % K, Nat.mod_lt b hK, by simp [shardSelects, hK]⟩, ?_⟩
  intro s₁ s₂ _ _ hs₁ hs₂
  simp only [shardSelects, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs₁ hs₂
  exact hs₁.2.symm.trans hs₂.2

theorem nodup_flatMap_of_disjoint {α β : Type} {f : α → List β} {xs : List α}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hsub a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem a hx))
        (fun x₁ hx₁ x₂ hx₂ =>
          hdisj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂))
    · intro b₁ hb₁ b₂ hb₂ heq
      subst heq
      obtain ⟨a₂, ha₂, hba₂⟩ := List.mem_flatMap.mp hb₂
      have hne : a ≠ a₂ := fun h => hnd.1 (h ▸ ha₂)
      exact hdisj a (List.mem_cons_self ..) a₂ (List.mem_cons_of_mem a ha₂) hne b₁ hb₁ hba₂

theorem shard_union_complete {K totalBatches : Nat} (hK : 0 < K) :
    (∀ b, b ∈ (List.range K).flatMap (fun s => (List.range totalBatches).filter (shardSelects s K)) ↔
      b < totalBatches) ∧
    ((List.range K).flatMap (fun s => (List.range totalBatches).filter (shardSelects s K))).Nodup := by
  constructor
  · intro b
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, _, hb, _⟩
      exact hb
    · intro hb
      exact ⟨b % K, Nat.mod_lt b hK, hb, by simp [shardSelects, hK]⟩
  · apply nodup_flatMap_of_disjoint List.nodup_range
    · intro s _
      exact List.Nodup.sublist List.filter_sublist List.nodup_range
    · intro s₁ _ s₂ _ hne b hb₁ hb₂
      simp only [List.mem_filter, List.mem_range, shardSelects, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hb₁ hb₂
      exact hne (hb₁.2.2.symm.trans hb₂.2.2)

theorem firstBatchError_eq_seq {α : Type} (xs : List α)
    (f : α → Except ReplayFailure Unit) :
    firstBatchError (xs.map fun x => Task.spawn (prio := .default) fun _ => f x) = .ok () ↔
      ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [firstBatchError]
  | cons x rest ih =>
    simp only [List.map_cons, firstBatchError, List.mem_cons, forall_eq_or_imp]
    have hget : (Task.spawn (prio := .default) fun _ => f x).get = f x := rfl
    rw [hget]
    cases hf : f x with
    | error e => simp
    | ok u =>
      cases u
      simpa using ih

theorem firstBatchError_reverse_spawn {α : Type} (xs : List α)
    (f : α → Except ReplayFailure Unit) :
    firstBatchError (xs.reverse.map (fun x => Task.spawn (prio := .default) fun _ => f x)).reverse =
      firstBatchError (xs.map fun x => Task.spawn (prio := .default) fun _ => f x) := by
  rw [List.map_reverse, List.reverse_reverse]

theorem firstBatchError_reverse_ok_iff {α : Type} (xs : List α)
    (f : α → Except ReplayFailure Unit) :
    firstBatchError (xs.reverse.map fun x => Task.spawn (prio := .default) fun _ => f x) = .ok () ↔
      ∀ x ∈ xs, f x = .ok () := by
  rw [firstBatchError_eq_seq]
  simp

theorem replayMaxHeartbeats_eq : replayMaxHeartbeats = 50000000 := by rfl

theorem replayMaxHeartbeats_toNat : replayMaxHeartbeats.toNat = 50000000 := by
  rw [replayMaxHeartbeats_eq]
  exact USize.toNat_ofNat_of_lt_32 (by decide)

theorem replayMaxHeartbeats_ne_zero : replayMaxHeartbeats ≠ 0 := by
  intro h
  have hn := congrArg USize.toNat h
  rw [replayMaxHeartbeats_toNat] at hn
  simp at hn

theorem replayMaxRecDepth_eq : replayMaxRecDepth = 65536 := by rfl

theorem replayMaxRecDepth_toNat : replayMaxRecDepth.toNat = 65536 := by
  rw [replayMaxRecDepth_eq]
  exact USize.toNat_ofNat_of_lt_32 (by decide)

theorem replayMaxRecDepth_ne_zero : replayMaxRecDepth ≠ 0 := by
  intro h
  have hn := congrArg USize.toNat h
  rw [replayMaxRecDepth_toNat] at hn
  simp at hn

theorem foldlM_unit_ok_iff {α ε : Type} (xs : List α) (f : α → Except ε Unit) :
    xs.foldlM (init := ()) (fun () x => f x) = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x rest ih =>
    simp only [List.foldlM_cons, List.mem_cons, forall_eq_or_imp]
    cases hx : f x with
    | error e => simp [bind, Except.bind]
    | ok u =>
      cases u
      simp only [bind, Except.bind, true_and]
      exact ih

theorem checkExpectedCtor_ok_iff (env : Lean.Kernel.Environment) (p : Name × Lean.ConstructorVal) :
    checkExpectedCtor env p = .ok () ↔
      ∃ actual, env.find? p.1 = some (.ctorInfo actual) ∧ (actual == p.2) = true := by
  unfold checkExpectedCtor
  cases hf : env.find? p.1 with
  | none => simp
  | some ci =>
    cases ci with
    | ctorInfo actual =>
      by_cases heq : (actual == p.2) = true
      · simp [heq]
      · have hf' : (actual == p.2) = false := by simpa using heq
        simp [hf']
    | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | recInfo _ | quotInfo _ =>
      simp

theorem checkExpectedRec_ok_iff (env : Lean.Kernel.Environment) (p : Name × Lean.RecursorVal) :
    checkExpectedRec env p = .ok () ↔
      ∃ actual, env.find? p.1 = some (.recInfo actual) ∧ (actual == p.2) = true := by
  unfold checkExpectedRec
  cases hf : env.find? p.1 with
  | none => simp
  | some ci =>
    cases ci with
    | recInfo actual =>
      by_cases heq : (actual == p.2) = true
      · simp [heq]
      · have hf' : (actual == p.2) = false := by simpa using heq
        simp [hf']
    | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | ctorInfo _ | quotInfo _ =>
      simp

theorem checkExpectedQuot_ok_iff (env : Lean.Kernel.Environment) (p : Name × Lean.QuotVal) :
    checkExpectedQuot env p = .ok () ↔
      ∃ actual, env.find? p.1 = some (.quotInfo actual) ∧ (actual == p.2) = true := by
  unfold checkExpectedQuot
  cases hf : env.find? p.1 with
  | none => simp
  | some ci =>
    cases ci with
    | quotInfo actual =>
      by_cases heq : (actual == p.2) = true
      · simp [heq]
      · have hf' : (actual == p.2) = false := by simpa using heq
        simp [hf']
    | axiomInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
      simp

inductive BatchChecked (units : Array ReplayUnit) (cancelTk? : Option IO.CancelToken) :
    Lean.Kernel.Environment → List Nat → Lean.Kernel.Environment → Prop where
  | nil (env : Lean.Kernel.Environment) : BatchChecked units cancelTk? env [] env
  | cons {env env' env'' : Lean.Kernel.Environment} {u : Nat} {rest : List Nat}
      {name : Name} {d : Lean.Declaration} {deps : List Name} :
      units[u]? = some (.decl name d deps) →
      env.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok env' →
      BatchChecked units cancelTk? env' rest env'' →
      BatchChecked units cancelTk? env (u :: rest) env''

theorem verifyBatch_foldlM_ok_iff (units : Array ReplayUnit) (cancelTk? : Option IO.CancelToken)
    (us : List Nat) (env0 envFin : Lean.Kernel.Environment) :
    us.foldlM (m := Except ReplayFailure) (init := env0) (fun env u =>
      match (units[u]? : Option ReplayUnit) with
      | some (.decl name d _) =>
        match env.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? with
        | .ok env' => Except.ok env'
        | .error ex => Except.error (.kernel name ex)
      | _ => Except.error (.message s!"non-decl unit index {u} in replay batch")) = Except.ok envFin ↔
      BatchChecked units cancelTk? env0 us envFin := by
  induction us generalizing env0 with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl; exact .nil env0
    · intro h; cases h; rfl
  | cons u rest ih =>
    simp only [List.foldlM_cons]
    constructor
    · intro h
      cases hun : (units[u]? : Option ReplayUnit) with
      | none => simp [hun, bind, Except.bind] at h
      | some unit =>
        cases unit with
        | decl name d deps =>
          simp only [hun] at h
          cases hadd : env0.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? with
          | error ex => simp [hadd, bind, Except.bind] at h
          | ok env' =>
            simp only [hadd, bind, Except.bind] at h
            exact .cons hun hadd ((ih env').mp h)
        | induct _ _ _ _ _ _ | quot _ _ => simp [hun, bind, Except.bind] at h
    · intro h
      cases h with
      | cons hun hadd hrest =>
        simp only [hun, hadd, bind, Except.bind]
        exact (ih _).mpr hrest

theorem verifyBatch_ok_iff (env0 : Lean.Kernel.Environment) (units : Array ReplayUnit) (batch : Batch)
    (cancelTk? : Option IO.CancelToken) :
    verifyBatch env0 units batch cancelTk? = .ok () ↔
      ∃ envFin, BatchChecked units cancelTk? env0 batch.unitIndices.toList envFin := by
  unfold verifyBatch
  rw [← Array.foldlM_toList]
  simp only [bind, Except.bind]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i envFin hf
      exact ⟨envFin, (verifyBatch_foldlM_ok_iff units cancelTk? _ env0 envFin).mp hf⟩
  · rintro ⟨envFin, hbc⟩
    have hf := (verifyBatch_foldlM_ok_iff units cancelTk? _ env0 envFin).mpr hbc
    split
    · rename_i e hf'
      exact absurd (hf'.symm.trans hf) (by simp)
    · rfl

theorem batchChecked_mem_addDeclCore {units : Array ReplayUnit} {cancelTk? : Option IO.CancelToken}
    {env0 envFin : Lean.Kernel.Environment} {us : List Nat}
    (h : BatchChecked units cancelTk? env0 us envFin) {u : Nat} (hu : u ∈ us) :
    ∃ (name : Name) (d : Lean.Declaration) (deps : List Name)
      (envBefore envAfter : Lean.Kernel.Environment),
      units[u]? = some (.decl name d deps) ∧
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok envAfter := by
  induction h with
  | nil => cases hu
  | cons hun hadd _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, _, _, _, _, hun, hadd⟩
    · exact ih hu'

def UnitSpineAction (units : Array ReplayUnit) (cancelTk? : Option IO.CancelToken) (u : Nat)
    (envBefore envAfter : Lean.Kernel.Environment) : Prop :=
  (∃ name d deps, units[u]? = some (.decl name d deps) ∧
    envBefore.addDeclWithoutChecking d = .ok envAfter) ∨
  (∃ rep all d ctors recs deps, units[u]? = some (.induct rep all d ctors recs deps) ∧
    envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok envAfter ∧
    (∀ p ∈ ctors, ∃ actual, envAfter.find? p.1 = some (.ctorInfo actual) ∧ (actual == p.2) = true) ∧
    (∀ p ∈ recs, ∃ actual, envAfter.find? p.1 = some (.recInfo actual) ∧ (actual == p.2) = true)) ∨
  (∃ entries deps, units[u]? = some (.quot entries deps) ∧
    envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth .quotDecl cancelTk? = .ok envAfter ∧
    (∀ p ∈ entries, ∃ actual, envAfter.find? p.1 = some (.quotInfo actual) ∧ (actual == p.2) = true))

inductive SpineEnvChain (units : Array ReplayUnit) (cancelTk? : Option IO.CancelToken) :
    Lean.Kernel.Environment → List Nat → Lean.Kernel.Environment → Prop where
  | nil (env : Lean.Kernel.Environment) : SpineEnvChain units cancelTk? env [] env
  | cons {env env' env'' : Lean.Kernel.Environment} {u : Nat} {rest : List Nat} :
      UnitSpineAction units cancelTk? u env env' →
      SpineEnvChain units cancelTk? env' rest env'' →
      SpineEnvChain units cancelTk? env (u :: rest) env''

theorem spineEnvChain_snoc {units : Array ReplayUnit} {cancelTk? : Option IO.CancelToken}
    {env0 env1 env2 : Lean.Kernel.Environment} {us : List Nat} {u : Nat}
    (hc : SpineEnvChain units cancelTk? env0 us env1) (ha : UnitSpineAction units cancelTk? u env1 env2) :
    SpineEnvChain units cancelTk? env0 (us ++ [u]) env2 := by
  induction hc with
  | nil => exact .cons ha (.nil _)
  | cons h1 _ ih => exact .cons h1 (ih ha)

theorem spineEnvChain_mem {units : Array ReplayUnit} {cancelTk? : Option IO.CancelToken}
    {env0 envFin : Lean.Kernel.Environment} {us : List Nat}
    (hc : SpineEnvChain units cancelTk? env0 us envFin) {u : Nat} (hu : u ∈ us) :
    ∃ envBefore envAfter, UnitSpineAction units cancelTk? u envBefore envAfter := by
  induction hc with
  | nil => cases hu
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, _, h1⟩
    · exact ih hu'

def SpineStepSpec (plan : ReplayPlan) (cancelTk? : Option IO.CancelToken) (st : SpineState)
    (u : Nat) (st' : SpineState) : Prop :=
  (∃ name d deps b env',
    let st0 := if st.inBatch then st else { st with inBatch := true, batchStartEnv := st.env, curCount := 0 }
    plan.units[u]? = some (.decl name d deps) ∧
    plan.batches[st0.batchCursor]? = some b ∧
    b.unitIndices[st0.curCount]? = some u ∧
    st0.env.addDeclWithoutChecking d = .ok env' ∧
    st' = if st0.curCount + 1 == b.unitIndices.size then
      { env := env'
        selected := st0.selected.push (st0.batchStartEnv, b)
        batchCursor := st0.batchCursor + 1
        inBatch := false
        batchStartEnv := st0.batchStartEnv
        curCount := 0 }
    else
      { st0 with env := env', curCount := st0.curCount + 1 }) ∨
  (∃ rep all d ctors recs deps env',
    plan.units[u]? = some (.induct rep all d ctors recs deps) ∧
    st.inBatch = false ∧
    st.env.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok env' ∧
    (∀ p ∈ ctors, ∃ actual, env'.find? p.1 = some (.ctorInfo actual) ∧ (actual == p.2) = true) ∧
    (∀ p ∈ recs, ∃ actual, env'.find? p.1 = some (.recInfo actual) ∧ (actual == p.2) = true) ∧
    st' = { st with env := env' }) ∨
  (∃ entries deps env',
    plan.units[u]? = some (.quot entries deps) ∧
    st.inBatch = false ∧
    st.env.addDeclCore replayMaxHeartbeats replayMaxRecDepth .quotDecl cancelTk? = .ok env' ∧
    (∀ p ∈ entries, ∃ actual, env'.find? p.1 = some (.quotInfo actual) ∧ (actual == p.2) = true) ∧
    st' = { st with env := env' })

theorem stepSpine_ok_iff (plan : ReplayPlan) (cancelTk? : Option IO.CancelToken)
    (st : SpineState) (u : Nat) (st' : SpineState) :
    stepSpine plan cancelTk? st u = .ok st' ↔ SpineStepSpec plan cancelTk? st u st' := by
  unfold stepSpine SpineStepSpec
  cases hun : plan.units[u]? with
  | none =>
    simp
  | some unit =>
    cases unit with
    | decl name d deps =>
      simp only [Option.some.injEq, reduceCtorEq, false_and, exists_false, or_false]
      generalize hst0 :
        (if st.inBatch = true then st else { st with inBatch := true, batchStartEnv := st.env, curCount := 0 }) = st0
      cases hb : plan.batches[st0.batchCursor]? with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, b, _, _, hb', _⟩
          cases hb'
      | some b =>
        by_cases hidx : b.unitIndices[st0.curCount]? = some u
        · have hne : (b.unitIndices[st0.curCount]? != some u) = false := by simp [hidx]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hadd : st0.env.addDeclWithoutChecking d with
          | error ex =>
            constructor
            · intro h; cases h
            · rintro ⟨_, d', _, b', env', heq, hb', _, hadd', _⟩
              cases heq
              have hbEq : b' = b := (Option.some.inj hb').symm
              subst hbEq
              rw [hadd] at hadd'; cases hadd'
          | ok env' =>
            dsimp only
            constructor
            · intro h
              refine ⟨name, d, deps, b, env', rfl, rfl, hidx, hadd, ?_⟩
              split at h <;> cases h <;> simp_all
            · rintro ⟨_, d', _, b', env'', heq, hb', _, hadd', hst'⟩
              cases heq
              have hbEq : b' = b := (Option.some.inj hb').symm
              subst hbEq
              rcases Except.ok.inj (hadd.symm.trans hadd') with rfl
              subst hst'
              split <;> rfl
        · have hne : (b.unitIndices[st0.curCount]? != some u) = true := by simpa [bne_iff_ne] using hidx
          simp only [hne, ↓reduceIte]
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, b', _, _, hb', hidx', _⟩
            have hbEq : b' = b := (Option.some.inj hb').symm
            subst hbEq
            exact absurd hidx' hidx
    | induct rep all d ctors recs deps =>
      simp only [Option.some.injEq, reduceCtorEq, false_and, exists_false, false_or, or_false]
      cases hin : st.inBatch with
      | true =>
        simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hadd : st.env.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? with
        | error ex =>
          constructor
          · intro h; cases h
          · rintro ⟨_, _, d', _, _, _, _, heq, _, hadd', _⟩
            cases heq
            rw [hadd] at hadd'; cases hadd'
        | ok env' =>
          constructor
          · intro h
            cases hc : ctors.foldlM (init := ()) (fun () p => checkExpectedCtor env' p) with
            | error e => simp [hc, bind, Except.bind] at h
            | ok u1 =>
              cases u1
              cases hr : recs.foldlM (init := ()) (fun () p => checkExpectedRec env' p) with
              | error e => simp [hc, hr, bind, Except.bind] at h
              | ok u2 =>
                cases u2
                simp only [hc, hr, bind, Except.bind, Except.ok.injEq] at h
                subst h
                refine ⟨rep, all, d, ctors, recs, deps, env', rfl, trivial, hadd, ?_, ?_, rfl⟩
                · intro p hp
                  exact (checkExpectedCtor_ok_iff env' p).mp ((foldlM_unit_ok_iff ctors _).mp hc p hp)
                · intro p hp
                  exact (checkExpectedRec_ok_iff env' p).mp ((foldlM_unit_ok_iff recs _).mp hr p hp)
          · rintro ⟨_, _, d', ctors', recs', _, env'', heq, _, hadd', hct, hrc, hst'⟩
            cases heq
            rcases Except.ok.inj (hadd.symm.trans hadd') with rfl
            subst hst'
            have hc : ctors.foldlM (init := ()) (fun () p => checkExpectedCtor env' p) = .ok () :=
              (foldlM_unit_ok_iff ctors _).mpr fun p hp => (checkExpectedCtor_ok_iff env' p).mpr (hct p hp)
            have hr : recs.foldlM (init := ()) (fun () p => checkExpectedRec env' p) = .ok () :=
              (foldlM_unit_ok_iff recs _).mpr fun p hp => (checkExpectedRec_ok_iff env' p).mpr (hrc p hp)
            simp [hc, hr, bind, Except.bind]
    | quot entries deps =>
      simp only [Option.some.injEq, reduceCtorEq, false_and, exists_false, false_or]
      cases hin : st.inBatch with
      | true =>
        simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hadd : st.env.addDeclCore replayMaxHeartbeats replayMaxRecDepth .quotDecl cancelTk? with
        | error ex =>
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, _, _, hadd', _⟩
            cases hadd'
        | ok env' =>
          constructor
          · intro h
            cases hq : entries.foldlM (init := ()) (fun () p => checkExpectedQuot env' p) with
            | error e => simp [hq, bind, Except.bind] at h
            | ok u1 =>
              cases u1
              simp only [hq, bind, Except.bind, Except.ok.injEq] at h
              subst h
              refine ⟨entries, deps, env', rfl, trivial, rfl, ?_, rfl⟩
              intro p hp
              exact (checkExpectedQuot_ok_iff env' p).mp ((foldlM_unit_ok_iff entries _).mp hq p hp)
          · rintro ⟨entries', _, env'', heq, _, hadd', hqt, hst'⟩
            cases heq
            rcases Except.ok.inj hadd' with rfl
            subst hst'
            have hq : entries.foldlM (init := ()) (fun () p => checkExpectedQuot env' p) = .ok () :=
              (foldlM_unit_ok_iff entries _).mpr fun p hp => (checkExpectedQuot_ok_iff env' p).mpr (hqt p hp)
            simp [hq, bind, Except.bind]

def SpineInv (plan : ReplayPlan) (cancelTk? : Option IO.CancelToken)
    (emptyEnv : Lean.Kernel.Environment) (done : List Nat) (st : SpineState) : Prop :=
  SpineEnvChain plan.units cancelTk? emptyEnv done st.env ∧
  st.selected.size = st.batchCursor ∧
  st.batchCursor ≤ plan.batches.size ∧
  (∀ k < st.batchCursor, ∃ env b,
    st.selected[k]? = some (env, b) ∧
    plan.batches[k]? = some b ∧
    ∃ pref suf, done = pref ++ b.unitIndices.toList ++ suf ∧
      SpineEnvChain plan.units cancelTk? emptyEnv pref env) ∧
  (st.inBatch = true → ∃ b pref,
    plan.batches[st.batchCursor]? = some b ∧
    st.curCount < b.unitIndices.size ∧
    done = pref ++ b.unitIndices.toList.take st.curCount ∧
    SpineEnvChain plan.units cancelTk? emptyEnv pref st.batchStartEnv)

theorem stepSpine_preserves_inv {plan : ReplayPlan} {cancelTk? : Option IO.CancelToken}
    {emptyEnv : Lean.Kernel.Environment} {done : List Nat} {st st' : SpineState} {u : Nat}
    (hinv : SpineInv plan cancelTk? emptyEnv done st)
    (hstep : stepSpine plan cancelTk? st u = .ok st') :
    SpineInv plan cancelTk? emptyEnv (done ++ [u]) st' := by
  obtain ⟨hchain, hsz, hle, hsel, hinb⟩ := hinv
  have hspec := (stepSpine_ok_iff plan cancelTk? st u st').mp hstep
  rcases hspec with ⟨name, d, deps, b, env', hun, hb, hidx, hadd, hst'⟩ |
      ⟨rep, all, d, ctors, recs, deps, env', hun, hnotIn, hadd, hct, hrc, hst'⟩ |
      ⟨entries, deps, env', hun, hnotIn, hadd, hqt, hst'⟩
  · generalize hst0 :
      (if st.inBatch = true then st else { st with inBatch := true, batchStartEnv := st.env, curCount := 0 }) = st0
      at hb hidx hadd hst'
    have hst0Env : st0.env = st.env := by subst hst0; split <;> rfl
    have hst0Sel : st0.selected = st.selected := by subst hst0; split <;> rfl
    have hst0Cur : st0.batchCursor = st.batchCursor := by subst hst0; split <;> rfl
    have hpref : ∃ pref, done = pref ++ b.unitIndices.toList.take st0.curCount ∧
        SpineEnvChain plan.units cancelTk? emptyEnv pref st0.batchStartEnv := by
      cases hin : st.inBatch with
      | true =>
        obtain ⟨b0, pref, hb0, _, hdone, hpc⟩ := hinb hin
        have hst0Eq : st0 = st := by rw [← hst0]; simp [hin]
        rw [hst0Eq] at hb ⊢
        have hbEq : b0 = b := Option.some.inj (hb0.symm.trans hb)
        subst hbEq
        exact ⟨pref, hdone, hpc⟩
      | false =>
        have hst0Eq : st0 = { st with inBatch := true, batchStartEnv := st.env, curCount := 0 } := by
          rw [← hst0]; simp [hin]
        rw [hst0Eq]
        exact ⟨done, by simp, hchain⟩
    obtain ⟨pref, hdonePref, hprefChain⟩ := hpref
    have hcurLt : st0.curCount < b.unitIndices.size := (Array.getElem?_eq_some_iff.mp hidx).1
    have hdoneNext : done ++ [u] = pref ++ b.unitIndices.toList.take (st0.curCount + 1) := by
      rw [hdonePref, List.append_assoc, List.take_add_one]
      have hlistGet : b.unitIndices.toList[st0.curCount]? = some u := by
        simpa using hidx
      simp [hlistGet]
    have hchainNext : SpineEnvChain plan.units cancelTk? emptyEnv (done ++ [u]) env' :=
      spineEnvChain_snoc hchain (.inl ⟨name, d, deps, hun, hst0Env ▸ hadd⟩)
    have hcurLtBatches : st0.batchCursor < plan.batches.size := (Array.getElem?_eq_some_iff.mp hb).1
    subst hst'
    unfold SpineInv
    by_cases hclose : (st0.curCount + 1 == b.unitIndices.size) = true
    · simp only [hclose, ↓reduceIte]
      have hlenEq : st0.curCount + 1 = b.unitIndices.size := beq_iff_eq.mp hclose
      have htakeFull : b.unitIndices.toList.take (st0.curCount + 1) = b.unitIndices.toList :=
        List.take_of_length_le (by simpa using Nat.le_of_eq hlenEq.symm)
      refine ⟨hchainNext, by simp [hst0Sel, hst0Cur, hsz], by omega, ?_, by simp⟩
      intro k hk
      by_cases hkOld : k < st0.batchCursor
      · obtain ⟨envk, bk, hsk, hbk, pk, sk, hdk, hck⟩ := hsel k (hst0Cur ▸ hkOld)
        refine ⟨envk, bk, ?_, hbk, pk, sk ++ [u], by simp [hdk, List.append_assoc], hck⟩
        have hkSz : k < st.selected.size := by omega
        rw [hst0Sel, Array.getElem?_push_lt hkSz]
        rw [Array.getElem?_eq_getElem hkSz] at hsk
        exact hsk
      · have hkEq : k = st0.batchCursor := by omega
        subst hkEq
        refine ⟨st0.batchStartEnv, b, ?_, hb, pref, [], ?_, hprefChain⟩
        · have hszEq : st0.selected.size = st0.batchCursor := by rw [hst0Sel, hst0Cur, hsz]
          rw [← hszEq, Array.getElem?_push_size]
        · simpa [htakeFull] using hdoneNext
    · have hcloseF : (st0.curCount + 1 == b.unitIndices.size) = false := by simpa using hclose
      have hne : st0.curCount + 1 ≠ b.unitIndices.size := by simpa [beq_iff_eq] using hclose
      simp only [hcloseF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hchainNext, by simpa [hst0Sel, hst0Cur] using hsz, by simpa [hst0Cur] using hle, ?_, ?_⟩
      · intro k hk
        obtain ⟨envk, bk, hsk, hbk, pk, sk, hdk, hck⟩ := hsel k (hst0Cur ▸ hk)
        exact ⟨envk, bk, hst0Sel ▸ hsk, hbk, pk, sk ++ [u], by simp [hdk, List.append_assoc], hck⟩
      · intro _
        exact ⟨b, pref, hb, by omega, hdoneNext, hprefChain⟩
  · subst hst'
    have hchainNext : SpineEnvChain plan.units cancelTk? emptyEnv (done ++ [u]) env' :=
      spineEnvChain_snoc hchain (.inr (.inl ⟨rep, all, d, ctors, recs, deps, hun, hadd, hct, hrc⟩))
    refine ⟨hchainNext, hsz, hle, ?_, fun h => by rw [hnotIn] at h; cases h⟩
    intro k hk
    obtain ⟨envk, bk, hsk, hbk, pk, sk, hdk, hck⟩ := hsel k hk
    exact ⟨envk, bk, hsk, hbk, pk, sk ++ [u], by simp [hdk, List.append_assoc], hck⟩
  · subst hst'
    have hchainNext : SpineEnvChain plan.units cancelTk? emptyEnv (done ++ [u]) env' :=
      spineEnvChain_snoc hchain (.inr (.inr ⟨entries, deps, hun, hadd, hqt⟩))
    refine ⟨hchainNext, hsz, hle, ?_, fun h => by rw [hnotIn] at h; cases h⟩
    intro k hk
    obtain ⟨envk, bk, hsk, hbk, pk, sk, hdk, hck⟩ := hsel k hk
    exact ⟨envk, bk, hsk, hbk, pk, sk ++ [u], by simp [hdk, List.append_assoc], hck⟩

theorem buildSpine_foldlM_inv {plan : ReplayPlan} {cancelTk? : Option IO.CancelToken}
    {emptyEnv : Lean.Kernel.Environment} (us : List Nat) (done : List Nat) (st fin : SpineState)
    (hinv : SpineInv plan cancelTk? emptyEnv done st)
    (hfold : us.foldlM (init := st) (stepSpine plan cancelTk?) = .ok fin) :
    SpineInv plan cancelTk? emptyEnv (done ++ us) fin := by
  induction us generalizing done st with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hfold
    subst hfold
    simpa using hinv
  | cons u rest ih =>
    simp only [List.foldlM_cons] at hfold
    cases hst : stepSpine plan cancelTk? st u with
    | error e => simp [hst, bind, Except.bind] at hfold
    | ok st1 =>
      simp only [hst, bind, Except.bind] at hfold
      have h1 := stepSpine_preserves_inv hinv hst
      simpa [List.append_assoc] using ih (done ++ [u]) st1 h1 hfold

theorem buildSpine_sound {emptyEnv : Lean.Kernel.Environment} {plan : ReplayPlan}
    {cancelTk? : Option IO.CancelToken} {work : Array (Lean.Kernel.Environment × Batch)}
    (h : buildSpine emptyEnv plan cancelTk? = .ok work) :
    (∃ envFin, SpineEnvChain plan.units cancelTk? emptyEnv plan.order.toList envFin) ∧
    work.size = plan.batches.size ∧
    work.toList.map (·.2) = plan.batches.toList ∧
    (∀ k < plan.batches.size, ∃ env b,
      work[k]? = some (env, b) ∧
      plan.batches[k]? = some b ∧
      ∃ pref suf, plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
        SpineEnvChain plan.units cancelTk? emptyEnv pref env) := by
  unfold buildSpine at h
  let init : SpineState := {
    env := emptyEnv
    selected := #[]
    batchCursor := 0
    inBatch := false
    batchStartEnv := emptyEnv
    curCount := 0
  }
  cases hfold : plan.order.foldlM (init := init) (stepSpine plan cancelTk?) with
  | error e => simp [init, hfold, bind, Except.bind] at h
  | ok fin =>
    simp only [init, hfold, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hguard
      cases h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hguard
      have hcurEq : fin.batchCursor = plan.batches.size := hguard.2
      rw [← Array.foldlM_toList] at hfold
      have hinit : SpineInv plan cancelTk? emptyEnv [] init :=
        ⟨.nil emptyEnv, rfl, Nat.zero_le _, (fun _ hk => by simp [init] at hk), by simp [init]⟩
      have hfin := buildSpine_foldlM_inv plan.order.toList [] init fin hinit hfold
      simp only [List.nil_append] at hfin
      obtain ⟨hchain, hsz, _, hsel, _⟩ := hfin
      have hworkSz : fin.selected.size = plan.batches.size := hsz.trans hcurEq
      have hsel' : ∀ k < plan.batches.size, ∃ env b,
          fin.selected[k]? = some (env, b) ∧
          plan.batches[k]? = some b ∧
          ∃ pref suf, plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
            SpineEnvChain plan.units cancelTk? emptyEnv pref env :=
        fun k hk => hsel k (hcurEq ▸ hk)
      refine ⟨⟨fin.env, hchain⟩, hworkSz, ?_, hsel'⟩
      apply List.ext_getElem?
      intro k
      by_cases hk : k < plan.batches.size
      · obtain ⟨env, b, hwk, hbk, _⟩ := hsel' k hk
        have hwkL : fin.selected.toList[k]? = some (env, b) := by simpa using hwk
        have hbkL : plan.batches.toList[k]? = some b := by simpa using hbk
        simp [List.getElem?_map, hwkL, hbkL]
      · have hge1 : fin.selected.toList.length ≤ k := by simpa [hworkSz] using Nat.le_of_not_lt hk
        have hge2 : plan.batches.toList.length ≤ k := by simpa using Nat.le_of_not_lt hk
        rw [List.getElem?_eq_none (by simpa using hge1), List.getElem?_eq_none hge2]

def SafeConstantChecked (constants : Std.HashMap Name ConstantInfo) (plan : ReplayPlan)
    (cancelTk? : Option IO.CancelToken) (emptyEnv : Lean.Kernel.Environment) (k : Name) :
    ConstantInfo → Prop
  | .axiomInfo v =>
    ∃ (env0 : Lean.Kernel.Environment) (b : Batch) (pref suf : List Nat)
      (envBefore envAfter : Lean.Kernel.Environment),
      plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
      SpineEnvChain plan.units cancelTk? emptyEnv pref env0 ∧
      (∃ envB, BatchChecked plan.units cancelTk? env0 b.unitIndices.toList envB) ∧
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth (.axiomDecl v) cancelTk? = .ok envAfter
  | .defnInfo v =>
    ∃ (env0 : Lean.Kernel.Environment) (b : Batch) (pref suf : List Nat)
      (envBefore envAfter : Lean.Kernel.Environment),
      plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
      SpineEnvChain plan.units cancelTk? emptyEnv pref env0 ∧
      (∃ envB, BatchChecked plan.units cancelTk? env0 b.unitIndices.toList envB) ∧
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth (.defnDecl v) cancelTk? = .ok envAfter
  | .thmInfo v =>
    ∃ (env0 : Lean.Kernel.Environment) (b : Batch) (pref suf : List Nat)
      (envBefore envAfter : Lean.Kernel.Environment),
      plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
      SpineEnvChain plan.units cancelTk? emptyEnv pref env0 ∧
      (∃ envB, BatchChecked plan.units cancelTk? env0 b.unitIndices.toList envB) ∧
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth (.thmDecl v) cancelTk? = .ok envAfter
  | .opaqueInfo v =>
    ∃ (env0 : Lean.Kernel.Environment) (b : Batch) (pref suf : List Nat)
      (envBefore envAfter : Lean.Kernel.Environment),
      plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
      SpineEnvChain plan.units cancelTk? emptyEnv pref env0 ∧
      (∃ envB, BatchChecked plan.units cancelTk? env0 b.unitIndices.toList envB) ∧
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth (.opaqueDecl v) cancelTk? = .ok envAfter
  | .inductInfo iv =>
    ∃ (lparams : List Name) (nparams : Nat) (indTypes : List Lean.InductiveType)
      (envBefore envAfter : Lean.Kernel.Environment),
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth (.inductDecl lparams nparams indTypes false) cancelTk? = .ok envAfter ∧
      ListRel (InductTypeMatches constants lparams nparams iv.all) iv.all indTypes ∧
      k ∈ iv.all
  | .ctorInfo cv =>
    ∃ (rep : Name) (all : List Name) (d : Lean.Declaration)
      (ctors : List (Name × Lean.ConstructorVal)) (recs : List (Name × Lean.RecursorVal))
      (deps : List Name) (envBefore envAfter : Lean.Kernel.Environment) (actual : Lean.ConstructorVal),
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok envAfter ∧
      UnitFidelity constants (.induct rep all d ctors recs deps) ∧
      (k, cv) ∈ ctors ∧
      envAfter.find? k = some (.ctorInfo actual) ∧
      (actual == cv) = true
  | .recInfo rv =>
    ∃ (rep : Name) (all : List Name) (d : Lean.Declaration)
      (ctors : List (Name × Lean.ConstructorVal)) (recs : List (Name × Lean.RecursorVal))
      (deps : List Name) (envBefore envAfter : Lean.Kernel.Environment) (actual : Lean.RecursorVal),
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok envAfter ∧
      UnitFidelity constants (.induct rep all d ctors recs deps) ∧
      (k, rv) ∈ recs ∧
      envAfter.find? k = some (.recInfo actual) ∧
      (actual == rv) = true
  | .quotInfo qv =>
    ∃ (envBefore envAfter : Lean.Kernel.Environment) (actual : Lean.QuotVal),
      envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth .quotDecl cancelTk? = .ok envAfter ∧
      envAfter.find? k = some (.quotInfo actual) ∧
      (actual == qv) = true

theorem replayParallel_checks_all_safe {constants : Std.HashMap Name ConstantInfo}
    {plan : ReplayPlan} {emptyEnv : Lean.Kernel.Environment}
    {cancelTk? : Option IO.CancelToken} {work : Array (Lean.Kernel.Environment × Batch)}
    (hval : PlanValid constants plan)
    (hspine : buildSpine emptyEnv plan cancelTk? = .ok work)
    (hbatches : firstBatchError
      (work.toList.reverse.map fun (env, batch) =>
        Task.spawn (prio := .default) fun _ => verifyBatch env plan.units batch cancelTk?) = .ok ()) :
    (∃ envFin, SpineEnvChain plan.units cancelTk? emptyEnv plan.order.toList envFin) ∧
    (∀ p ∈ work.toList,
      ∃ pref suf, plan.order.toList = pref ++ p.2.unitIndices.toList ++ suf ∧
        SpineEnvChain plan.units cancelTk? emptyEnv pref p.1 ∧
        ∃ envB, BatchChecked plan.units cancelTk? p.1 p.2.unitIndices.toList envB) ∧
    (∀ k ci, constants[k]? = some ci → isSafeReplayable ci = true →
      ci.name = k ∧ SafeConstantChecked constants plan cancelTk? emptyEnv k ci) := by
  obtain ⟨⟨envFin, hchain⟩, hworkSz, _, hsel⟩ := buildSpine_sound hspine
  rw [firstBatchError_reverse_ok_iff] at hbatches
  have hworkChecked : ∀ p ∈ work.toList,
      ∃ pref suf, plan.order.toList = pref ++ p.2.unitIndices.toList ++ suf ∧
        SpineEnvChain plan.units cancelTk? emptyEnv pref p.1 ∧
        ∃ envB, BatchChecked plan.units cancelTk? p.1 p.2.unitIndices.toList envB := by
    intro p hp
    obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hp
    have hidxLtB : idx < plan.batches.size := by simpa [hworkSz] using hidxLt
    obtain ⟨env, b, hwk, _, pref, suf, hordEq, hpc⟩ := hsel idx hidxLtB
    have hget : work[idx]? = some p := by
      rw [Array.getElem?_eq_getElem (by simpa using hidxLt)]
      exact congrArg some hidxEq
    have hpEq : (env, b) = p := Option.some.inj (hwk.symm.trans hget)
    subst hpEq
    exact ⟨pref, suf, hordEq, hpc, (verifyBatch_ok_iff env plan.units b cancelTk?).mp (hbatches (env, b) hp)⟩
  have hdeclChecked : ∀ u name d deps, u ∈ plan.order.toList →
      plan.units[u]? = some (.decl name d deps) →
      ∃ (env0 : Lean.Kernel.Environment) (b : Batch) (pref suf : List Nat)
        (envBefore envAfter : Lean.Kernel.Environment),
        plan.order.toList = pref ++ b.unitIndices.toList ++ suf ∧
        SpineEnvChain plan.units cancelTk? emptyEnv pref env0 ∧
        (∃ envB, BatchChecked plan.units cancelTk? env0 b.unitIndices.toList envB) ∧
        envBefore.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? = .ok envAfter := by
    intro u name d deps huMem hun
    have hisDecl : isDeclUnit plan.units u = true := by
      simp [isDeclUnit, hun, ReplayUnit.isDecl]
    have hinFlat : u ∈ plan.batches.toList.flatMap (·.unitIndices.toList) := by
      rw [hval.2.2.2.2.2.2]
      exact List.mem_filter.mpr ⟨huMem, hisDecl⟩
    obtain ⟨b, hbMem, huInB⟩ := List.mem_flatMap.mp hinFlat
    obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hbMem
    have hidxLt' : idx < plan.batches.size := by simpa using hidxLt
    obtain ⟨env0, b', hwk, hbk, pref, suf, hordEq, hpc⟩ := hsel idx hidxLt'
    have hbk' : plan.batches[idx]? = some b := by
      rw [Array.getElem?_eq_getElem hidxLt']
      exact congrArg some hidxEq
    have hbEq : b' = b := Option.some.inj (hbk.symm.trans hbk')
    subst b'
    have hwkMem : (env0, b) ∈ work.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hwk)
    obtain ⟨envB, hbc⟩ := (verifyBatch_ok_iff env0 plan.units b cancelTk?).mp (hbatches (env0, b) hwkMem)
    obtain ⟨name', d', deps', envBefore, envAfter, hun', hadd⟩ := batchChecked_mem_addDeclCore hbc huInB
    have hEq : ReplayUnit.decl name' d' deps' = .decl name d deps := Option.some.inj (hun'.symm.trans hun)
    cases hEq
    exact ⟨env0, b, pref, suf, envBefore, envAfter, hordEq, hpc, ⟨envB, hbc⟩, hadd⟩
  refine ⟨⟨envFin, hchain⟩, hworkChecked, ?_⟩
  intro k ci hk hs
  obtain ⟨hname, i, hi, u, unit, hord, hun, hcov⟩ := planValid_covers_constant hval hk hs
  have huMem : u ∈ plan.order.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hord)
  have hfid := planValid_unit_fidelity hval (Array.getElem?_eq_some_iff.mp hun).1 hun
  refine ⟨hname, ?_⟩
  cases ci with
  | axiomInfo v =>
    obtain ⟨deps, rfl⟩ := hcov
    exact hdeclChecked u k (.axiomDecl v) deps huMem hun
  | defnInfo v =>
    obtain ⟨deps, rfl⟩ := hcov
    exact hdeclChecked u k (.defnDecl v) deps huMem hun
  | thmInfo v =>
    obtain ⟨deps, rfl⟩ := hcov
    exact hdeclChecked u k (.thmDecl v) deps huMem hun
  | opaqueInfo v =>
    obtain ⟨deps, rfl⟩ := hcov
    exact hdeclChecked u k (.opaqueDecl v) deps huMem hun
  | inductInfo iv =>
    obtain ⟨rep, all, d, ctors, recs, deps, rfl, hkIn⟩ := hcov
    obtain ⟨envBefore, envAfter, hact⟩ := spineEnvChain_mem hchain huMem
    rcases hact with ⟨_, _, _, hun', _⟩ | ⟨_, _, d', _, _, _, hun', hadd, _, _⟩ | ⟨_, _, hun', _⟩
    · rw [hun] at hun'; cases hun'
    · have hEq := Option.some.inj (hun'.symm.trans hun)
      cases hEq
      obtain ⟨_, ⟨lparams, nparams, indTypes, rfl, hf2⟩, _⟩ := hfid
      obtain ⟨it, _, hmatch⟩ := listRel_forall_left hf2 hkIn
      obtain ⟨ti, htiConst, _, _, htiAll, _⟩ := hmatch
      have htiEq : ti = iv := ConstantInfo.inductInfo.inj (Option.some.inj (htiConst.symm.trans hk))
      subst htiEq
      rw [← htiAll] at hkIn hf2
      exact ⟨lparams, nparams, indTypes, envBefore, envAfter, hadd, hf2, hkIn⟩
    · rw [hun] at hun'; cases hun'
  | ctorInfo cv =>
    obtain ⟨rep, all, d, ctors, recs, deps, rfl, hctMem⟩ := hcov
    obtain ⟨envBefore, envAfter, hact⟩ := spineEnvChain_mem hchain huMem
    rcases hact with ⟨_, _, _, hun', _⟩ | ⟨_, _, d', ctors', _, _, hun', hadd, hctCheck, _⟩ | ⟨_, _, hun', _⟩
    · rw [hun] at hun'; cases hun'
    · have hEq := Option.some.inj (hun'.symm.trans hun)
      cases hEq
      obtain ⟨actual, hfind, hbeq⟩ := hctCheck (k, cv) hctMem
      exact ⟨rep, all, d, ctors, recs, deps, envBefore, envAfter, actual, hadd, hfid, hctMem, hfind, hbeq⟩
    · rw [hun] at hun'; cases hun'
  | recInfo rv =>
    obtain ⟨rep, all, d, ctors, recs, deps, rfl, hrcMem⟩ := hcov
    obtain ⟨envBefore, envAfter, hact⟩ := spineEnvChain_mem hchain huMem
    rcases hact with ⟨_, _, _, hun', _⟩ | ⟨_, _, d', _, recs', _, hun', hadd, _, hrcCheck⟩ | ⟨_, _, hun', _⟩
    · rw [hun] at hun'; cases hun'
    · have hEq := Option.some.inj (hun'.symm.trans hun)
      cases hEq
      obtain ⟨actual, hfind, hbeq⟩ := hrcCheck (k, rv) hrcMem
      exact ⟨rep, all, d, ctors, recs, deps, envBefore, envAfter, actual, hadd, hfid, hrcMem, hfind, hbeq⟩
    · rw [hun] at hun'; cases hun'
  | quotInfo qv =>
    obtain ⟨entries, deps, rfl, hqMem⟩ := hcov
    obtain ⟨envBefore, envAfter, hact⟩ := spineEnvChain_mem hchain huMem
    rcases hact with ⟨_, _, _, hun', _⟩ | ⟨_, _, _, _, _, _, hun', _⟩ | ⟨entries', _, hun', hadd, hqCheck⟩
    · rw [hun] at hun'; cases hun'
    · rw [hun] at hun'; cases hun'
    · have hEq := Option.some.inj (hun'.symm.trans hun)
      cases hEq
      obtain ⟨actual, hfind, hbeq⟩ := hqCheck (k, qv) hqMem
      exact ⟨envBefore, envAfter, actual, hadd, hfind, hbeq⟩

def replayPlanRecord :
    IntentRecord (Std.HashMap Name ConstantInfo → Except String ReplayPlan) where
  shape := .function (Std.HashMap Name ConstantInfo) (fun _ => Except String ReplayPlan)
  dom := []
  props := [
    ⟨"every accepted plan faithfully covers all safe non-partial constants and their dependencies (including stripped quotient companions) uniquely in acyclic order with exact declaration batching",
      fun f => ∀ m plan, f m = .ok plan → PlanValid m plan⟩,
    ⟨"empty constant map is accepted",
      fun f => ∃ plan, f {} = .ok plan⟩]
  vocab := [
    ⟨"valid replay plan", Std.HashMap Name ConstantInfo × ReplayPlan, fun p => PlanValid p.1 p.2⟩]

theorem replayPlan_meets_iff (f : Std.HashMap Name ConstantInfo → Except String ReplayPlan) :
    replayPlanRecord.Meets f ↔
      (∀ m plan, f m = .ok plan → PlanValid m plan) ∧ (∃ plan, f {} = .ok plan) := by
  simp [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, replayPlanRecord]

def emptyPlan : ReplayPlan where
  units := #[]
  owner := {}
  order := #[]
  batches := #[]

theorem emptyPlan_valid : PlanValid {} emptyPlan := by
  refine ⟨rfl, ?_, ?_, ?_, by simp [emptyPlan], ?_, by simp [emptyPlan]⟩
  · intro u hu
    simp [emptyPlan] at hu
  · intro k ci hk _
    simp at hk
  · intro u₁ _ _ _ _ hu₁
    simp [emptyPlan] at hu₁
  · intro i hi
    simp [emptyPlan] at hi

theorem hashMap_toList_singleton {α : Type} (k : Name) (v : α) :
    (({} : Std.HashMap Name α).insert k v).toList = [(k, v)] := by
  have hlen : (({} : Std.HashMap Name α).insert k v).toList.length = 1 := by
    rw [Std.HashMap.length_toList, Std.HashMap.size_insert]
    simp
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
  have hmem : (k, v) ∈ (({} : Std.HashMap Name α).insert k v).toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by simp)
  rw [hp, List.mem_singleton] at hmem
  subst hmem
  exact hp

theorem buildPlan_empty_ok : buildPlan {} = .ok emptyPlan := by
  have htoList : ({} : Std.HashMap Name ConstantInfo).toList = [] := by
    simp
  have hsafe : safeEntries {} = .ok #[] := by
    unfold safeEntries
    rw [htoList]
    simp [List.mergeSort_nil, pure, Except.pure]
  have hcol : collectUnits {} = .ok (#[], {}) := by
    rw [collectUnits_eq_seq]
    unfold collectUnitsSeq
    rw [hsafe]
    simp only [bind, Except.bind, pure, Except.pure, Array.foldl_empty, Array.foldlM_empty,
      Array.isEmpty_empty, ↓reduceIte, Array.toList_empty, List.mergeSort_nil]
    rfl
  have hcov : safeCovered {} {} #[] = true := by
    unfold safeCovered
    rw [htoList]
    rfl
  have huniq : ownersUnique {} #[] = true := rfl
  have hfilt : ∀ xs : List Name, xs.filterMap (fun k => ({} : Std.HashMap Name Nat)[k]?) = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih => simp
  unfold buildPlan
  rw [buildPlanWithBatchSize_eq_seq]
  unfold buildPlanWithBatchSizeSeq
  rw [← collectUnits_eq_seq, hcol]
  simp only [bind, Except.bind, hcov, huniq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hfilt]
  rfl

theorem replayPlan_meets : replayPlanRecord.Meets buildPlan := by
  rw [replayPlan_meets_iff]
  exact ⟨fun _ _ h => buildPlanWithBatchSize_valid h, ⟨emptyPlan, buildPlan_empty_ok⟩⟩

def sampleAxA : ConstantInfo :=
  .axiomInfo { name := `Sample.A, levelParams := [], type := .sort .zero, isUnsafe := false }

def sampleOrphanCtor : ConstantInfo :=
  .ctorInfo {
    name := `Orphan.mk
    levelParams := []
    type := .sort .zero
    induct := `Orphan
    cidx := 0
    numParams := 0
    numFields := 0
    isUnsafe := false
  }

def sampleOrphanRec : ConstantInfo :=
  .recInfo {
    name := `Orphan.rec
    levelParams := []
    type := .sort .zero
    all := [`Orphan]
    numParams := 0
    numIndices := 0
    numMotives := 1
    numMinors := 0
    rules := []
    k := false
    isUnsafe := false
  }

def singletonAxMap : Std.HashMap Name ConstantInfo :=
  ({} : Std.HashMap Name ConstantInfo).insert `Sample.A sampleAxA

def mismatchMap : Std.HashMap Name ConstantInfo :=
  ({} : Std.HashMap Name ConstantInfo).insert `Sample.Wrong sampleAxA

def orphanCtorMap : Std.HashMap Name ConstantInfo :=
  ({} : Std.HashMap Name ConstantInfo).insert `Orphan.mk sampleOrphanCtor

def orphanRecMap : Std.HashMap Name ConstantInfo :=
  ({} : Std.HashMap Name ConstantInfo).insert `Orphan.rec sampleOrphanRec

theorem replayPlan_admits_singleton_axiom
    (hsort : (Lean.Expr.sort .zero).getUsedConstants = #[]) :
    (buildPlan singletonAxMap).isOk = true := by
  have htoList : singletonAxMap.toList = [(`Sample.A, sampleAxA)] :=
    hashMap_toList_singleton `Sample.A sampleAxA
  have hsafe : safeEntries singletonAxMap = .ok #[(`Sample.A, sampleAxA)] := by
    unfold safeEntries
    rw [htoList]
    simp [sampleAxA, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial,
      ConstantInfo.name, ConstantInfo.toConstantVal, List.mergeSort_singleton]
  let u0 : ReplayUnit :=
    .decl `Sample.A
      (.axiomDecl { name := `Sample.A, levelParams := [], type := .sort .zero, isUnsafe := false })
      (infoDeps sampleAxA)
  have hcol : collectUnits singletonAxMap =
      .ok (#[u0], ({} : Std.HashMap Name Nat).insert `Sample.A 0) := by
    rw [collectUnits_eq_seq]
    unfold collectUnitsSeq
    rw [hsafe]
    simp [bind, Except.bind, pure, Except.pure, collectUnitStep, sampleAxA, u0,
      List.mergeSort_singleton, Array.zipIdx, ReplayUnit.ownedNames]
  have hcov : safeCovered singletonAxMap (({} : Std.HashMap Name Nat).insert `Sample.A 0) #[u0] = true := by
    unfold safeCovered
    rw [htoList]
    simp [sampleAxA, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial,
      ConstantInfo.name, ConstantInfo.toConstantVal, unitOf, u0, ReplayUnit.ownedNames]
  have huniq : ownersUnique (({} : Std.HashMap Name Nat).insert `Sample.A 0) #[u0] = true := by
    simp [ownersUnique, u0, ReplayUnit.ownedNames]
  have hdeps0 : infoDeps sampleAxA = [] := by
    simp [infoDeps, sampleAxA, ConstantInfo.type, ConstantInfo.toConstantVal, ConstantInfo.value?, exprDeps, hsort]
  have hudeps : unitDeps #[u0] (({} : Std.HashMap Name Nat).insert `Sample.A 0) 0 = [] := by
    simp [unitDeps, u0, ReplayUnit.deps, hdeps0]
  have hfilt : ∀ xs : List Name, (`Sample.A ∉ xs) →
      xs.filterMap (fun k => (({} : Std.HashMap Name Nat).insert `Sample.A 0)[k]?) = [] := by
    intro xs hnot
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hne : x ≠ `Sample.A := fun heq => hnot (heq ▸ List.mem_cons_self ..)
      have hnot' : `Sample.A ∉ rest := fun hm => hnot (List.mem_cons_of_mem x hm)
      have hget : (({} : Std.HashMap Name Nat).insert `Sample.A 0)[x]? = none := by
        rw [Std.HashMap.getElem?_insert]
        have : (`Sample.A == x) = false := beq_false_of_ne hne.symm
        simp [this]
      simp [hget, ih hnot']
  have hnotIn : `Sample.A ∉ (Regula.Closed.Input.kernelNames ++ [`Eq, `Quot]) := by
    simp [Regula.Closed.Input.kernelNames]
  unfold buildPlan
  rw [buildPlanWithBatchSize_eq_seq]
  unfold buildPlanWithBatchSizeSeq
  rw [← collectUnits_eq_seq, hcol]
  simp only [bind, Except.bind, hcov, huniq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hfilt _ hnotIn]
  simp [hudeps, backReach, kahnWaves, kahnGo, sortUnitIds, qsortSmall, validateOrder, buildRank,
    Except.isOk, Except.toBool]

theorem replayPlan_refuses_name_mismatch : (buildPlan mismatchMap).isOk = false :=
  buildPlan_refuses_name_mismatch (k := `Sample.Wrong) (ci := sampleAxA)
    (by simp [mismatchMap])
    (by simp [sampleAxA, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
    (by simp [sampleAxA, ConstantInfo.name, ConstantInfo.toConstantVal])

theorem replayPlan_refuses_orphan_ctor : (buildPlan orphanCtorMap).isOk = false := by
  have htoList : orphanCtorMap.toList = [(`Orphan.mk, sampleOrphanCtor)] :=
    hashMap_toList_singleton `Orphan.mk sampleOrphanCtor
  have hsafe : safeEntries orphanCtorMap = .ok #[(`Orphan.mk, sampleOrphanCtor)] := by
    unfold safeEntries
    rw [htoList]
    simp [sampleOrphanCtor, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial,
      ConstantInfo.name, ConstantInfo.toConstantVal, List.mergeSort_singleton]
  have hcol : ∃ e, collectUnits orphanCtorMap = .error e := by
    rw [collectUnits_eq_seq]
    unfold collectUnitsSeq
    rw [hsafe]
    simp [bind, Except.bind, collectUnitStep, sampleOrphanCtor]
  obtain ⟨e, he⟩ := hcol
  unfold buildPlan buildPlanWithBatchSize
  rw [he]
  rfl

theorem replayPlan_refuses_orphan_rec : (buildPlan orphanRecMap).isOk = false := by
  have htoList : orphanRecMap.toList = [(`Orphan.rec, sampleOrphanRec)] :=
    hashMap_toList_singleton `Orphan.rec sampleOrphanRec
  have hsafe : safeEntries orphanRecMap = .ok #[(`Orphan.rec, sampleOrphanRec)] := by
    unfold safeEntries
    rw [htoList]
    simp [sampleOrphanRec, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial,
      ConstantInfo.name, ConstantInfo.toConstantVal, List.mergeSort_singleton]
  have hcol : ∃ e, collectUnits orphanRecMap = .error e := by
    rw [collectUnits_eq_seq]
    unfold collectUnitsSeq
    rw [hsafe]
    simp [bind, Except.bind, collectUnitStep, sampleOrphanRec]
  obtain ⟨e, he⟩ := hcol
  unfold buildPlan buildPlanWithBatchSize
  rw [he]
  rfl

theorem replayPlan_always_error_fails :
    ¬ replayPlanRecord.Meets (fun _ => .error "refuse all") := by
  rw [replayPlan_meets_iff]
  rintro ⟨_, plan, h⟩
  cases h

theorem replayPlan_always_empty_fails :
    ¬ replayPlanRecord.Meets (fun _ => .ok emptyPlan) := by
  rw [replayPlan_meets_iff]
  rintro ⟨hval, _⟩
  have h := hval singletonAxMap emptyPlan rfl
  obtain ⟨_, i, hi, _⟩ := h.2.2.1 `Sample.A sampleAxA (by simp [singletonAxMap])
    (by simp [sampleAxA, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
  simp [emptyPlan] at hi

def sampleThmT : ConstantInfo :=
  .thmInfo { name := `Sample.T, levelParams := [], type := .sort .zero, value := .sort .zero }

def singletonThmMap : Std.HashMap Name ConstantInfo :=
  ({} : Std.HashMap Name ConstantInfo).insert `Sample.T sampleThmT

def dummyAxiomUnit (k : Name) : ReplayUnit :=
  .decl k (.axiomDecl { name := k, levelParams := [], type := .sort .zero, isUnsafe := false }) []

def dummyAxiomPlanner (constants : Std.HashMap Name ConstantInfo) : Except String ReplayPlan :=
  let safe := constants.toList.filter fun (_, ci) => isSafeReplayable ci
  if safe.all fun (k, ci) => ci.name == k then
    let units := (safe.map fun (k, _) => dummyAxiomUnit k).toArray
    let owner := units.zipIdx.foldl (init := {}) fun m (u, idx) => m.insert u.key idx
    let order := Array.range units.size
    .ok { units, owner, order, batches := buildBatches units order defaultBatchSize }
  else
    .error "name mismatch"

theorem replayPlan_dummy_axiom_fails :
    ¬ replayPlanRecord.Meets dummyAxiomPlanner := by
  rw [replayPlan_meets_iff]
  rintro ⟨hval, _⟩
  have htoList : singletonThmMap.toList = [(`Sample.T, sampleThmT)] :=
    hashMap_toList_singleton `Sample.T sampleThmT
  have hplan : ∃ plan, dummyAxiomPlanner singletonThmMap = .ok plan ∧
      plan.units = #[dummyAxiomUnit `Sample.T] := by
    unfold dummyAxiomPlanner
    rw [htoList]
    simp [sampleThmT, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial,
      ConstantInfo.name, ConstantInfo.toConstantVal]
  obtain ⟨plan, hok, hunits⟩ := hplan
  have hv := hval singletonThmMap plan hok
  obtain ⟨_, i, _, u, unit, _, hun, hcov⟩ :=
    hv.2.2.1 `Sample.T sampleThmT (by simp [singletonThmMap])
      (by simp [sampleThmT, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
  rw [hunits] at hun
  have huLt : u < 1 := by simpa using (Array.getElem?_eq_some_iff.mp hun).1
  have huZero : u = 0 := by omega
  subst huZero
  simp only [Array.getElem?_eq_getElem (by decide : 0 < #[dummyAxiomUnit `Sample.T].size),
    Option.some.injEq] at hun
  subst hun
  obtain ⟨_, heq⟩ := hcov
  cases heq

theorem collectUnits_eq_seq (constants : Std.HashMap Name ConstantInfo) :
    Regula.ReplayPartition.collectUnits constants = Regula.ReplayPartition.collectUnitsSeq constants :=
  Regula.ReplayPartition.collectUnits_eq_seq constants

theorem buildPlanWithBatchSize_eq_seq (constants : Std.HashMap Name ConstantInfo) (batchSize : Nat) :
    Regula.ReplayPartition.buildPlanWithBatchSize constants batchSize =
      Regula.ReplayPartition.buildPlanWithBatchSizeSeq constants batchSize :=
  Regula.ReplayPartition.buildPlanWithBatchSize_eq_seq constants batchSize

theorem replayPlan_o2 : O2 replayPlanRecord := by
  rw [o2_correct]
  refine ⟨⟨buildPlan, by simp [replayPlanRecord]⟩, ?_⟩
  intro p hp
  simp only [replayPlanRecord, List.mem_singleton] at hp
  subst hp
  exact ⟨({}, emptyPlan), emptyPlan_valid⟩

theorem replayPlan_o2Run : O2Run replayPlanRecord :=
  o2Run_of_meets replayPlan_meets

theorem replayPlan_o3 : O3 replayPlanRecord := by
  rw [o3_correct]
  intro p hp
  simp only [replayPlanRecord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨fun _ => .ok emptyPlan, fun h => ?_⟩
    exact replayPlan_always_empty_fails ((replayPlan_meets_iff _).mpr ⟨h, ⟨emptyPlan, rfl⟩⟩)
  · refine ⟨fun _ => .error "refuse all", fun h => ?_⟩
    exact replayPlan_always_error_fails
      ((replayPlan_meets_iff _).mpr ⟨(fun _ _ he => by cases he), h⟩)

theorem replayPlan_o4 : O4 replayPlanRecord :=
  o4_function _ rfl

theorem replayPlan_o5 : O5 replayPlanRecord .widest :=
  o5_widest _

end RegulaSpecification.ReplayPartition
