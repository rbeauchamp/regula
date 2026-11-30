module

public import LeanIntent.Obligations
public import LeanIntent.Progress
public import Regula.ReplayPartition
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

def PlanValid (constants : Std.HashMap Name ConstantInfo) (plan : ReplayPlan) : Prop :=
  plan.order.size = plan.units.size ∧
  (∀ k ci, constants[k]? = some ci → isSafeReplayable ci = true →
    ci.name = k ∧ ∃ i < plan.order.size, ∃ u unit,
      plan.order[i]? = some u ∧ plan.units[u]? = some unit ∧ k ∈ unit.ownedNames) ∧
  (∀ (u₁ u₂ : Nat) (unit₁ unit₂ : ReplayUnit) (k : Name),
    plan.units[u₁]? = some unit₁ → plan.units[u₂]? = some unit₂ →
    k ∈ unit₁.ownedNames → k ∈ unit₂.ownedNames → u₁ = u₂) ∧
  plan.order.toList.Nodup ∧
  (∀ i < plan.order.size, ∀ u unit,
    plan.order[i]? = some u → plan.units[u]? = some unit →
    ∀ d ∈ unit.deps, ∀ ci, constants[d]? = some ci → isSafeReplayable ci = true →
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

theorem buildPlanWithBatchSize_valid {constants : Std.HashMap Name ConstantInfo} {bs : Nat}
    {plan : ReplayPlan} (h : buildPlanWithBatchSize constants bs = .ok plan) :
    PlanValid constants plan := by
  unfold buildPlanWithBatchSize at h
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
      cases hv : validateOrder units.size
          (fun u => ((Array.range units.size).map (unitDeps units owner)).getD u [])
          (kahnWaves units
            (fun u => ((Array.range units.size).map (unitDeps units owner)).getD u [])
            ((List.range units.size).foldl (init := Array.replicate units.size []) fun s u =>
              (((Array.range units.size).map (unitDeps units owner)).getD u []).foldl
                (init := s) fun s' d => s'.setIfInBounds d (u :: s'.getD d []))
            (backReach
              (fun u => ((Array.range units.size).map (unitDeps units owner)).getD u [])
              (((Regula.Closed.Input.kernelNames ++ [`Eq]).filterMap (owner[·]?)).length +
                (((Array.range units.size).map (unitDeps units owner)).map (·.length)).toList.sum)
              {}
              ((Regula.Closed.Input.kernelNames ++ [`Eq]).filterMap (owner[·]?)))) with
      | none => rw [hv] at h; cases h
      | some rank =>
        rw [hv] at h
        cases h
        have hparts := validateOrder_parts hv
        refine ⟨hparts.1, ?_, ?_, validateOrder_nodup hv, ?_, buildBatches_partition units _ bs⟩
        · intro k ci hk hs
          obtain ⟨hname, u, unit, _, hun, hown⟩ := safeCovered_spec hcov hk hs
          have huLt : u < units.size := (Array.getElem?_eq_some_iff.mp hun).1
          obtain ⟨i, hi, hord⟩ := validateOrder_covers hv u huLt
          exact ⟨hname, i, hi, u, unit, hord, hun, hown⟩
        · intro u₁ u₂ unit₁ unit₂ k hu₁ hu₂ hk₁ hk₂
          have ho₁ := ownersUnique_spec huniqOwn hu₁ hk₁
          have ho₂ := ownersUnique_spec huniqOwn hu₂ hk₂
          exact Option.some.inj (ho₁.symm.trans ho₂)
        · intro i hi u unit hord hun d hd ci hci hsafe
          obtain ⟨_, du, dUnit, ho, hdun, hdown⟩ := safeCovered_spec hcov hci hsafe
          have huLt : u < units.size := (Array.getElem?_eq_some_iff.mp hun).1
          have hdepIn : du ∈ ((Array.range units.size).map (unitDeps units owner)).getD u [] := by
            have hget : ((Array.range units.size).map (unitDeps units owner))[u]? =
                some (unitDeps units owner u) := by
              simp [huLt]
            rw [Array.getD_eq_getD_getElem?, hget]
            exact mem_unitDeps hun hd ho
          obtain ⟨j, hj, hordJ⟩ := validateOrder_acyclic_deps hv i hi u hord du hdepIn
          exact ⟨j, hj, du, dUnit, hordJ, hdun, hdown⟩

theorem partition_covers {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (h : buildPlan constants = .ok plan) {k : Name} {ci : ConstantInfo}
    (hk : constants[k]? = some ci) (hs : isSafeReplayable ci = true) :
    ci.name = k ∧ ∃ i < plan.order.size, ∃ u unit,
      plan.order[i]? = some u ∧ plan.units[u]? = some unit ∧ k ∈ unit.ownedNames :=
  (buildPlanWithBatchSize_valid h).2.1 k ci hk hs

theorem partition_unique_pos {constants : Std.HashMap Name ConstantInfo} {plan : ReplayPlan}
    (hval : PlanValid constants plan)
    {i₁ i₂ : Nat} (hi₁ : i₁ < plan.order.size) (hi₂ : i₂ < plan.order.size)
    {u₁ u₂ : Nat} {unit₁ unit₂ : ReplayUnit}
    (hord₁ : plan.order[i₁]? = some u₁) (hord₂ : plan.order[i₂]? = some u₂)
    (hun₁ : plan.units[u₁]? = some unit₁) (hun₂ : plan.units[u₂]? = some unit₂)
    {k : Name} (hk₁ : k ∈ unit₁.ownedNames) (hk₂ : k ∈ unit₂.ownedNames) :
    i₁ = i₂ := by
  have huEq : u₁ = u₂ := hval.2.2.1 u₁ u₂ unit₁ unit₂ k hun₁ hun₂ hk₁ hk₂
  subst huEq
  have hnd := hval.2.2.2.1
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
  (buildPlanWithBatchSize_valid h).2.2.2.2.1 i hi u unit hord hun d hd ci hci hsafe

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
    hval.2.2.2.2.1 i₁ hi₁ u₁ unit₁ hord₁ hun₁ k₂ hdep₁₂ ci₂ hk₂ hs₂
  have hj₂Lt : j₂ < plan.order.size := Nat.lt_trans hj₂ hi₁
  have hEq₂ : j₂ = i₂ :=
    partition_unique_pos hval hj₂Lt hi₂ hordJ₂ hord₂ hunJ₂ hun₂ hownJ₂ hown₂
  obtain ⟨j₁, hj₁, du₁, dUnit₁, hordJ₁, hunJ₁, hownJ₁⟩ :=
    hval.2.2.2.2.1 i₂ hi₂ u₂ unit₂ hord₂ hun₂ k₁ hdep₂₁ ci₁ hk₁ hs₁
  have hj₁Lt : j₁ < plan.order.size := Nat.lt_trans hj₁ hi₂
  have hEq₁ : j₁ = i₁ :=
    partition_unique_pos hval hj₁Lt hi₁ hordJ₁ hord₁ hunJ₁ hun₁ hownJ₁ hown₁
  omega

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

def replayPlanRecord :
    IntentRecord (Std.HashMap Name ConstantInfo → Except String ReplayPlan) where
  shape := .function (Std.HashMap Name ConstantInfo) (fun _ => Except String ReplayPlan)
  dom := []
  props := [
    ⟨"every accepted plan covers all safe non-partial constants uniquely in acyclic dependency order with exact declaration batching",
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
  refine ⟨rfl, ?_, ?_, by simp [emptyPlan], ?_, by simp [emptyPlan]⟩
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
    rfl
  have hcol : collectUnits {} = .ok (#[], {}) := by
    unfold collectUnits
    rw [hsafe]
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
  unfold buildPlan buildPlanWithBatchSize
  rw [hcol]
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
      ConstantInfo.name, ConstantInfo.toConstantVal, qsortSmall]
  let u0 : ReplayUnit :=
    .decl `Sample.A
      (.axiomDecl { name := `Sample.A, levelParams := [], type := .sort .zero, isUnsafe := false })
      (infoDeps sampleAxA)
  have hcol : collectUnits singletonAxMap =
      .ok (#[u0], ({} : Std.HashMap Name Nat).insert `Sample.A 0) := by
    unfold collectUnits
    rw [hsafe]
    simp [bind, Except.bind, pure, Except.pure, sampleAxA, u0, qsortSmall, Array.zipIdx,
      ReplayUnit.ownedNames]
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
  have hnotIn : `Sample.A ∉ (Regula.Closed.Input.kernelNames ++ [`Eq]) := by
    simp [Regula.Closed.Input.kernelNames]
  unfold buildPlan buildPlanWithBatchSize
  rw [hcol]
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
      ConstantInfo.name, ConstantInfo.toConstantVal, qsortSmall]
  have hcol : ∃ e, collectUnits orphanCtorMap = .error e := by
    unfold collectUnits
    rw [hsafe]
    simp [bind, Except.bind, sampleOrphanCtor]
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
      ConstantInfo.name, ConstantInfo.toConstantVal, qsortSmall]
  have hcol : ∃ e, collectUnits orphanRecMap = .error e := by
    unfold collectUnits
    rw [hsafe]
    simp [bind, Except.bind, sampleOrphanRec]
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
  obtain ⟨_, i, hi, _⟩ := h.2.1 `Sample.A sampleAxA (by simp [singletonAxMap])
    (by simp [sampleAxA, isSafeReplayable, ConstantInfo.isUnsafe, ConstantInfo.isPartial])
  simp [emptyPlan] at hi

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
