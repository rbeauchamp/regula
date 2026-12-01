module

public import Regula.ProgramCheck.EffectScan
public import RegulaSpecification.Rule
import all Regula.ProgramCheck.EffectScan

@[expose] public section

namespace RegulaSpecification.EffectScan

open Lean
open Regula.ProgramCheck.EffectScan

def Own (g : Graph) (n : Name) : Prop := n ∈ g.own.map (·.1)

def Hit (g : Graph) (u : Name) : Prop :=
  u ∈ effectRoots ∨ (¬ Own g u ∧ g.foreign u = true)

inductive Effectful (g : Graph) : Name → Prop where
  | direct {n u} : Own g n → u ∈ g.mentions n → Hit g u → Effectful g n
  | through {n u} : Own g n → u ∈ g.mentions n → Effectful g u → Effectful g n

theorem hit_iff (g : Graph) (u : Name) : g.hit u = true ↔ Hit g u := by
  simp only [Graph.hit, Bool.or_eq_true, List.contains_iff_mem, Hit, Own, Bool.and_eq_true, Bool.not_eq_true',
    Graph.ownNames]
  have hc : (Std.HashSet.ofList (g.own.map (·.1))).contains u = false ↔ u ∉ g.own.map (·.1) := by
    rw [← Bool.not_eq_true, Std.HashSet.contains_ofList]
    simp
  rw [hc]

private theorem mem_mentionFold (n : Name) (u c : Name) :
    ∀ (l : List Name) (init : Std.HashMap Name (List Name)),
      c ∈ (l.foldl (fun m v => m.insert v (n :: m.getD v [])) init).getD u [] ↔
        (u ∈ l ∧ c = n) ∨ c ∈ init.getD u []
  | [], _ => by simp
  | v :: l, init => by
    rw [List.foldl_cons, mem_mentionFold n u c l, Std.HashMap.getD_insert, List.mem_cons]
    by_cases h : v = u
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]; grind only
    · have hb : (v == u) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; grind only

theorem mem_callersFold (g : Graph) (l : List (Name × Name)) (init : Std.HashMap Name (List Name)) (u c : Name) :
    c ∈ (l.foldl (fun m x => (g.mentions x.1).foldl (fun m v => m.insert v (x.1 :: m.getD v [])) m) init).getD u [] ↔
      (∃ x ∈ l, x.1 = c ∧ u ∈ g.mentions x.1) ∨ c ∈ init.getD u [] := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_mentionFold, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | ⟨h, rfl⟩ | h)
      · exact .inl (.inr h)
      · exact .inl (.inl ⟨rfl, h⟩)
      · exact .inr h
    · rintro ((⟨rfl, h⟩ | h) | h)
      · exact .inr (.inl ⟨h, rfl⟩)
      · exact .inl h
      · exact .inr (.inr h)

theorem mem_callers (g : Graph) (u c : Name) :
    c ∈ g.callers.getD u [] ↔ Own g c ∧ u ∈ g.mentions c := by
  unfold Graph.callers
  rw [mem_callersFold]
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, or_false, Own, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl, hu⟩
    exact ⟨⟨x, hx, rfl⟩, hu⟩
  · rintro ⟨⟨x, hx, rfl⟩, hu⟩
    exact ⟨x, hx, rfl, hu⟩

theorem mem_found_iff (g : Graph) (n : Name) :
    (Regula.Closed.reach (g.callers.getD · [])
      ((g.callers.keys.map fun k => (g.callers.getD k []).length).sum) g.seeds).contains n = true ↔ Effectful g n := by
  rw [Regula.Closed.mem_reach g.callers.keys g.seeds ?_ (Nat.le_refl _)]
  · constructor
    · rintro ⟨s, hs, hr⟩
      simp only [Graph.seeds, List.mem_filter, List.any_eq_true] at hs
      obtain ⟨ho, u, hu, hh⟩ := hs
      have hbase : Effectful g s := .direct ho hu ((hit_iff g u).mp hh)
      induction hr with
      | refl => exact hbase
      | step _ hc ih =>
        obtain ⟨hown, hm⟩ := (mem_callers g _ _).mp hc
        exact .through hown hm ih
    · intro h
      induction h with
      | direct ho hu hh =>
        refine ⟨_, ?_, .refl⟩
        simp only [Graph.seeds, List.mem_filter, List.any_eq_true]
        exact ⟨ho, _, hu, (hit_iff g _).mpr hh⟩
      | through ho hu _ ih =>
        obtain ⟨s, hs, hr⟩ := ih
        exact ⟨s, hs, .step hr ((mem_callers g _ _).mpr ⟨ho, hu⟩)⟩
  · intro k hk
    refine Classical.byContradiction fun hno => hk ?_
    have hnot : k ∉ g.callers := by simpa [Std.HashMap.mem_keys] using hno
    simp [Std.HashMap.getD_eq_fallback hnot]

theorem mem_scan_iff (g : Graph) (x : Name × Name) : x ∈ scan g ↔ x ∈ g.own ∧ Effectful g x.1 := by
  simp only [scan, List.mem_filter, mem_found_iff]

theorem judge_ok_iff (found : List (Name × Name)) :
    judge found = .ok () ↔
      (∃ x ∈ found, x.1 = `Regula.Effect.Prog.interpret) ∧ ∀ x ∈ found, allowed x = true := by
  unfold judge
  split
  · rename_i hc
    have hi : (found.any (·.1 == `Regula.Effect.Prog.interpret)) = false := by simpa using hc
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨⟨x, hx, hn⟩, -⟩
    have ht : (found.any (·.1 == `Regula.Effect.Prog.interpret)) = true :=
      List.any_eq_true.mpr ⟨x, hx, by simpa using hn⟩
    rw [hi] at ht
    cases ht
  · rename_i hc
    have hi : (found.any (·.1 == `Regula.Effect.Prog.interpret)) = true := by simpa using hc
    have hex : ∃ x ∈ found, x.1 = `Regula.Effect.Prog.interpret := by
      obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp hi
      exact ⟨x, hx, by simpa using hb⟩
    cases hf : found.filter (!allowed ·) with
    | nil =>
      have hall : ∀ x ∈ found, allowed x = true := by
        intro x hx
        have := List.filter_eq_nil_iff.mp hf x hx
        simpa using this
      exact ⟨fun _ => ⟨hex, hall⟩, fun _ => rfl⟩
    | cons a l =>
      have hmem : a ∈ found.filter (!allowed ·) := by simp [hf]
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
      refine ⟨fun h => (by cases h), ?_⟩
      rintro ⟨-, hall⟩
      exact absurd (hall a h1) (by simpa using h2)

theorem mem_own_iff (env : Environment) (n m : Name) :
    (n, m) ∈ (graphOf env).own ↔ ∃ data, (m, data) ∈ env.header.moduleNames.zip env.header.moduleData ∧
      m.getRoot = `Regula ∧ n ∈ data.constNames := by
  simp only [graphOf, List.mem_flatMap, List.mem_filter, List.mem_map, Array.mem_toList_iff, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m', data⟩, ⟨hz, hroot⟩, n', hn, rfl, rfl⟩
    exact ⟨data, hz, hroot, hn⟩
  · rintro ⟨data, hz, hroot, hn⟩
    exact ⟨(m, data), ⟨hz, hroot⟩, n, hn, rfl, rfl⟩

theorem allowed_iff (x : Name × Name) :
    allowed x = true ↔
      x.2 ∈ [`Regula.Table, `Regula.Workspace, `Regula.LintMain] ∨
        (x.2 = `Regula.Effect ∧ (`Regula.Effect.Prog.interpret).isPrefixOf x.1 = true) := by
  simp [allowed, effectModules]

theorem check_ok_iff (env : Environment) :
    judge (scan (graphOf env)) = .ok () ↔
      (∃ m, (`Regula.Effect.Prog.interpret, m) ∈ (graphOf env).own ∧
        Effectful (graphOf env) `Regula.Effect.Prog.interpret) ∧
      ∀ x ∈ (graphOf env).own, Effectful (graphOf env) x.1 →
        x.2 ∈ [`Regula.Table, `Regula.Workspace, `Regula.LintMain] ∨
          (x.2 = `Regula.Effect ∧ (`Regula.Effect.Prog.interpret).isPrefixOf x.1 = true) := by
  simp only [← allowed_iff]
  rw [judge_ok_iff]
  constructor
  · rintro ⟨⟨x, hx, hn⟩, hall⟩
    obtain ⟨h1, h2⟩ := (mem_scan_iff _ _).mp hx
    obtain ⟨n, m⟩ := x
    obtain rfl : n = _ := hn
    exact ⟨⟨m, h1, h2⟩, fun y hy he => hall y ((mem_scan_iff _ _).mpr ⟨hy, he⟩)⟩
  · rintro ⟨⟨m, h1, h2⟩, hall⟩
    exact ⟨⟨(_, m), (mem_scan_iff _ _).mpr ⟨h1, h2⟩, rfl⟩, fun y hy => by
      obtain ⟨a, b⟩ := (mem_scan_iff _ _).mp hy
      exact hall y a b⟩

end RegulaSpecification.EffectScan
