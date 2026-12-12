module

public import RegulaSpecification.Rule
public import Regula.Rules.RG3010
import all Regula.Allowlist
import all Regula.Input
import all Regula.Rule
import all Regula.Rules.RG3010

@[expose] public section

namespace RegulaSpecification

open Lean (Name)
open LeanIntent

def Violates3010Pair (i : Input) (m imp : Name) : Prop :=
  (i.UnusedDirectImport m imp ∧ ¬ i.Allowlisted3010 m imp) ∨
    (i.Allowlisted3010 m imp ∧ ¬ i.UnusedDirectImport m imp)

def Violates3010 (i : Input) (m : Name) : Prop :=
  ∃ imp, Violates3010Pair i m imp

def rg3010 := ruleRecord "RG3010" Violates3010

namespace Witnesses

def sampleAllowEntry (m imp : Name) (hm : ExactModuleName m) (hi : ExactModuleName imp) : AllowEntry where
  rule := .rg3010
  module := m
  imported := imp
  reason := "Intentional re-export hub."
  moduleExact := hm
  importedExact := hi
  reasonNonBlank := ⟨'I', by decide, by decide⟩

theorem goodExact : ExactModuleName `Good := by
  simp only [ExactModuleName, ExactModuleComponent, ExactModuleChar]
  decide

theorem extraExact : ExactModuleName `Extra := by
  simp only [ExactModuleName, ExactModuleComponent, ExactModuleChar]
  decide

theorem staleExact : ExactModuleName `Stale := by
  simp only [ExactModuleName, ExactModuleComponent, ExactModuleChar]
  decide

def withUnusedImport : Input :=
  { base with unusedImports := [{ module := `Good, imported := `Extra, isExported := false, isMeta := false }] }

def withAllowedUnusedImport : Input :=
  { withUnusedImport with allowlist := [sampleAllowEntry `Good `Extra goodExact extraExact] }

def withStaleAllowEntry : Input :=
  { base with allowlist := [sampleAllowEntry `Good `Stale goodExact staleExact] }

def withUnclaimedStaleAllowEntry : Input :=
  { base with allowlist := [sampleAllowEntry `Stale `Extra staleExact extraExact] }

def w3010 : Witnessed Violates3010 where
  support i := i.modules ++ i.allowlist.map (·.module)
  support_complete i m h := by
    obtain ⟨imp, ⟨hu, _⟩ | ⟨ha, _⟩⟩ := h
    · exact List.mem_append_left _ hu.1
    · obtain ⟨a, hmem, -, rfl, -⟩ := ha
      exact List.mem_append_right _ (List.mem_map_of_mem hmem)
  refused := withUnusedImport
  refused_wf := ⟨fun d hd u hu => wf_base.closed d hd u hu, wf_base.claims⟩
  bad := `Good
  bad_violates := ⟨`Extra, .inl ⟨⟨by simp [withUnusedImport, base, Input.ClaimedModule],
    by simp [withUnusedImport, base, Input.ModuleFile],
    ⟨{ module := `Good, imported := `Extra, isExported := false, isMeta := false },
      by simp [withUnusedImport], rfl, rfl⟩⟩,
    by rintro ⟨a, ha, -⟩; simp [withUnusedImport, base] at ha⟩⟩
  admitted := base
  admitted_wf := wf_base
  fine := `Good
  fine_admitted := by
    rintro ⟨imp, ⟨⟨_, _, u, hu, -⟩, _⟩ | ⟨⟨a, ha, -⟩, _⟩⟩
    · simp [base] at hu
    · simp [base] at ha

theorem rg3010_adequate : O2 rg3010 ∧ O2Run rg3010 ∧ O3 rg3010 ∧ O4 rg3010 ∧
    O5 rg3010 (.rel SameReports) := adequate w3010

theorem rg3010_noisy : ¬ rg3010.Meets w3010.candidates :=
  noisy_fails w3010 (by simp [w3010, base])

theorem rg3010_admits_allowlisted : ∀ m, ¬ Violates3010 withAllowedUnusedImport m := by
  rintro m ⟨imp, ⟨⟨_, _, u, hu, rfl, rfl⟩, hna⟩ | ⟨⟨a, ha, -, rfl, rfl⟩, hnu⟩⟩
  · simp only [withAllowedUnusedImport, withUnusedImport, List.mem_singleton] at hu
    subst hu
    exact hna ⟨sampleAllowEntry `Good `Extra goodExact extraExact, by simp [withAllowedUnusedImport],
      rfl, rfl, rfl⟩
  · simp only [withAllowedUnusedImport, List.mem_singleton] at ha
    subst ha
    exact hnu ⟨by simp [withAllowedUnusedImport, withUnusedImport, base, sampleAllowEntry, Input.ClaimedModule],
      by simp [withAllowedUnusedImport, withUnusedImport, base, sampleAllowEntry, Input.ModuleFile],
      { module := `Good, imported := `Extra, isExported := false, isMeta := false },
      by simp [withAllowedUnusedImport, withUnusedImport], by simp [sampleAllowEntry], by simp [sampleAllowEntry]⟩

theorem rg3010_refuses_stale_allowEntry : Violates3010 withStaleAllowEntry `Good :=
  ⟨`Stale, .inr ⟨⟨sampleAllowEntry `Good `Stale goodExact staleExact,
    by simp [withStaleAllowEntry], rfl, rfl, rfl⟩,
    by rintro ⟨_, _, u, hu, -⟩; simp [withStaleAllowEntry, base] at hu⟩⟩

theorem rg3010_refuses_unclaimed_stale_allowEntry : Violates3010 withUnclaimedStaleAllowEntry `Stale :=
  ⟨`Extra, .inr ⟨⟨sampleAllowEntry `Stale `Extra staleExact extraExact,
    by simp [withUnclaimedStaleAllowEntry], rfl, rfl, rfl⟩,
    by rintro ⟨_, _, u, hu, -⟩; simp [withUnclaimedStaleAllowEntry, base] at hu⟩⟩

end Witnesses

namespace Link

variable {i : Regula.Closed.Input} (t : Regula.Closed.Tables i)

theorem allowlisted3010_iff (m imp : Name) :
    (toSpec i).Allowlisted3010 m imp ↔
      ∃ a ∈ i.allowlist, a.rule = .rg3010 ∧ a.module = m ∧ a.imported = imp := by
  simp only [Input.Allowlisted3010, toSpec, toSpecDraft, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, -, hm, hi⟩
    exact ⟨a, ha, trivial, hm, hi⟩
  · rintro ⟨a, ha, -, hm, hi⟩
    exact ⟨allowEntry a, ⟨a, ha, rfl⟩, trivial, hm, hi⟩

theorem unusedDirectImport_iff (m imp : Name) :
    (toSpec i).UnusedDirectImport m imp ↔
      m ∈ i.modules ∧ m ∈ i.moduleFiles ∧ ∃ u ∈ i.unusedImports, u.module = m ∧ u.imported = imp := by
  simp only [Input.UnusedDirectImport, Input.ClaimedModule, Input.ModuleFile, toSpec, toSpecDraft,
    List.mem_map]
  constructor
  · rintro ⟨hm, hmf, _, ⟨u, hu, rfl⟩, hmod, himp⟩
    exact ⟨hm, hmf, u, hu, hmod, himp⟩
  · rintro ⟨hm, hmf, u, hu, hmod, himp⟩
    exact ⟨hm, hmf, unusedImport u, ⟨u, hu, rfl⟩, hmod, himp⟩

theorem rg3010_attributed (m imp : Name) :
    Regula.Closed.Subject.moduleImport m imp ∈ (Regula.Rules.RG3010.check t).map (·.subject) ↔
      Violates3010Pair (toSpec i) m imp := by
  unfold Regula.Rules.RG3010.check
  simp only [List.map_append, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_eq,
    Regula.Closed.mem_setOf, Regula.Closed.mem_setOfPairs]
  rw [Violates3010Pair, unusedDirectImport_iff, allowlisted3010_iff]
  constructor
  · rintro (⟨v, ⟨u, ⟨hu, hcm, hmf⟩, hfv⟩, hv⟩ | ⟨v, ⟨a, ha, hfv⟩, hv⟩)
    · split at hfv
      · rename_i hna
        simp only [Option.some.injEq] at hfv
        subst hfv
        simp only [Regula.Closed.Subject.moduleImport.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Regula.Closed.mem_setOfPairs] at hna
        refine .inl ⟨⟨hcm, hmf, u, hu, rfl, rfl⟩, ?_⟩
        rintro ⟨a, ha, hrule, hm, hi⟩
        exact hna (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [hrule]⟩, by simp [hm, hi]⟩)
      · cases hfv
    · split at hfv
      · rename_i hcond
        simp only [Option.some.injEq] at hfv
        subst hfv
        simp only [Regula.Closed.Subject.moduleImport.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Regula.Closed.mem_setOfPairs] at hcond
        refine .inr ⟨⟨a, ha, rfl, rfl, rfl⟩, ?_⟩
        rintro ⟨hcm, hmf, u, hu, hm, hi⟩
        exact hcond.2 (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by
          simp only [Bool.and_eq_true, Regula.Closed.mem_setOf, hm, hcm, hmf, and_self]⟩,
          by simp [hm, hi]⟩)
      · cases hfv
  · rintro (⟨⟨hcm, hmf, u, hu, rfl, rfl⟩, hna⟩ | ⟨⟨a, ha, hrule, rfl, rfl⟩, hnu⟩)
    · left
      have hnotmem : (u.module, u.imported) ∉
          ((i.allowlist.filter fun a => a.rule == .rg3010).map fun a => (a.module, a.imported)) := by
        intro hmem
        obtain ⟨a, hfa, hp⟩ := List.mem_map.mp hmem
        obtain ⟨ha, hr⟩ := List.mem_filter.mp hfa
        obtain ⟨hm, hi⟩ := Prod.mk.inj hp
        exact hna ⟨a, ha, beq_iff_eq.mp hr, hm, hi⟩
      have hfalse : (Regula.Closed.setOfPairs
          ((i.allowlist.filter fun a => a.rule == .rg3010).map fun a => (a.module, a.imported))).contains
          (u.module, u.imported) = false := by
        cases hc : (Regula.Closed.setOfPairs
            ((i.allowlist.filter fun a => a.rule == .rg3010).map fun a => (a.module, a.imported))).contains
            (u.module, u.imported) with
        | false => rfl
        | true => exact absurd ((Regula.Closed.mem_setOfPairs _ _).mp hc) hnotmem
      refine ⟨{
          subject := .moduleImport u.module u.imported
          detail := s!"unused direct import ({Regula.Closed.formatDirectImport u.imported u.isExported u.isMeta})"
          guidance := Regula.Rules.RG3010.unusedFixGuidance
        }, ⟨u, ⟨hu, hcm, hmf⟩, ?_⟩, rfl⟩
      simp only [hfalse, Bool.not_false, ↓reduceIte]
    · right
      have hnotmem : (a.module, a.imported) ∉
          ((i.unusedImports.filter fun u =>
            (Regula.Closed.setOf i.modules).contains u.module &&
            (Regula.Closed.setOf i.moduleFiles).contains u.module).map fun u => (u.module, u.imported)) := by
        intro hmem
        obtain ⟨u, hfu, hp⟩ := List.mem_map.mp hmem
        obtain ⟨hu, hcf⟩ := List.mem_filter.mp hfu
        simp only [Bool.and_eq_true, Regula.Closed.mem_setOf] at hcf
        obtain ⟨hm, hi⟩ := Prod.mk.inj hp
        exact hnu ⟨hm ▸ hcf.1, hm ▸ hcf.2, u, hu, hm, hi⟩
      have hfalse : (Regula.Closed.setOfPairs
          ((i.unusedImports.filter fun u =>
            (Regula.Closed.setOf i.modules).contains u.module &&
            (Regula.Closed.setOf i.moduleFiles).contains u.module).map fun u => (u.module, u.imported))).contains
          (a.module, a.imported) = false := by
        cases hc : (Regula.Closed.setOfPairs
            ((i.unusedImports.filter fun u =>
              (Regula.Closed.setOf i.modules).contains u.module &&
              (Regula.Closed.setOf i.moduleFiles).contains u.module).map fun u => (u.module, u.imported))).contains
            (a.module, a.imported) with
        | false => rfl
        | true => exact absurd ((Regula.Closed.mem_setOfPairs _ _).mp hc) hnotmem
      refine ⟨{
          subject := .moduleImport a.module a.imported
          detail := "stale .regula-allow.json entry (no unused direct import observed)"
          guidance := Regula.Rules.RG3010.staleAllowGuidance
        }, ⟨a, ha, ?_⟩, rfl⟩
      simp only [hrule, beq_self_eq_true, hfalse, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem rg3010_subject {v : Regula.Closed.Violation} (hv : v ∈ Regula.Rules.RG3010.check t) :
    (∃ u ∈ i.unusedImports, u.module ∈ i.modules ∧ u.module ∈ i.moduleFiles ∧
        v.subject = .moduleImport u.module u.imported) ∨
      ∃ a ∈ i.allowlist, a.rule = .rg3010 ∧ v.subject = .moduleImport a.module a.imported := by
  unfold Regula.Rules.RG3010.check at hv
  rcases List.mem_append.mp hv with hu | ha
  · obtain ⟨u, hfu, -, rfl⟩ := mem_report_violation hu
    obtain ⟨hmem, hcond⟩ := List.mem_filter.mp hfu
    simp only [Bool.and_eq_true, Regula.Closed.mem_setOf] at hcond
    exact .inl ⟨u, hmem, hcond.1, hcond.2, rfl⟩
  · obtain ⟨a, hmem, -, rfl⟩ := mem_report_violation ha
    exact .inr ⟨a, hmem, rfl, rfl⟩

theorem rg3010_exact (s : Name) :
    s ∈ (Regula.Rules.RG3010.check t).map (·.subject.name) ↔ Violates3010 (toSpec i) s := by
  constructor
  · intro hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    rcases rg3010_subject t hv with ⟨u, -, -, -, hsub⟩ | ⟨a, -, -, hsub⟩
    · have hm : Regula.Closed.Subject.moduleImport u.module u.imported ∈
          (Regula.Rules.RG3010.check t).map (·.subject) :=
        List.mem_map.mpr ⟨v, hv, hsub⟩
      exact ⟨u.imported, by simpa [hsub, Regula.Closed.Subject.name] using (rg3010_attributed t u.module u.imported).mp hm⟩
    · have hm : Regula.Closed.Subject.moduleImport a.module a.imported ∈
          (Regula.Rules.RG3010.check t).map (·.subject) :=
        List.mem_map.mpr ⟨v, hv, hsub⟩
      exact ⟨a.imported, by simpa [hsub, Regula.Closed.Subject.name] using (rg3010_attributed t a.module a.imported).mp hm⟩
  · rintro ⟨imp, hpair⟩
    have hm := (rg3010_attributed t s imp).mpr hpair
    obtain ⟨v, hv, hsub⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨v, hv, by rw [hsub]; rfl⟩

theorem rg3010_pass_iff :
    Regula.Rules.RG3010.check t = [] ↔
      ∀ m imp, (toSpec i).UnusedDirectImport m imp ↔ (toSpec i).Allowlisted3010 m imp := by
  rw [nil_iff_no_subject]
  constructor
  · intro h m imp
    have hn : ¬ Violates3010 (toSpec i) m := fun hv => h m ((rg3010_exact t m).mpr hv)
    constructor
    · intro hu
      exact Classical.byContradiction fun hna => hn ⟨imp, .inl ⟨hu, hna⟩⟩
    · intro ha
      exact Classical.byContradiction fun hnu => hn ⟨imp, .inr ⟨ha, hnu⟩⟩
  · intro hiff s hs
    obtain ⟨imp, ⟨hu, hna⟩ | ⟨ha, hnu⟩⟩ := (rg3010_exact t s).mp hs
    · exact hna ((hiff s imp).mp hu)
    · exact hnu ((hiff s imp).mpr ha)

end Link

def rg3010Proved : Proved :=
  ⟨Regula.Rules.RG3010.rule, Violates3010, Link.rg3010_exact, Witnesses.w3010,
    fun t _ hv => .inr (.inr (.inr ⟨rfl, Link.rg3010_subject t hv⟩))⟩

def rg3010Checker : Checker Input Name := rg3010Proved.checker

theorem rg3010_meets : rg3010.Meets rg3010Checker := rg3010Proved.meets "RG3010"

theorem rg3010_cases :
    Witnesses.w3010.bad ∈ rg3010Checker ⟨Witnesses.w3010.refused, Witnesses.w3010.refused_wf⟩ ∧
      Witnesses.w3010.fine ∉
        rg3010Checker ⟨Witnesses.w3010.admitted, Witnesses.w3010.admitted_wf⟩ :=
  rg3010Proved.cases_hold

end RegulaSpecification
