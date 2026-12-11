module

public import RegulaSpecification.Rule
public import Regula.Rules.RG1005
import all Regula.Rule
import all Regula.Rules.RG1005

@[expose] public section

namespace RegulaSpecification

open Lean (Name)
open LeanIntent

namespace Input

variable (i : Input)

def Admits : Profile → Name → Prop
  | .kernelOnly, _ => False
  | .choiceFree, a => i.Known a ∧ (a = ``propext ∨ a = ``Quot.sound)
  | .standardLogical, a => i.Known a

def InjEqDecl (d : Decl) : Prop :=
  ∃ ctor, d.name = .str ctor "injEq" ∧ d.kind = .theorem ∧
    ∃ c ∈ i.decls, c.name = ctor ∧ c.kind = .constructor

end Input

def Violates1005 (i : Input) (c : Name) : Prop :=
  i.ClaimedName c ∧ ∃ a, i.AxiomOf c a ∧ ¬ i.Admits i.profile a

def rg1005 := ruleRecord "RG1005" Violates1005

theorem admits_known {i : Input} {p : Profile} {a : Name} (h : i.Admits p a) : i.Known a := by
  cases p with
  | kernelOnly => exact absurd h id
  | choiceFree => exact h.1
  | standardLogical => exact h

theorem rg1005_of_known {i : Input} {c a : Name} (hc : i.ClaimedName c) (ha : i.AxiomOf c a)
    (hk : ¬ i.Known a) : Violates1005 i c := by
  exact ⟨hc, a, ha, fun h => hk (admits_known h)⟩

namespace Witnesses

theorem base_t_admitted {a : Name} (ha : base.AxiomOf `Good.t a) : base.Admits base.profile a := by
  have := base_axioms_t ha
  subst this
  exact ⟨base_known_propext, Or.inl rfl⟩

def choice : List Decl :=
  [toolchain ``Classical.choice .axiom, plain `Good.c `Good .theorem [``Classical.choice]]

def w1005 : Witnessed Violates1005 where
  support i := i.decls.map (·.name)
  support_complete _ _ h := by
    obtain ⟨⟨d, hd, hn, -⟩, -⟩ := h
    exact name_mem (P := fun _ => True) ⟨d, hd, hn, trivial⟩
  refused := withDecls choice
    (by simp [base, baseDecls, plain, toolchain, helperDecl, fDecl, choice])
  refused_wf := wf_withDecls _ _
    (uses_resolve (by simp [choice, plain, base, baseDecls, toolchain, helperDecl, fDecl]))
  bad := `Good.c
  bad_violates := by
    refine ⟨⟨plain `Good.c `Good .theorem [``Classical.choice], by simp [withDecls, choice], rfl,
      claimed_withDecls⟩, ``Classical.choice, ⟨?_, ?_⟩, ?_⟩
    · exact .step (plain `Good.c `Good .theorem [``Classical.choice])
        (by simp [withDecls, choice]) rfl (by simp [plain]) (.refl _)
    · exact ⟨toolchain ``Classical.choice .axiom, by simp [withDecls, choice], rfl, rfl⟩
    · rintro ⟨-, h | h⟩ <;> simp at h
  admitted := base
  admitted_wf := wf_base
  fine := `Good.t
  fine_admitted := by
    rintro ⟨-, a, ha, hna⟩
    exact hna (base_t_admitted ha)

theorem rg1005_adequate : O2 rg1005 ∧ O2Run rg1005 ∧ O3 rg1005 ∧ O4 rg1005 ∧
    O5 rg1005 (.rel SameReports) := adequate w1005

theorem rg1005_noisy : ¬ rg1005.Meets w1005.candidates := noisy_fails w1005 t_mem_support

def injEqDecls : List Decl :=
  [toolchain ``propext .axiom,
   toolchain ``Quot.sound .axiom,
   toolchain ``Classical.choice .axiom,
   plain `Good.badAx `Good .axiom [],
   plain `Good.Ratio.mk `Good .constructor [],
   plain `Good.Ratio.mk.injEq `Good .theorem [`Good.Ratio.mk, ``propext],
   plain `Good.t `Good .theorem [``propext],
   plain `Good.notCtor.injEq `Good .theorem [``propext],
   plain `Good.QuotCtor.mk `Good .constructor [],
   plain `Good.QuotCtor.mk.injEq `Good .theorem [`Good.QuotCtor.mk, ``Quot.sound],
   plain `Good.ChoiceCtor.mk `Good .constructor [],
   plain `Good.ChoiceCtor.mk.injEq `Good .theorem [`Good.ChoiceCtor.mk, ``propext, ``Classical.choice],
   plain `Good.BadCtor.mk `Good .constructor [],
   plain `Good.BadCtor.mk.injEq `Good .theorem [`Good.BadCtor.mk, ``propext, `Good.badAx]]

def kernelInjEq : Input where
  profile := .kernelOnly
  modules := [`Good]
  moduleFiles := [`Good]
  claimedConstants := []
  csimps := []
  decls := injEqDecls
  unique := by simp [injEqDecls, plain, toolchain]

theorem wf_kernelInjEq : kernelInjEq.WellFormed := by
  refine ⟨?_, by simp [kernelInjEq]⟩
  intro d hd
  suffices h : ∀ u ∈ d.uses, u ∈ injEqDecls.map (·.name) by
    intro u hu
    obtain ⟨d', hd', hn⟩ := List.mem_map.mp (h u hu)
    exact ⟨d', hd', hn⟩
  simp only [kernelInjEq, injEqDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [injEqDecls, plain, toolchain]

def choiceFreeInjEqDecls : List Decl :=
  [toolchain ``propext .axiom,
   plain `Good.Ratio.mk `Good .constructor [],
   plain `Good.Ratio.mk.injEq `Good .theorem [`Good.Ratio.mk, ``propext]]

def choiceFreeInjEq : Input where
  profile := .choiceFree
  modules := [`Good]
  moduleFiles := [`Good]
  claimedConstants := []
  csimps := []
  decls := choiceFreeInjEqDecls
  unique := by simp [choiceFreeInjEqDecls, plain, toolchain]

theorem wf_choiceFreeInjEq : choiceFreeInjEq.WellFormed := by
  refine ⟨?_, by simp [choiceFreeInjEq]⟩
  intro d hd
  suffices h : ∀ u ∈ d.uses, u ∈ choiceFreeInjEqDecls.map (·.name) by
    intro u hu
    obtain ⟨d', hd', hn⟩ := List.mem_map.mp (h u hu)
    exact ⟨d', hd', hn⟩
  simp only [choiceFreeInjEq, choiceFreeInjEqDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> simp [choiceFreeInjEqDecls, plain, toolchain]

theorem reaches_leaf {i : Input} {c e : Name} (h : i.Reaches c e)
    (hleaf : ∀ d ∈ i.decls, d.name = c → d.uses = []) : e = c := by
  cases h with
  | refl => rfl
  | step d hd hn hu _ =>
    rw [hleaf d hd hn] at hu
    cases hu

theorem reaches_oneStep {i : Input} {d : Decl} (hd : d ∈ i.decls)
    (hleaf : ∀ u ∈ d.uses, ∀ d' ∈ i.decls, d'.name = u → d'.uses = [])
    {e : Name} (hr : i.Reaches d.name e) : e = d.name ∨ e ∈ d.uses := by
  cases hr with
  | refl => exact .inl rfl
  | step d₁ hd₁ hn₁ hu₁ hr' =>
    have heq : d₁ = d := eq_of_name hd₁ hd hn₁
    subst heq
    exact .inr ((reaches_leaf hr' (hleaf _ hu₁)).symm ▸ hu₁)

theorem kernelInjEq_leaf {d : Decl} (hd : d ∈ kernelInjEq.decls)
    (hn : d.name ∈ [``propext, ``Quot.sound, ``Classical.choice, `Good.badAx,
      `Good.Ratio.mk, `Good.QuotCtor.mk, `Good.ChoiceCtor.mk, `Good.BadCtor.mk]) :
    d.uses = [] := by
  simp only [kernelInjEq, injEqDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [plain, toolchain] at hn ⊢

theorem kernelInjEq_axiom_name {a : Name} (ha : kernelInjEq.IsAxiom a) :
    a = ``propext ∨ a = ``Quot.sound ∨ a = ``Classical.choice ∨ a = `Good.badAx := by
  obtain ⟨d, hd, rfl, hk⟩ := ha
  simp only [kernelInjEq, injEqDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [plain, toolchain] at hk ⊢

theorem kernelInjEq_known_propext : kernelInjEq.Known ``propext :=
  ⟨by simp [logicalAxioms], toolchain ``propext .axiom, by simp [kernelInjEq, injEqDecls], rfl, rfl⟩

theorem kernelInjEq_known_quot : kernelInjEq.Known ``Quot.sound :=
  ⟨by simp [logicalAxioms], toolchain ``Quot.sound .axiom, by simp [kernelInjEq, injEqDecls], rfl, rfl⟩

theorem kernelInjEq_known_choice : kernelInjEq.Known ``Classical.choice :=
  ⟨by simp [logicalAxioms], toolchain ``Classical.choice .axiom, by simp [kernelInjEq, injEqDecls], rfl, rfl⟩

theorem kernelInjEq_not_known_badAx : ¬ kernelInjEq.Known `Good.badAx :=
  not_known_of_not_logical (by simp [logicalAxioms])

theorem choiceFreeInjEq_admits_ratio_injEq : ¬ Violates1005 choiceFreeInjEq `Good.Ratio.mk.injEq := by
  rintro ⟨-, a, ⟨-, ha⟩, hna⟩
  have hax : a = ``propext := by
    obtain ⟨d', hd', rfl, hk⟩ := ha
    simp only [choiceFreeInjEq, choiceFreeInjEqDecls, List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl | rfl <;> simp [plain, toolchain] at hk ⊢
  subst hax
  exact hna ⟨⟨by simp [logicalAxioms], toolchain ``propext .axiom,
    by simp [choiceFreeInjEq, choiceFreeInjEqDecls], rfl, rfl⟩, .inl rfl⟩

end Witnesses

namespace Link

variable {i : Regula.Closed.Input} (t : Regula.Closed.Tables i)

theorem admits_iff (p : Regula.Closed.Profile) (a : Name) :
    t.admits p a = true ↔ (toSpec i).Admits (profile p) a := by
  cases p with
  | kernelOnly => simp [Regula.Closed.Tables.admits, profile, Input.Admits]
  | choiceFree =>
    simp only [Regula.Closed.Tables.admits, profile, Input.Admits, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, known_iff t]
  | standardLogical =>
    simp only [Regula.Closed.Tables.admits, profile, Input.Admits, known_iff t]

theorem kindThm_iff (b : Regula.Closed.Decl) :
    b.kind = .theorem ↔ (decl b).kind = .theorem := by
  cases hd : b.kind <;> simp [decl, constKind, hd]

theorem kindCtor_iff (b : Regula.Closed.Decl) :
    b.kind = .constructor ↔ (decl b).kind = .constructor := by
  cases hd : b.kind <;> simp [decl, constKind, hd]

theorem isInjEqDecl_iff (d : Regula.Closed.Decl) :
    Regula.Rules.RG1005.isInjEqDecl t d = true ↔ (toSpec i).InjEqDecl (decl d) := by
  unfold Regula.Rules.RG1005.isInjEqDecl Input.InjEqDecl
  cases hn : d.name with
  | anonymous =>
    simp [decl, hn]
  | num _ _ =>
    simp [decl, hn]
  | str ctor s =>
    by_cases hs : s = "injEq"
    · subst hs
      simp only [Bool.and_eq_true, beq_iff_eq, any_index_iff t, decl, hn, Name.str.injEq,
        and_true, exists_eq_left', kindThm_iff]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨c, hc, hcn, hck⟩
        exact ⟨decl c, mem_decls.mpr ⟨c, hc, rfl⟩, hcn, (kindCtor_iff c).mp hck⟩
      · rintro ⟨x, hx, hxn, hxk⟩
        obtain ⟨c, hc, rfl⟩ := mem_decls.mp hx
        exact ⟨c, hc, hxn, (kindCtor_iff c).mpr hxk⟩
    · simp [decl, hn, hs]

theorem guidance_ne_of_head {g₁ g₂ : Regula.Closed.Guidance}
    (h : g₁.text.toList.head? ≠ g₂.text.toList.head?) : g₁ ≠ g₂ :=
  fun he => h (congrArg (fun g => g.text.toList.head?) he)

theorem profileGuidance_injEq_iff (d : Regula.Closed.Decl) (excess : List Name) :
    Regula.Rules.RG1005.profileGuidance t d excess =
        Regula.Rules.RG1005.kernelOnlyInjEqGuidance ↔
      (toSpec i).profile = .kernelOnly ∧
      (toSpec i).InjEqDecl (decl d) ∧
      ``propext ∈ excess ∧
      ∀ a ∈ excess, (toSpec i).Admits .choiceFree a := by
  have hne1 : Regula.Rules.RG1005.kernelOnlyChoiceFreeGuidance ≠
      Regula.Rules.RG1005.kernelOnlyInjEqGuidance :=
    guidance_ne_of_head (by
      simp [Regula.Rules.RG1005.kernelOnlyChoiceFreeGuidance,
        Regula.Rules.RG1005.kernelOnlyInjEqGuidance])
  have hne2 : Regula.Rules.RG1005.kernelOnlyChoiceGuidance ≠
      Regula.Rules.RG1005.kernelOnlyInjEqGuidance :=
    guidance_ne_of_head (by
      simp [Regula.Rules.RG1005.kernelOnlyChoiceGuidance,
        Regula.Rules.RG1005.kernelOnlyInjEqGuidance])
  have hne3 : Regula.Rules.RG1005.choiceFreeGuidance ≠
      Regula.Rules.RG1005.kernelOnlyInjEqGuidance :=
    guidance_ne_of_head (by
      simp [Regula.Rules.RG1005.choiceFreeGuidance,
        Regula.Rules.RG1005.kernelOnlyInjEqGuidance])
  have hne4 : Regula.Rules.RG1005.unprofiledGuidance ≠
      Regula.Rules.RG1005.kernelOnlyInjEqGuidance :=
    guidance_ne_of_head (by
      simp [Regula.Rules.RG1005.unprofiledGuidance,
        Regula.Rules.RG1005.kernelOnlyInjEqGuidance])
  unfold Regula.Rules.RG1005.profileGuidance
  cases hp : i.profile with
  | kernelOnly =>
    have hspec : (toSpec i).profile = .kernelOnly := by simp [toSpec, toSpecDraft, profile, hp]
    simp only
    by_cases hcf : excess.all (t.admits .choiceFree) = true
    · have hcfSpec : ∀ a ∈ excess, (toSpec i).Admits .choiceFree a := fun a ha =>
        (admits_iff t .choiceFree a).mp (List.all_eq_true.mp hcf a ha)
      by_cases hie : Regula.Rules.RG1005.isInjEqDecl t d = true ∧ excess.contains ``propext = true
      · simp only [hcf, ↓reduceIte, hie.1, hie.2, Bool.and_self, true_iff]
        exact ⟨hspec, (isInjEqDecl_iff t d).mp hie.1, List.contains_iff_mem.mp hie.2, hcfSpec⟩
      · have hcond : (Regula.Rules.RG1005.isInjEqDecl t d && excess.contains ``propext) = false := by
          cases h1 : Regula.Rules.RG1005.isInjEqDecl t d <;> cases h2 : excess.contains ``propext <;>
            simp_all
        simp only [hcf, ↓reduceIte, hcond, Bool.false_eq_true, hne1, false_iff, not_and]
        intro _ hinj hmem _
        exact hie ⟨(isInjEqDecl_iff t d).mpr hinj, List.contains_iff_mem.mpr hmem⟩
    · have hcfFalse : excess.all (t.admits .choiceFree) = false := Bool.eq_false_iff.mpr hcf
      simp only [hcfFalse, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        split at h
        · exact absurd h hne2
        · exact absurd h hne4
      · rintro ⟨-, -, -, hall⟩
        exact absurd (List.all_eq_true.mpr fun a ha => (admits_iff t .choiceFree a).mpr (hall a ha)) hcf
  | choiceFree =>
    have hspec : (toSpec i).profile ≠ .kernelOnly := by simp [toSpec, toSpecDraft, profile, hp]
    simp only
    constructor
    · intro h
      split at h
      · exact absurd h hne3
      · exact absurd h hne4
    · rintro ⟨h, -⟩
      exact absurd h hspec
  | standardLogical =>
    have hspec : (toSpec i).profile ≠ .kernelOnly := by simp [toSpec, toSpecDraft, profile, hp]
    simp only
    exact ⟨fun h => absurd h hne4, fun ⟨h, _⟩ => absurd h hspec⟩

theorem rg1005_exact (s : Name) :
    s ∈ (Regula.Rules.RG1005.check t).map (·.subject.name) ↔ Violates1005 (toSpec i) s := by
  unfold Regula.Rules.RG1005.check
  dsimp only
  rw [mem_report (sub := (·.name)) (fun _ => rfl)]
  constructor
  · rintro ⟨d, hd, hc, rfl⟩
    obtain ⟨hd, hm⟩ := (mem_claimed t).mp hd
    obtain ⟨a, hax, hf⟩ := filter_nonempty.mp hc
    refine ⟨⟨decl d, mem_decls.mpr ⟨d, hd, rfl⟩, rfl, hm⟩, a,
      (axiomSet_iff t _ _).mp hax, fun hk => ?_⟩
    have ha : t.admits i.profile a = true := (admits_iff t i.profile a).mpr hk
    simp [ha] at hf
  · rintro ⟨hc, a, ha, hn⟩
    obtain ⟨d, hd, rfl, hm⟩ := claimedName_of_mem hc
    refine ⟨d, (mem_claimed t).mpr ⟨hd, hm⟩, ?_, rfl⟩
    refine filter_nonempty.mpr ⟨a, (axiomSet_iff t _ _).mpr ha, ?_⟩
    cases hb : t.admits i.profile a with
    | false => rfl
    | true => exact absurd ((admits_iff t i.profile a).mp hb) hn

theorem rg1005_subject {v : Regula.Closed.Violation} (hv : v ∈ Regula.Rules.RG1005.check t) :
    ∃ d ∈ i.decls, v.subject = .constant d.name d.module := by
  unfold Regula.Rules.RG1005.check at hv
  dsimp only at hv
  obtain ⟨d, hd, -, rfl⟩ := mem_report_violation hv
  exact ⟨d, ((mem_claimed t).mp hd).1, rfl⟩

theorem rg1005_injEq_guidance {v : Regula.Closed.Violation}
    (hv : v ∈ Regula.Rules.RG1005.check t) :
    v.guidance = Regula.Rules.RG1005.kernelOnlyInjEqGuidance ↔
      (toSpec i).profile = .kernelOnly ∧
      ∃ d ∈ (toSpec i).decls, v.subject = .constant d.name d.module ∧
        (toSpec i).InjEqDecl d ∧
        (toSpec i).AxiomOf d.name ``propext ∧
        ∀ a, (toSpec i).AxiomOf d.name a → (toSpec i).Admits .choiceFree a := by
  unfold Regula.Rules.RG1005.check at hv
  dsimp only at hv
  obtain ⟨d, hd, -, rfl⟩ := mem_report_violation hv
  obtain ⟨hdm, -⟩ := (mem_claimed t).mp hd
  change Regula.Rules.RG1005.profileGuidance t d
      ((t.axiomSet d.name).filter (!t.admits i.profile ·)) =
      Regula.Rules.RG1005.kernelOnlyInjEqGuidance ↔ _
  rw [profileGuidance_injEq_iff t d]
  have hfilt : (toSpec i).profile = .kernelOnly →
      ∀ a, a ∈ (t.axiomSet d.name).filter (!t.admits i.profile ·) ↔ (toSpec i).AxiomOf d.name a := by
    intro hp a
    have hip : i.profile = .kernelOnly := by
      cases h : i.profile <;> simp [toSpec, toSpecDraft, profile, h] at hp ⊢
    simp only [hip, Regula.Closed.Tables.admits, Bool.not_false, List.mem_filter, and_true,
      axiomSet_iff t]
  constructor
  · rintro ⟨hp, hinj, hmem, hall⟩
    refine ⟨hp, decl d, mem_decls.mpr ⟨d, hdm, rfl⟩, rfl, hinj,
      (hfilt hp ``propext).mp hmem, fun a ha => hall a ((hfilt hp a).mpr ha)⟩
  · rintro ⟨hp, d', hd', hsub, hinj, hprop, hall⟩
    have hname : d'.name = (decl d).name := by
      have h : Regula.Closed.Subject.constant d.name d.module = .constant d'.name d'.module := hsub
      exact (Regula.Closed.Subject.constant.inj h).1.symm
    have hdeq : d' = decl d :=
      Witnesses.eq_of_name hd' (mem_decls.mpr ⟨d, hdm, rfl⟩) hname
    subst hdeq
    exact ⟨hp, hinj, (hfilt hp ``propext).mpr hprop,
      fun a ha => hall a ((hfilt hp a).mp ha)⟩

theorem rg1005_kernelOnly_check_guidance {d : Regula.Closed.Decl} (hp : i.profile = .kernelOnly)
    (hd : d ∈ i.decls) (hm : d.module ∈ i.modules)
    (ha : ∃ a, (toSpec i).AxiomOf d.name a) :
    ∃ v ∈ Regula.Rules.RG1005.check t,
      v.subject = .constant d.name d.module ∧
      v.guidance = Regula.Rules.RG1005.profileGuidance t d (t.axiomSet d.name) := by
  have hfilt : (t.axiomSet d.name).filter (!t.admits i.profile ·) = t.axiomSet d.name := by
    simp [hp, Regula.Closed.Tables.admits]
  obtain ⟨a, hax⟩ := ha
  have hne' : (t.axiomSet d.name).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨a, (axiomSet_iff t d.name a).mpr hax⟩
  have hne : (!((t.axiomSet d.name).filter (!t.admits i.profile ·)).isEmpty) = true := by
    rw [hfilt, hne']
    rfl
  refine ⟨Regula.Closed.violation d
      s!"depends on {(t.axiomSet d.name).filter (!t.admits i.profile ·)}, outside the profile"
      (Regula.Rules.RG1005.profileGuidance t d ((t.axiomSet d.name).filter (!t.admits i.profile ·))),
    ?_, rfl, by dsimp [Regula.Closed.violation]; rw [hfilt]⟩
  unfold Regula.Rules.RG1005.check
  dsimp only
  exact List.mem_filterMap.mpr ⟨d, (mem_claimed t).mpr ⟨hd, hm⟩, by simp [hne]⟩

theorem rg1005_kernelOnly_check_choiceFree {d : Regula.Closed.Decl} (hp : i.profile = .kernelOnly)
    (hd : d ∈ i.decls) (hm : d.module ∈ i.modules)
    (ha : ∃ a, (toSpec i).AxiomOf d.name a)
    (hcf : ∀ a, (toSpec i).AxiomOf d.name a → (toSpec i).Admits .choiceFree a)
    (hnot : ¬ ((toSpec i).InjEqDecl (decl d) ∧ (toSpec i).AxiomOf d.name ``propext)) :
    ∃ v ∈ Regula.Rules.RG1005.check t,
      v.subject = .constant d.name d.module ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyChoiceFreeGuidance := by
  obtain ⟨v, hv, hsub, hg⟩ := rg1005_kernelOnly_check_guidance t hp hd hm ha
  refine ⟨v, hv, hsub, ?_⟩
  rw [hg]
  unfold Regula.Rules.RG1005.profileGuidance
  have hall : (t.axiomSet d.name).all (t.admits .choiceFree) = true :=
    List.all_eq_true.mpr fun a hma =>
      (admits_iff t .choiceFree a).mpr (hcf a ((axiomSet_iff t d.name a).mp hma))
  have hcond : (Regula.Rules.RG1005.isInjEqDecl t d && (t.axiomSet d.name).contains ``propext) = false := by
    cases h1 : Regula.Rules.RG1005.isInjEqDecl t d <;> cases h2 : (t.axiomSet d.name).contains ``propext
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨(isInjEqDecl_iff t d).mp h1, (axiomSet_iff t d.name ``propext).mp (List.contains_iff_mem.mp h2)⟩ hnot
  simp only [hp, hall, hcond, ↓reduceIte, Bool.false_eq_true]

theorem rg1005_kernelOnly_check_choice {d : Regula.Closed.Decl} (hp : i.profile = .kernelOnly)
    (hd : d ∈ i.decls) (hm : d.module ∈ i.modules)
    (hch : (toSpec i).AxiomOf d.name ``Classical.choice)
    (hstd : ∀ a, (toSpec i).AxiomOf d.name a → (toSpec i).Admits .standardLogical a) :
    ∃ v ∈ Regula.Rules.RG1005.check t,
      v.subject = .constant d.name d.module ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyChoiceGuidance := by
  obtain ⟨v, hv, hsub, hg⟩ := rg1005_kernelOnly_check_guidance t hp hd hm ⟨``Classical.choice, hch⟩
  refine ⟨v, hv, hsub, ?_⟩
  rw [hg]
  unfold Regula.Rules.RG1005.profileGuidance
  have hncf : (t.axiomSet d.name).all (t.admits .choiceFree) = false := by
    rw [List.all_eq_false]
    refine ⟨``Classical.choice, (axiomSet_iff t d.name ``Classical.choice).mpr hch, ?_⟩
    intro h
    have := (admits_iff t .choiceFree ``Classical.choice).mp h
    rcases this.2 with h1 | h1 <;> simp at h1
  have hall : (t.axiomSet d.name).all (t.admits .standardLogical) = true :=
    List.all_eq_true.mpr fun a hma =>
      (admits_iff t .standardLogical a).mpr (hstd a ((axiomSet_iff t d.name a).mp hma))
  simp [hp, hncf, hall]

theorem rg1005_kernelOnly_check_unprofiled {d : Regula.Closed.Decl} (hp : i.profile = .kernelOnly)
    (hd : d ∈ i.decls) (hm : d.module ∈ i.modules)
    (a : Name) (hax : (toSpec i).AxiomOf d.name a) (hunk : ¬ (toSpec i).Admits .standardLogical a) :
    ∃ v ∈ Regula.Rules.RG1005.check t,
      v.subject = .constant d.name d.module ∧
      v.guidance = Regula.Rules.RG1005.unprofiledGuidance := by
  obtain ⟨v, hv, hsub, hg⟩ := rg1005_kernelOnly_check_guidance t hp hd hm ⟨a, hax⟩
  refine ⟨v, hv, hsub, ?_⟩
  rw [hg]
  unfold Regula.Rules.RG1005.profileGuidance
  have hnstd : (t.axiomSet d.name).all (t.admits .standardLogical) = false := by
    rw [List.all_eq_false]
    refine ⟨a, (axiomSet_iff t d.name a).mpr hax, ?_⟩
    intro h
    exact hunk ((admits_iff t .standardLogical a).mp h)
  have hncf : (t.axiomSet d.name).all (t.admits .choiceFree) = false := by
    rw [List.all_eq_false]
    refine ⟨a, (axiomSet_iff t d.name a).mpr hax, ?_⟩
    intro h
    exact hunk (admits_known ((admits_iff t .choiceFree a).mp h))
  simp [hp, hncf, hnstd]

end Link

def rg1005Proved : Proved :=
  ⟨Regula.Rules.RG1005.rule, Violates1005, Link.rg1005_exact, Witnesses.w1005,
    fun t _ hv => .inl ⟨by decide, Link.rg1005_subject t hv⟩⟩

def rg1005Checker : Checker Input Name := rg1005Proved.checker

theorem rg1005_meets : rg1005.Meets rg1005Checker := rg1005Proved.meets "RG1005"

theorem rg1005_cases :
    Witnesses.w1005.bad ∈ rg1005Checker ⟨Witnesses.w1005.refused, Witnesses.w1005.refused_wf⟩ ∧
      Witnesses.w1005.fine ∉
        rg1005Checker ⟨Witnesses.w1005.admitted, Witnesses.w1005.admitted_wf⟩ :=
  rg1005Proved.cases_hold

theorem rg1005_checker_injEq_guidance :
    let ik := Link.ofAdmitted ⟨Witnesses.kernelInjEq, Witnesses.wf_kernelInjEq⟩
    let tk := ik.tables
    let icf := Link.ofAdmitted ⟨Witnesses.choiceFreeInjEq, Witnesses.wf_choiceFreeInjEq⟩
    (∃ v ∈ Regula.Rules.RG1005.check tk,
      v.subject = .constant `Good.Ratio.mk.injEq `Good ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyInjEqGuidance) ∧
    (∃ v ∈ Regula.Rules.RG1005.check tk,
      v.subject = .constant `Good.t `Good ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyChoiceFreeGuidance) ∧
    (∃ v ∈ Regula.Rules.RG1005.check tk,
      v.subject = .constant `Good.notCtor.injEq `Good ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyChoiceFreeGuidance) ∧
    (∃ v ∈ Regula.Rules.RG1005.check tk,
      v.subject = .constant `Good.QuotCtor.mk.injEq `Good ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyChoiceFreeGuidance) ∧
    (∃ v ∈ Regula.Rules.RG1005.check tk,
      v.subject = .constant `Good.ChoiceCtor.mk.injEq `Good ∧
      v.guidance = Regula.Rules.RG1005.kernelOnlyChoiceGuidance) ∧
    (∃ v ∈ Regula.Rules.RG1005.check tk,
      v.subject = .constant `Good.BadCtor.mk.injEq `Good ∧
      v.guidance = Regula.Rules.RG1005.unprofiledGuidance) ∧
    `Good.Ratio.mk.injEq ∉ (Regula.Rules.RG1005.check icf.tables).map (·.subject.name) := by
  dsimp only
  let ik := Link.ofAdmitted ⟨Witnesses.kernelInjEq, Witnesses.wf_kernelInjEq⟩
  let tk := ik.tables
  let icf := Link.ofAdmitted ⟨Witnesses.choiceFreeInjEq, Witnesses.wf_choiceFreeInjEq⟩
  have hspec : Link.toSpec ik = Witnesses.kernelInjEq := Link.toSpec_ofAdmitted _
  have hp : ik.profile = .kernelOnly := rfl
  have hmemMod : `Good ∈ ik.modules := by simp [ik, Link.ofAdmitted, Link.ofSpec, Witnesses.kernelInjEq]
  have hdecls : ∀ x ∈ Witnesses.kernelInjEq.decls,
      ∃ d ∈ ik.decls, Link.decl d = x := by
    intro x hx
    rw [← hspec] at hx
    exact Link.mem_decls.mp hx
  have haxOf : ∀ (d : Decl), d ∈ Witnesses.kernelInjEq.decls →
      (∀ u ∈ d.uses, u ∈ [``propext, ``Quot.sound, ``Classical.choice, `Good.badAx,
        `Good.Ratio.mk, `Good.QuotCtor.mk, `Good.ChoiceCtor.mk, `Good.BadCtor.mk]) →
      ∀ a, Witnesses.kernelInjEq.AxiomOf d.name a → a = d.name ∨ a ∈ d.uses := by
    intro d hd hu a ⟨hr, _⟩
    exact Witnesses.reaches_oneStep hd (fun u hmu d' hd' hn' =>
      Witnesses.kernelInjEq_leaf hd' (hn' ▸ hu u hmu)) hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hdx⟩ := hdecls
      (Witnesses.plain `Good.Ratio.mk.injEq `Good Kind.theorem [`Good.Ratio.mk, ``propext])
      (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
    have hname : d.name = `Good.Ratio.mk.injEq := congrArg Decl.name hdx
    have hmod : d.module = `Good := congrArg Decl.module hdx
    have hprop : Witnesses.kernelInjEq.AxiomOf `Good.Ratio.mk.injEq ``propext :=
      ⟨.step (Witnesses.plain `Good.Ratio.mk.injEq `Good Kind.theorem [`Good.Ratio.mk, ``propext])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls]) rfl (by simp [Witnesses.plain]) (.refl _),
       ⟨Witnesses.toolchain ``propext Kind.axiom, by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩⟩
    obtain ⟨v, hv, hsub, -⟩ := Link.rg1005_kernelOnly_check_guidance tk hp hd (hmod ▸ hmemMod)
      ⟨``propext, by rw [hspec, hname]; exact hprop⟩
    refine ⟨v, hv, by rw [hsub, hname, hmod], (Link.rg1005_injEq_guidance tk hv).mpr ?_⟩
    rw [hspec]
    refine ⟨rfl, Link.decl d, by rw [← hspec]; exact Link.mem_decls.mpr ⟨d, hd, rfl⟩,
      by rw [hsub]; rfl, ?_, by rw [hdx]; exact hprop, ?_⟩
    · rw [hdx]
      exact ⟨`Good.Ratio.mk, rfl, rfl, Witnesses.plain `Good.Ratio.mk `Good Kind.constructor [],
        by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩
    · intro a ha
      rw [hdx] at ha
      have h1 := haxOf _ (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
        (by intro u hu; simp [Witnesses.plain] at hu; rcases hu with rfl | rfl <;> simp) a ha
      have h2 := Witnesses.kernelInjEq_axiom_name ha.2
      simp only [Witnesses.plain, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · rcases h2 with h | h | h | h <;> simp at h
      · rcases h2 with h | h | h | h <;> simp at h
      · exact ⟨Witnesses.kernelInjEq_known_propext, .inl rfl⟩
  · obtain ⟨d, hd, hdx⟩ := hdecls
      (Witnesses.plain `Good.t `Good Kind.theorem [``propext])
      (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
    have hname : d.name = `Good.t := congrArg Decl.name hdx
    have hmod : d.module = `Good := congrArg Decl.module hdx
    have hprop : Witnesses.kernelInjEq.AxiomOf `Good.t ``propext :=
      ⟨.step (Witnesses.plain `Good.t `Good Kind.theorem [``propext])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls]) rfl (by simp [Witnesses.plain]) (.refl _),
       ⟨Witnesses.toolchain ``propext Kind.axiom, by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩⟩
    obtain ⟨v, hv, hsub, hg⟩ := Link.rg1005_kernelOnly_check_choiceFree tk hp hd (hmod ▸ hmemMod)
      ⟨``propext, by rw [hspec, hname]; exact hprop⟩
      (by
        intro a ha
        rw [hspec, hname] at ha
        have h1 := haxOf (Witnesses.plain `Good.t `Good Kind.theorem [``propext])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
          (by intro u hu; simp [Witnesses.plain] at hu; subst hu; simp) a ha
        have h2 := Witnesses.kernelInjEq_axiom_name ha.2
        simp only [Witnesses.plain, List.mem_cons, List.not_mem_nil, or_false] at h1
        rw [hspec]
        rcases h1 with rfl | rfl
        · rcases h2 with h | h | h | h <;> simp at h
        · exact ⟨Witnesses.kernelInjEq_known_propext, .inl rfl⟩)
      (by
        rintro ⟨⟨ctor, hcn, -⟩, -⟩
        rw [hdx] at hcn
        simp [Witnesses.plain] at hcn)
    exact ⟨v, hv, by rw [hsub, hname, hmod], hg⟩
  · obtain ⟨d, hd, hdx⟩ := hdecls
      (Witnesses.plain `Good.notCtor.injEq `Good Kind.theorem [``propext])
      (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
    have hname : d.name = `Good.notCtor.injEq := congrArg Decl.name hdx
    have hmod : d.module = `Good := congrArg Decl.module hdx
    have hprop : Witnesses.kernelInjEq.AxiomOf `Good.notCtor.injEq ``propext :=
      ⟨.step (Witnesses.plain `Good.notCtor.injEq `Good Kind.theorem [``propext])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls]) rfl (by simp [Witnesses.plain]) (.refl _),
       ⟨Witnesses.toolchain ``propext Kind.axiom, by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩⟩
    obtain ⟨v, hv, hsub, hg⟩ := Link.rg1005_kernelOnly_check_choiceFree tk hp hd (hmod ▸ hmemMod)
      ⟨``propext, by rw [hspec, hname]; exact hprop⟩
      (by
        intro a ha
        rw [hspec, hname] at ha
        have h1 := haxOf (Witnesses.plain `Good.notCtor.injEq `Good Kind.theorem [``propext])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
          (by intro u hu; simp [Witnesses.plain] at hu; subst hu; simp) a ha
        have h2 := Witnesses.kernelInjEq_axiom_name ha.2
        simp only [Witnesses.plain, List.mem_cons, List.not_mem_nil, or_false] at h1
        rw [hspec]
        rcases h1 with rfl | rfl
        · rcases h2 with h | h | h | h <;> simp at h
        · exact ⟨Witnesses.kernelInjEq_known_propext, .inl rfl⟩)
      (by
        rintro ⟨⟨ctor, hcn, -, c, hc, hcn', -⟩, -⟩
        rw [hspec] at hc
        rw [hdx] at hcn
        have hctor : ctor = `Good.notCtor := by
          have := (Name.str.inj hcn).1
          exact this.symm
        subst hctor
        simp only [Witnesses.kernelInjEq, Witnesses.injEqDecls, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Witnesses.plain, Witnesses.toolchain] at hcn')
    exact ⟨v, hv, by rw [hsub, hname, hmod], hg⟩
  · obtain ⟨d, hd, hdx⟩ := hdecls
      (Witnesses.plain `Good.QuotCtor.mk.injEq `Good Kind.theorem [`Good.QuotCtor.mk, ``Quot.sound])
      (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
    have hname : d.name = `Good.QuotCtor.mk.injEq := congrArg Decl.name hdx
    have hmod : d.module = `Good := congrArg Decl.module hdx
    have hquot : Witnesses.kernelInjEq.AxiomOf `Good.QuotCtor.mk.injEq ``Quot.sound :=
      ⟨.step (Witnesses.plain `Good.QuotCtor.mk.injEq `Good Kind.theorem [`Good.QuotCtor.mk, ``Quot.sound])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls]) rfl (by simp [Witnesses.plain]) (.refl _),
       ⟨Witnesses.toolchain ``Quot.sound Kind.axiom, by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩⟩
    obtain ⟨v, hv, hsub, hg⟩ := Link.rg1005_kernelOnly_check_choiceFree tk hp hd (hmod ▸ hmemMod)
      ⟨``Quot.sound, by rw [hspec, hname]; exact hquot⟩
      (by
        intro a ha
        rw [hspec, hname] at ha
        have h1 := haxOf (Witnesses.plain `Good.QuotCtor.mk.injEq `Good Kind.theorem [`Good.QuotCtor.mk, ``Quot.sound])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
          (by intro u hu; simp [Witnesses.plain] at hu; rcases hu with rfl | rfl <;> simp) a ha
        have h2 := Witnesses.kernelInjEq_axiom_name ha.2
        simp only [Witnesses.plain, List.mem_cons, List.not_mem_nil, or_false] at h1
        rw [hspec]
        rcases h1 with rfl | rfl | rfl
        · rcases h2 with h | h | h | h <;> simp at h
        · rcases h2 with h | h | h | h <;> simp at h
        · exact ⟨Witnesses.kernelInjEq_known_quot, .inr rfl⟩)
      (by
        rintro ⟨-, hprop⟩
        rw [hspec, hname] at hprop
        have h1 := haxOf (Witnesses.plain `Good.QuotCtor.mk.injEq `Good Kind.theorem [`Good.QuotCtor.mk, ``Quot.sound])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
          (by intro u hu; simp [Witnesses.plain] at hu; rcases hu with rfl | rfl <;> simp) ``propext hprop
        simp [Witnesses.plain] at h1)
    exact ⟨v, hv, by rw [hsub, hname, hmod], hg⟩
  · obtain ⟨d, hd, hdx⟩ := hdecls
      (Witnesses.plain `Good.ChoiceCtor.mk.injEq `Good Kind.theorem [`Good.ChoiceCtor.mk, ``propext, ``Classical.choice])
      (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
    have hname : d.name = `Good.ChoiceCtor.mk.injEq := congrArg Decl.name hdx
    have hmod : d.module = `Good := congrArg Decl.module hdx
    have hch : Witnesses.kernelInjEq.AxiomOf `Good.ChoiceCtor.mk.injEq ``Classical.choice :=
      ⟨.step (Witnesses.plain `Good.ChoiceCtor.mk.injEq `Good Kind.theorem [`Good.ChoiceCtor.mk, ``propext, ``Classical.choice])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls]) rfl (by simp [Witnesses.plain]) (.refl _),
       ⟨Witnesses.toolchain ``Classical.choice Kind.axiom, by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩⟩
    obtain ⟨v, hv, hsub, hg⟩ := Link.rg1005_kernelOnly_check_choice tk hp hd (hmod ▸ hmemMod)
      (by rw [hspec, hname]; exact hch)
      (by
        intro a ha
        rw [hspec, hname] at ha
        have h1 := haxOf (Witnesses.plain `Good.ChoiceCtor.mk.injEq `Good Kind.theorem [`Good.ChoiceCtor.mk, ``propext, ``Classical.choice])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
          (by intro u hu; simp [Witnesses.plain] at hu; rcases hu with rfl | rfl | rfl <;> simp) a ha
        have h2 := Witnesses.kernelInjEq_axiom_name ha.2
        simp only [Witnesses.plain, List.mem_cons, List.not_mem_nil, or_false] at h1
        rw [hspec]
        rcases h1 with rfl | rfl | rfl | rfl
        · rcases h2 with h | h | h | h <;> simp at h
        · rcases h2 with h | h | h | h <;> simp at h
        · exact Witnesses.kernelInjEq_known_propext
        · exact Witnesses.kernelInjEq_known_choice)
    exact ⟨v, hv, by rw [hsub, hname, hmod], hg⟩
  · obtain ⟨d, hd, hdx⟩ := hdecls
      (Witnesses.plain `Good.BadCtor.mk.injEq `Good Kind.theorem [`Good.BadCtor.mk, ``propext, `Good.badAx])
      (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls])
    have hname : d.name = `Good.BadCtor.mk.injEq := congrArg Decl.name hdx
    have hmod : d.module = `Good := congrArg Decl.module hdx
    have hbad : Witnesses.kernelInjEq.AxiomOf `Good.BadCtor.mk.injEq `Good.badAx :=
      ⟨.step (Witnesses.plain `Good.BadCtor.mk.injEq `Good Kind.theorem [`Good.BadCtor.mk, ``propext, `Good.badAx])
          (by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls]) rfl (by simp [Witnesses.plain]) (.refl _),
       ⟨Witnesses.plain `Good.badAx `Good Kind.axiom [], by simp [Witnesses.kernelInjEq, Witnesses.injEqDecls], rfl, rfl⟩⟩
    obtain ⟨v, hv, hsub, hg⟩ := Link.rg1005_kernelOnly_check_unprofiled tk hp hd (hmod ▸ hmemMod)
      `Good.badAx (by rw [hspec, hname]; exact hbad)
      (by rw [hspec]; exact Witnesses.kernelInjEq_not_known_badAx)
    exact ⟨v, hv, by rw [hsub, hname, hmod], hg⟩
  · intro h
    have hv := (Link.rg1005_exact icf.tables `Good.Ratio.mk.injEq).mp h
    rw [Link.toSpec_ofAdmitted] at hv
    exact Witnesses.choiceFreeInjEq_admits_ratio_injEq hv

end RegulaSpecification
