module

public import Regula.Input
public import RegulaSpecification.RuleRecord
import all Regula.Allowlist

@[expose] public section

namespace RegulaSpecification

open Lean (Name)

namespace Link

def profile : Regula.Closed.Profile → Profile
  | .kernelOnly => .kernelOnly
  | .choiceFree => .choiceFree
  | .standardLogical => .standardLogical

def profile' : Profile → Regula.Closed.Profile
  | .kernelOnly => .kernelOnly
  | .choiceFree => .choiceFree
  | .standardLogical => .standardLogical

def constKind : Regula.Closed.Kind → Kind
  | .axiom => .axiom
  | .definition => .definition
  | .theorem => .theorem
  | .opaque => .opaque
  | .quotient => .quotient
  | .inductive => .inductive
  | .constructor => .constructor
  | .recursor => .recursor

def constKind' : Kind → Regula.Closed.Kind
  | .axiom => .axiom
  | .definition => .definition
  | .theorem => .theorem
  | .opaque => .opaque
  | .quotient => .quotient
  | .inductive => .inductive
  | .constructor => .constructor
  | .recursor => .recursor

def safety : Regula.Closed.Safety → Safety
  | .safe => .safe
  | .unsafe => .unsafe
  | .partial => .partial

def safety' : Safety → Regula.Closed.Safety
  | .safe => .safe
  | .unsafe => .unsafe
  | .partial => .partial

def ctorIdxForm : Regula.Closed.CtorIdxForm → CtorIdxForm
  | .none => .none
  | .defn ind => .defn ind
  | .impl ind => .impl ind

def ctorIdxForm' : CtorIdxForm → Regula.Closed.CtorIdxForm
  | .none => .none
  | .defn ind => .defn ind
  | .impl ind => .impl ind

def decl (d : Regula.Closed.Decl) : Decl where
  name := d.name
  module := d.module
  kind := constKind d.kind
  safety := safety d.safety
  uses := d.uses
  valueUses := d.valueUses
  implementedBy := d.implementedBy
  isExtern := d.isExtern
  initFn := d.initFn
  inToolchain := d.inToolchain
  ctorIdxForm := ctorIdxForm d.ctorIdxForm

def decl' (d : Decl) : Regula.Closed.Decl where
  name := d.name
  module := d.module
  kind := constKind' d.kind
  safety := safety' d.safety
  uses := d.uses
  valueUses := d.valueUses
  implementedBy := d.implementedBy
  isExtern := d.isExtern
  initFn := d.initFn
  inToolchain := d.inToolchain
  ctorIdxForm := ctorIdxForm' d.ctorIdxForm

def csimp (e : Regula.Closed.CSimpEntry) : CSimpEntry where
  module := e.module
  thm := e.thm

def csimp' (e : CSimpEntry) : Regula.Closed.CSimpEntry where
  module := e.module
  thm := e.thm

def tier2Rule : Regula.Closed.Tier2Rule → Tier2Rule
  | .rg3010 => .rg3010

def tier2Rule' : Tier2Rule → Regula.Closed.Tier2Rule
  | .rg3010 => .rg3010

def unusedImport (u : Regula.Closed.UnusedImport) : UnusedImport where
  module := u.module
  imported := u.imported
  isExported := u.isExported
  isMeta := u.isMeta

def unusedImport' (u : UnusedImport) : Regula.Closed.UnusedImport where
  module := u.module
  imported := u.imported
  isExported := u.isExported
  isMeta := u.isMeta

theorem exactModuleChar_iff (c : Char) :
    Regula.Closed.exactModuleChar c = true ↔ ExactModuleChar c := by
  unfold Regula.Closed.exactModuleChar ExactModuleChar
  simp [Bool.or_eq_true, or_assoc]

theorem exactModuleComponent_iff (s : String) :
    Regula.Closed.exactModuleComponent s = true ↔ ExactModuleComponent s := by
  unfold Regula.Closed.exactModuleComponent ExactModuleComponent
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, exactModuleChar_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hs => by simp [hs] at h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hs : s.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp hs) h1

theorem exactModuleName_iff : ∀ n : Name, Regula.Closed.exactModuleName n = true ↔ ExactModuleName n
  | .anonymous => by simp [Regula.Closed.exactModuleName, ExactModuleName]
  | .num _ _ => by simp [Regula.Closed.exactModuleName, ExactModuleName]
  | .str .anonymous s => by
    simp [Regula.Closed.exactModuleName, ExactModuleName, exactModuleComponent_iff]
  | .str (.str q t) s => by
    simp [Regula.Closed.exactModuleName, ExactModuleName, exactModuleName_iff (.str q t),
      exactModuleComponent_iff]
  | .str (.num _ _) _ => by simp [Regula.Closed.exactModuleName, ExactModuleName]

theorem isNonBlank_iff (s : String) :
    Regula.Closed.isNonBlank s = true ↔ NonBlankReason s := by
  unfold Regula.Closed.isNonBlank NonBlankReason
  simp [List.any_eq_true]

def allowEntry (a : Regula.Closed.AllowEntry) : AllowEntry where
  rule := tier2Rule a.rule
  module := a.module
  imported := a.imported
  reason := a.reason
  moduleExact := (exactModuleName_iff a.module).mp a.moduleExact
  importedExact := (exactModuleName_iff a.imported).mp a.importedExact
  reasonNonBlank := (isNonBlank_iff a.reason).mp a.reasonNonBlank

def allowEntry' (a : AllowEntry) : Regula.Closed.AllowEntry where
  rule := tier2Rule' a.rule
  module := a.module
  imported := a.imported
  reason := a.reason
  moduleExact := (exactModuleName_iff a.module).mpr a.moduleExact
  importedExact := (exactModuleName_iff a.imported).mpr a.importedExact
  reasonNonBlank := (isNonBlank_iff a.reason).mpr a.reasonNonBlank

def toSpecDraft (d : Regula.Closed.Draft) : Input where
  profile := profile d.profile
  modules := d.modules
  moduleFiles := d.moduleFiles
  claimedConstants := d.claimedConstants
  csimps := d.csimps.map csimp
  unusedImports := d.unusedImports.map unusedImport
  allowlist := d.allowlist.map allowEntry
  decls := d.decls.map decl
  unique := by
    have h := d.unique
    simpa [decl, Function.comp_def] using h

def toSpec (i : Regula.Closed.Input) : Input := toSpecDraft i.toDraft

def ofSpec (s : Input) : Regula.Closed.Draft where
  profile := profile' s.profile
  modules := s.modules
  moduleFiles := s.moduleFiles
  claimedConstants := s.claimedConstants
  csimps := s.csimps.map csimp'
  unusedImports := s.unusedImports.map unusedImport'
  allowlist := s.allowlist.map allowEntry'
  decls := s.decls.map decl'
  unique := by
    have h := s.unique
    simpa [decl', Function.comp_def] using h

def ofAdmitted (s : Admitted Input) : Regula.Closed.Input where
  toDraft := ofSpec s.1
  closed := by
    intro d hd u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨e, he, hn⟩ := s.2.closed x hx u hu
    exact ⟨decl' e, List.mem_map.mpr ⟨e, he, rfl⟩, hn⟩
  claims := s.2.claims

theorem profile_surj (p : Profile) : profile (profile' p) = p := by cases p <;> rfl

theorem decl_decl' (d : Decl) : decl (decl' d) = d := by
  rcases d with ⟨_, _, k, s, _, _, _, _, _, _, cf⟩
  cases k <;> cases s <;> cases cf <;> rfl

theorem csimp_csimp' (e : CSimpEntry) : csimp (csimp' e) = e := by
  cases e
  rfl

theorem unusedImport_unusedImport' (u : UnusedImport) : unusedImport (unusedImport' u) = u := by
  cases u
  rfl

theorem allowEntry_allowEntry' (a : AllowEntry) : allowEntry (allowEntry' a) = a := by
  cases a with
  | mk r m imp rsn hm hi hr =>
    cases r
    rfl

theorem toSpecDraft_ofSpec (s : Input) : toSpecDraft (ofSpec s) = s := by
  rcases s with ⟨p, m, mf, cc, cs, ui, al, ds, u⟩
  simp only [toSpecDraft, ofSpec, profile_surj, List.map_map, Function.comp_def, decl_decl',
    csimp_csimp', unusedImport_unusedImport', allowEntry_allowEntry', List.map_id']

theorem toSpec_ofAdmitted (s : Admitted Input) : toSpec (ofAdmitted s) = s.1 :=
  toSpecDraft_ofSpec s.1

theorem mem_declsDraft {d : Regula.Closed.Draft} {x : Decl} :
    x ∈ (toSpecDraft d).decls ↔ ∃ e ∈ d.decls, decl e = x := by simp [toSpecDraft]

theorem mem_decls {i : Regula.Closed.Input} {x : Decl} :
    x ∈ (toSpec i).decls ↔ ∃ d ∈ i.decls, decl d = x := mem_declsDraft

theorem wf_toSpecDraft_iff (d : Regula.Closed.Draft) :
    (toSpecDraft d).WellFormed ↔
      (∀ x ∈ d.decls, ∀ u ∈ x.uses, ∃ e ∈ d.decls, e.name = u) ∧ d.modules ≠ [] := by
  constructor
  · intro h
    refine ⟨fun x hx u hu => ?_, h.claims⟩
    obtain ⟨y, hy, hn⟩ := h.closed (decl x) (mem_declsDraft.mpr ⟨x, hx, rfl⟩) u hu
    obtain ⟨e, he, rfl⟩ := mem_declsDraft.mp hy
    exact ⟨e, he, hn⟩
  · rintro ⟨hc, hm⟩
    refine ⟨fun x hx u hu => ?_, hm⟩
    obtain ⟨y, hy, rfl⟩ := mem_declsDraft.mp hx
    obtain ⟨e, he, hn⟩ := hc y hy u hu
    exact ⟨decl e, mem_declsDraft.mpr ⟨e, he, rfl⟩, hn⟩

theorem wf_toSpec (i : Regula.Closed.Input) : (toSpec i).WellFormed :=
  (wf_toSpecDraft_iff i.toDraft).mpr ⟨i.closed, i.claims⟩

end Link

end RegulaSpecification
