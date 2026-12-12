module

@[expose] public section

namespace RegulaSpecification

open Lean (Name)

inductive Kind where
  | «axiom»
  | «definition»
  | «theorem»
  | «opaque»
  | quotient
  | «inductive»
  | constructor
  | recursor
  deriving DecidableEq, Repr

inductive Safety where
  | safe
  | «unsafe»
  | «partial»
  deriving DecidableEq, Repr

inductive CtorIdxForm where
  | none
  | defn (ind : Name)
  | impl (ind : Name)
  deriving DecidableEq, Repr

structure Decl where
  name : Name
  module : Name
  kind : Kind
  safety : Safety
  uses : List Name
  valueUses : List Name
  implementedBy : Option Name
  isExtern : Bool
  initFn : Option Name
  inToolchain : Bool
  ctorIdxForm : CtorIdxForm
  deriving DecidableEq, Repr

inductive Profile where
  | kernelOnly
  | choiceFree
  | standardLogical
  deriving DecidableEq, Repr

structure CSimpEntry where
  module : Name
  thm : Name
  deriving DecidableEq, Repr

inductive Tier2Rule where
  | rg3010
  deriving DecidableEq, Repr

structure UnusedImport where
  module : Name
  imported : Name
  isExported : Bool
  isMeta : Bool
  deriving DecidableEq, Repr

def ExactModuleChar (c : Char) : Prop :=
  c.isAlphanum = true ∨ c = '_' ∨ c = '\''

def ExactModuleComponent (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList, ExactModuleChar c

def ExactModuleName : Name → Prop
  | .anonymous => False
  | .num _ _ => False
  | .str .anonymous s => ExactModuleComponent s
  | .str (.str q t) s => ExactModuleName (.str q t) ∧ ExactModuleComponent s
  | .str (.num _ _) _ => False

def NonBlankReason (s : String) : Prop :=
  ∃ c ∈ s.toList, c.isWhitespace = false

structure AllowEntry where
  rule : Tier2Rule
  module : Name
  imported : Name
  reason : String
  moduleExact : ExactModuleName module
  importedExact : ExactModuleName imported
  reasonNonBlank : NonBlankReason reason

structure Input where
  profile : Profile
  modules : List Name
  moduleFiles : List Name
  claimedConstants : List Name
  csimps : List CSimpEntry
  unusedImports : List UnusedImport := []
  allowlist : List AllowEntry := []
  decls : List Decl
  unique : (decls.map (·.name)).Nodup

namespace Input

variable (i : Input)

def ClaimedModule (m : Name) : Prop := m ∈ i.modules

def ModuleFile (m : Name) : Prop := m ∈ i.moduleFiles

def DeclaredInClaimed (c : Name) : Prop := c ∈ i.claimedConstants

def HasCSimp (m thm : Name) : Prop := ⟨m, thm⟩ ∈ i.csimps

def UnusedDirectImport (m imp : Name) : Prop :=
  i.ClaimedModule m ∧ i.ModuleFile m ∧ ∃ u ∈ i.unusedImports, u.module = m ∧ u.imported = imp

def Allowlisted3010 (m imp : Name) : Prop :=
  ∃ a ∈ i.allowlist, a.rule = .rg3010 ∧ a.module = m ∧ a.imported = imp

def ClaimedName (c : Name) : Prop := ∃ d ∈ i.decls, d.name = c ∧ i.ClaimedModule d.module

def Resolves (c : Name) : Prop := ∃ d ∈ i.decls, d.name = c

inductive Reaches : Name → Name → Prop
  | refl (c : Name) : Reaches c c
  | step {c u e : Name} (d : Decl) : d ∈ i.decls → d.name = c → u ∈ d.uses → Reaches u e →
      Reaches c e

def IsAxiom (a : Name) : Prop := ∃ d ∈ i.decls, d.name = a ∧ d.kind = .axiom

def AxiomOf (c a : Name) : Prop := i.Reaches c a ∧ i.IsAxiom a

def CtorIdxPair (ind : Name) (defDecl implDecl : Decl) : Prop :=
  let defName := Name.str ind "ctorIdx"
  let implName := Name.str defName "_impl"
  (∃ g ∈ i.decls, g.name = `getObjTagNat ∧ g.inToolchain = true) ∧
  (∃ indDecl ∈ i.decls, indDecl.name = ind ∧ indDecl.kind = .inductive ∧
    indDecl.safety = .safe ∧ indDecl.module = defDecl.module) ∧
  defDecl.name = defName ∧ defDecl.kind = .definition ∧ defDecl.safety = .safe ∧
  defDecl.ctorIdxForm = .defn ind ∧ defDecl.implementedBy = some implName ∧
  defDecl.isExtern = false ∧ defDecl.initFn = none ∧
  implDecl.name = implName ∧ implDecl.module = defDecl.module ∧
  implDecl.kind = .definition ∧ implDecl.safety = .unsafe ∧
  implDecl.ctorIdxForm = .impl ind ∧ implDecl.implementedBy = none ∧
  implDecl.isExtern = false ∧ implDecl.initFn = none

def CtorIdxDef (d : Decl) : Prop :=
  ∃ ind implDecl, implDecl ∈ i.decls ∧ i.CtorIdxPair ind d implDecl

def CtorIdxImpl (d : Decl) : Prop :=
  ∃ ind defDecl, defDecl ∈ i.decls ∧ i.CtorIdxPair ind defDecl d

structure WellFormed : Prop where
  closed : ∀ d ∈ i.decls, ∀ u ∈ d.uses, i.Resolves u
  claims : i.modules ≠ []

end Input

end RegulaSpecification
