module

public import RegulaSpecification.Proofs.Paths
import all Lean.Environment
import all Regula.Load

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name ConstantInfo ConstantKind)
open System (FilePath)
open Regula.Effect
open RegulaSpecification.Loader

variable {L E : Type}

structure BuildAnswer where
  env : Lean.Environment
  toolchainDir : FilePath
  rootDir : FilePath
  places : List (Name × FilePath)
  allowlist : List Regula.Closed.AllowEntry

def BuildAnswered (t : List (Event L E)) (root : Root L) (projectDir : FilePath)
    (a : BuildAnswer) (roots : List Name) : Prop :=
  AllowlistRead t projectDir a.allowlist ∧
  ∃ modules,
    DefaultModules t root root.defaultTargets modules ∧ roots = modules.map (·.1) ∧
    (⟨.importForRules root.leanPath roots.toArray, .ok a.env⟩ : Event L E) ∈ t ∧
    a.toolchainDir = root.leanLib ∧ a.rootDir = root.rootLib ∧
    a.places.map (·.1) = a.env.header.moduleNames.toList ∧
    ∀ x ∈ a.places, (⟨.findOLean root.leanPath x.1, .ok x.2⟩ : Event L E) ∈ t

def namesOf : ConstantInfo → List Name
  | .axiomInfo v => v.type.getUsedConstants.toList.eraseDups
  | .defnInfo v => (v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList).eraseDups
  | .thmInfo v => (v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList).eraseDups
  | .opaqueInfo v => (v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList).eraseDups
  | .quotInfo v => (v.type.getUsedConstants.toList ++ [`Eq]).eraseDups
  | .ctorInfo v => (v.type.getUsedConstants.toList ++ [v.induct]).eraseDups
  | .recInfo v => (v.type.getUsedConstants.toList ++ v.all).eraseDups
  | .inductInfo v => (v.type.getUsedConstants.toList ++ v.ctors ++ v.all).eraseDups

def valueNamesOf : ConstantInfo → List Name
  | .defnInfo v => v.value.getUsedConstants.toList
  | .thmInfo v => v.value.getUsedConstants.toList
  | .opaqueInfo v => v.value.getUsedConstants.toList
  | .axiomInfo _ | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => []

def SameRead (env : Lean.Environment) (n : Name) (k v : ConstantInfo) : Prop :=
  ConstantKind.ofConstantInfo k = ConstantKind.ofConstantInfo v ∧ k.isUnsafe = v.isUnsafe ∧ k.isPartial = v.isPartial ∧
    namesOf k = namesOf v ∧ valueNamesOf k = valueNamesOf v ∧ ctorIdxShape env n k = ctorIdxShape env n v

namespace BuildAnswer

variable (a : BuildAnswer)

def place? (n : Name) : Option (Name × FilePath) :=
  (a.env.getModuleIdxFor? n).bind fun idx => a.places[idx.toNat]?

def Claimed (m : Name) : Prop :=
  ∃ olean, (m, olean) ∈ a.places ∧ StrictlyBelow a.rootDir olean

def Stated (n : Name) (v : ConstantInfo) : Prop :=
  ∃ data ∈ a.env.header.moduleData, (n, v) ∈ data.constNames.zip data.constants

def Mention (c u : Name) : Prop :=
  ∃ k, a.env.constants.map₁[c]? = some k ∧ (Mentions k u ∨ ∃ v, a.Stated c v ∧ Mentions v u)

def Axiom (n : Name) : Prop :=
  ∃ k, a.env.constants.map₁[n]? = some k ∧ (AxiomInfo k ∨ ∃ v, a.Stated n v ∧ AxiomInfo v)

inductive Reaches : Name → Name → Prop
  | refl (c : Name) : Reaches c c
  | step {c u e : Name} : a.Mention c u → Reaches u e → Reaches c e

def InToolchain (n : Name) : Prop :=
  ∃ x, a.place? n = some x ∧ StrictlyBelow a.toolchainDir x.2

def Admits : Regula.Closed.Profile → Name → Prop
  | .kernelOnly, _ => False
  | .choiceFree, n => (n = ``propext ∨ n = ``Quot.sound) ∧ a.InToolchain n
  | .standardLogical, n => (n = ``propext ∨ n = ``Quot.sound ∨ n = ``Classical.choice) ∧ a.InToolchain n

def Helper (n : Name) (info : ConstantInfo) (m : Name) : Prop :=
  info.isPartial = true ∧ info.isUnsafe = false ∧
    Lean.Compiler.getImplementedBy? a.env n = none ∧ Lean.isExtern a.env n = false ∧
    ∃ b v, n = .str b "_unsafe_rec" ∧ a.env.constants.map₁[b]? = some (.defnInfo v) ∧
      (∀ w, a.Stated b w → ¬ AxiomInfo w) ∧
      (a.place? b).map (·.1) = some m ∧ (ConstantInfo.defnInfo v).isUnsafe = false ∧
      (ConstantInfo.defnInfo v).isPartial = false ∧
      Lean.Compiler.getImplementedBy? a.env b = none ∧ Lean.isExtern a.env b = false

def CtorIdxPair (ind : Name) (defv implv : Lean.DefinitionVal) (m : Name) : Prop :=
  let defName := Name.str ind "ctorIdx"
  let implName := Name.str defName "_impl"
  (∃ k, a.env.constants.map₁[`getObjTagNat]? = some k) ∧ a.InToolchain `getObjTagNat ∧
  (∃ indv, a.env.constants.map₁[ind]? = some (.inductInfo indv) ∧
    (∀ w, a.Stated ind w → ¬ AxiomInfo w) ∧
    (a.place? ind).map (·.1) = some m ∧ (ConstantInfo.inductInfo indv).isUnsafe = false ∧
    (ConstantInfo.inductInfo indv).isPartial = false) ∧
  a.env.constants.map₁[defName]? = some (.defnInfo defv) ∧
  (∀ w, a.Stated defName w → ¬ AxiomInfo w) ∧
  (a.place? defName).map (·.1) = some m ∧
  (ConstantInfo.defnInfo defv).isUnsafe = false ∧
  (ConstantInfo.defnInfo defv).isPartial = false ∧
  ctorIdxShape a.env defName (.defnInfo defv) = .defn ind ∧
  Lean.Compiler.getImplementedBy? a.env defName = some implName ∧
  Lean.isExtern a.env defName = false ∧
  Lean.getInitFnNameFor? a.env defName = none ∧
  a.env.constants.map₁[implName]? = some (.defnInfo implv) ∧
  (∀ w, a.Stated implName w → ¬ AxiomInfo w) ∧
  (a.place? implName).map (·.1) = some m ∧
  (ConstantInfo.defnInfo implv).isUnsafe = true ∧
  ctorIdxShape a.env implName (.defnInfo implv) = .impl ind ∧
  Lean.Compiler.getImplementedBy? a.env implName = none ∧
  Lean.isExtern a.env implName = false ∧
  Lean.getInitFnNameFor? a.env implName = none

def CtorIdxDef (n : Name) (info : ConstantInfo) (m : Name) : Prop :=
  ∃ ind defv implv, n = Name.str ind "ctorIdx" ∧ info = .defnInfo defv ∧
    a.CtorIdxPair ind defv implv m

def CtorIdxImpl (n : Name) (info : ConstantInfo) (m : Name) : Prop :=
  ∃ ind defv implv, n = Name.str (Name.str ind "ctorIdx") "_impl" ∧ info = .defnInfo implv ∧
    a.CtorIdxPair ind defv implv m

def Theorem (n : Name) : Prop :=
  ∃ v, a.env.constants.map₁[n]? = some (.thmInfo v) ∧ ∀ w, a.Stated n w → ¬ AxiomInfo w

def Panic (n : Name) : Prop :=
  n ∈ panicFunctions ∨ (BangNamed n ∧ ¬ a.Theorem n)

def Own (m n : Name) (info : ConstantInfo) : Prop :=
  ∃ (k : Nat) (olean : FilePath) (data : Lean.ModuleData), a.places[k]? = some (m, olean) ∧ StrictlyBelow a.rootDir olean ∧
    a.env.header.moduleData[k]? = some data ∧ (n, info) ∈ data.constNames.zip data.constants

def Shown (m n : Name) (info : ConstantInfo) : Prop :=
  (∃ k x, a.env.constants.map₁[n]? = some k ∧ a.place? n = some x ∧ SameRead a.env n k info ∧
    StrictlyBelow a.rootDir x.2 ∧
    (ModuleUnreplaced a.env m n ∨ ModuleCtorIdxEntryOnly a.env m n info ∨
      Lean.isExtern a.env n = true ∨
      ∃ impl, Lean.Compiler.getImplementedBy? a.env n = some impl ∧
        ∀ ind, ctorIdxShape a.env n k = .defn ind → impl ≠ Name.str n "_impl")) ∧
    ((∃ v, info = .defnInfo v) → ModuleUninitialized a.env m n ∨ ∃ fn, Lean.getInitFnNameFor? a.env n = some fn)

def claimedModules (a : BuildAnswer) : List Name :=
  (a.places.filter fun x => Regula.Load.below a.rootDir x.2).map (·.1)

structure Floor (roots : List Name) (p : Regula.Closed.Profile) : Prop where
  roots : ∀ r ∈ roots, a.Claimed r
  placed : ∀ n info, a.env.constants.map₁[n]? = some info → ∃ x, a.place? n = some x
  closed : ∀ n u, a.Mention n u → ∃ info', a.env.constants.map₁[u]? = some info'
  claims : ∃ m, a.Claimed m
  moduleFiles : ∀ m, a.Claimed m → EnvModuleFile a.env m
  csimps : ∀ m, a.Claimed m → ModuleCSimpIn a.env (fun thm => ∃ cm info, a.Own cm thm info) m
  unusedClean : EnvUnusedClean a.env a.claimedModules a.allowlist
  floor : ∀ n info m, a.env.constants.map₁[n]? = some info → (a.place? n).map (·.1) = some m → a.Claimed m →
    ¬ a.Axiom n ∧
    ((info.isUnsafe = true ∨ info.isPartial = true ∨ ∃ b, n = .str b "_unsafe_rec") →
      a.Helper n info m ∨ a.CtorIdxImpl n info m) ∧
    (∀ l ∈ loopConstructs, ¬ ValueMentions info l) ∧
    ((∃ v, info = .defnInfo v) ∨ (∃ v, info = .opaqueInfo v) → ¬ ValueMentions info ``Lean.Order.fix) ∧
    (∀ e, a.Reaches n e → a.Axiom e → a.Admits p e) ∧
    (Lean.Compiler.getImplementedBy? a.env n = none ∨ a.CtorIdxDef n info m) ∧
    Lean.isExtern a.env n = false ∧
    ((∃ v, info = .defnInfo v) → Lean.getInitFnNameFor? a.env n = none) ∧
    ((∃ v, info = .defnInfo v) ∨ (∃ v, info = .opaqueInfo v) → ∀ u, ValueMentions info u → ¬ a.Panic u)
  unshown : ∀ m n info, a.Own m n info → ¬ a.Shown m n info →
    ModuleUnreplaced a.env m n ∧
    (∃ t, info = .thmInfo t) ∧ info.isUnsafe = false ∧ info.isPartial = false ∧
    (∀ b, n ≠ .str b "_unsafe_rec") ∧ (∀ l ∈ loopConstructs, ¬ ValueMentions info l) ∧
    ∀ u, Mentions info u → (∃ k, a.env.constants.map₁[u]? = some k) ∧ ∀ e, a.Reaches u e → a.Axiom e → a.Admits p e

def ofFacts (f : Regula.Load.Facts) (allow : List Regula.Closed.AllowEntry := []) : BuildAnswer where
  env := f.env
  toolchainDir := f.toolchainDir
  rootDir := f.rootDir
  places := f.modules.toList.map fun m => (m.name, m.olean)
  allowlist := allow

variable (f : Regula.Load.Facts) {allow : List Regula.Closed.AllowEntry}

theorem ofFacts_getElem (k : Nat) :
    (ofFacts f allow).places[k]? = (f.modules[k]?).map fun m => (m.name, m.olean) := by
  simp [ofFacts]

theorem place_ofFacts (n : Name) : (ofFacts f allow).place? n = (f.info? n).map fun m => (m.name, m.olean) := by
  simp only [place?, Regula.Load.Facts.info?, ofFacts_getElem]
  cases h : f.env.getModuleIdxFor? n <;> simp [ofFacts, h]

theorem placeName_ofFacts (n : Name) : ((ofFacts f allow).place? n).map (·.1) = f.moduleOf? n := by
  rw [place_ofFacts]
  simp [Regula.Load.Facts.moduleOf?, Function.comp_def]

theorem claimed_ofFacts (m : Name) : (ofFacts f allow).Claimed m ↔ m ∈ f.claimed := by
  rw [mem_claimed_place]
  simp only [Claimed, ofFacts, List.mem_map, Array.mem_toList_iff, Prod.mk.injEq, below_eq_true_iff]
  constructor
  · rintro ⟨o, ⟨lm, hm, rfl, rfl⟩, hb⟩
    exact ⟨lm, hm, rfl, hb⟩
  · rintro ⟨lm, hm, rfl, hb⟩
    exact ⟨lm.olean, ⟨lm, hm, rfl, rfl⟩, hb⟩

theorem claimedModules_ofFacts : (ofFacts f allow).claimedModules = f.claimed := by
  have key : ∀ (ms : List Regula.Load.LoadedModule),
      (∀ m ∈ ms, m.claimed = Regula.Load.below f.rootDir m.olean) →
      ((ms.map fun m => (m.name, m.olean)).filter fun x => Regula.Load.below f.rootDir x.2).map (·.1) =
        (ms.filter (·.claimed)).map (·.name) := by
    intro ms hms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have hm := hms m (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hms x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.filter_cons, ← hm]
      cases m.claimed <;> simp [hrest]
  exact key f.modules.toList fun m hm =>
    congrArg (·.claimed) (f.placed m (Array.mem_toList_iff.mp hm))

theorem stated_ofFacts (n : Name) (v : ConstantInfo) : (ofFacts f allow).Stated n v ↔ v ∈ f.stated.getD n [] :=
  mem_stated.symm

theorem mention_ofFacts (c u : Name) : (ofFacts f allow).Mention c u ↔ EnvMentions f c u := by
  simp only [Mention, EnvMentions, stated_ofFacts]
  rfl

theorem axiom_ofFacts (n : Name) : (ofFacts f allow).Axiom n ↔ EnvAxiom f n := by
  simp only [Axiom, EnvAxiom, stated_ofFacts]
  rfl

theorem reaches_ofFacts (c e : Name) : (ofFacts f allow).Reaches c e ↔ EnvReaches f c e := by
  constructor
  · intro h
    induction h with
    | refl c => exact .refl c
    | step hm _ ih => exact .step ((mention_ofFacts f _ _).mp hm) ih
  · intro h
    induction h with
    | refl c => exact .refl c
    | step hm _ ih => exact .step ((mention_ofFacts f _ _).mpr hm) ih

theorem inToolchain_ofFacts (n : Name) : (ofFacts f allow).InToolchain n ↔ EnvToolchain f n := by
  rw [toolchain_place]
  simp only [InToolchain, place?, ofFacts_getElem, Option.bind_eq_some_iff, Option.map_eq_some_iff, below_eq_true_iff]
  constructor
  · rintro ⟨x, ⟨idx, hi, lm, hm, rfl⟩, hb⟩
    exact ⟨idx, lm, hi, hm, hb⟩
  · rintro ⟨idx, lm, hi, hm, hb⟩
    exact ⟨(lm.name, lm.olean), ⟨idx, hi, lm, hm, rfl⟩, hb⟩

theorem admits_ofFacts (p : Regula.Closed.Profile) (n : Name) : (ofFacts f allow).Admits p n ↔ EnvAdmits f p n := by
  cases p <;> simp only [Admits, EnvAdmits, inToolchain_ofFacts]

theorem helper_ofFacts (n : Name) (info : ConstantInfo) (m : Name) : (ofFacts f allow).Helper n info m ↔ EnvHelper f n info m := by
  simp only [Helper, EnvHelper, stated_ofFacts, placeName_ofFacts]
  rfl

theorem ctorIdxPair_ofFacts (ind : Name) (defv implv : Lean.DefinitionVal) (m : Name) :
    (ofFacts f allow).CtorIdxPair ind defv implv m ↔ EnvCtorIdxPair f ind defv implv m := by
  simp only [CtorIdxPair, EnvCtorIdxPair, inToolchain_ofFacts, rawToolchain_iff,
    stated_ofFacts, noAxiomStated_iff, placeName_ofFacts, rawModule_iff]
  rfl

theorem ctorIdxDef_ofFacts (n : Name) (info : ConstantInfo) (m : Name) :
    (ofFacts f allow).CtorIdxDef n info m ↔ EnvCtorIdxDef f n info m := by
  simp only [CtorIdxDef, EnvCtorIdxDef, ctorIdxPair_ofFacts]

theorem ctorIdxImpl_ofFacts (n : Name) (info : ConstantInfo) (m : Name) :
    (ofFacts f allow).CtorIdxImpl n info m ↔ EnvCtorIdxImpl f n info m := by
  simp only [CtorIdxImpl, EnvCtorIdxImpl, ctorIdxPair_ofFacts]

theorem panic_ofFacts (n : Name) : (ofFacts f allow).Panic n ↔ EnvPanic f n := by
  simp only [Panic, EnvPanic, Theorem, EnvTheorem, stated_ofFacts]
  rfl

theorem own_ofFacts (m n : Name) (info : ConstantInfo) : (ofFacts f allow).Own m n info ↔ (m, n, info) ∈ f.claimedConstants := by
  rw [mem_claimedConstants]
  simp only [Own, ofFacts_getElem, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k, o, data, ⟨lm, hm, rfl, rfl⟩, hb, hd, hx⟩
    refine ⟨k, lm, data, hm, ?_, rfl, hd, hx⟩
    have hp := f.placed lm (mem_modules_of_getElem hm)
    rw [hp]
    exact (below_eq_true_iff _ _).mpr hb
  · rintro ⟨k, lm, data, hm, hc, rfl, hd, hx⟩
    refine ⟨k, lm.olean, data, ⟨lm, hm, rfl, rfl⟩, ?_, hd, hx⟩
    have hp := f.placed lm (mem_modules_of_getElem hm)
    rw [hp] at hc
    exact (below_eq_true_iff _ _).mp hc

end BuildAnswer

theorem dedup_eq_eraseDups (all : Array Name) : (Regula.Load.dedup all).toList = all.toList.eraseDups := by
  have key : ∀ (l : List Name) (seen : Std.HashSet Name) (out : Array Name) (bs : List Name),
      out.toList = bs.reverse → (∀ x, seen.contains x = true ↔ x ∈ bs) →
      (l.foldl Regula.Load.dedupStep (seen, out)).2.toList = List.eraseDupsBy.loop (· == ·) l bs := by
    intro l
    induction l with
    | nil =>
      intro seen out bs h _
      simpa [List.eraseDupsBy.loop] using h
    | cons a l ih =>
      intro seen out bs h hseen
      have hc : seen.contains a = bs.any (a == ·) := by
        rw [Bool.eq_iff_iff, hseen]
        constructor
        · intro hx
          exact List.any_eq_true.mpr ⟨a, hx, by simp⟩
        · intro hx
          obtain ⟨x, hxm, he⟩ := List.any_eq_true.mp hx
          have hax : a = x := by simpa using he
          subst hax
          exact hxm
      simp only [List.foldl_cons, Regula.Load.dedupStep, hc]
      rw [List.eraseDupsBy.loop]
      cases hb : bs.any (a == ·) with
      | true => simpa using ih seen out bs h hseen
      | false =>
        refine ih (seen.insert a) (out.push a) (a :: bs) (by simp [h]) fun x => ?_
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hseen, List.mem_cons]
        exact ⟨fun h => h.elim (fun h => .inl h.symm) .inr, fun h => h.elim (fun h => .inl h.symm) .inr⟩
  simp only [Regula.Load.dedup, List.eraseDups, List.eraseDupsBy]
  rw [← Array.foldl_toList]
  exact key _ _ _ _ rfl (by simp)

theorem kindOf_eq_iff (k v : ConstantInfo) :
    Regula.Load.kindOf k = Regula.Load.kindOf v ↔ ConstantKind.ofConstantInfo k = ConstantKind.ofConstantInfo v := by
  cases k <;> cases v <;> simp [Regula.Load.kindOf, ConstantKind.ofConstantInfo]

theorem safetyOf_eq_iff (k v : ConstantInfo) :
    Regula.Load.safetyOf k = Regula.Load.safetyOf v ↔ k.isUnsafe = v.isUnsafe ∧ k.isPartial = v.isPartial := by
  have hk := not_unsafe_of_partial k
  have hv := not_unsafe_of_partial v
  simp only [Regula.Load.safetyOf]
  cases h1 : k.isUnsafe <;> cases h2 : k.isPartial <;> cases h3 : v.isUnsafe <;> cases h4 : v.isPartial <;> simp_all

theorem usesOf_toList (k : ConstantInfo) : (Regula.Load.usesOf k).toList = namesOf k := by
  cases k <;> simp [Regula.Load.usesOf, namesOf, dedup_eq_eraseDups]

theorem valueUsesOf_toList (k : ConstantInfo) : (Regula.Load.valueUsesOf k).toList = valueNamesOf k := by
  cases k <;> rfl

theorem readOf_eq_iff (env : Lean.Environment) (n : Name) (k v : ConstantInfo) :
    Regula.Load.readOf env n k = Regula.Load.readOf env n v ↔ SameRead env n k v := by
  simp only [Regula.Load.readOf, Prod.mk.injEq, SameRead, kindOf_eq_iff, safetyOf_eq_iff, usesOf_toList,
    valueUsesOf_toList, ctorIdxFormOf_eq_iff, and_assoc]

theorem shown_ofFacts (f : Regula.Load.Facts) (allow : List Regula.Closed.AllowEntry) (m n : Name) (info : ConstantInfo) :
    (BuildAnswer.ofFacts f allow).Shown m n info ↔ f.shown (m, n, info) = true := by
  simp only [BuildAnswer.Shown, BuildAnswer.place_ofFacts, Regula.Load.Facts.shown, Option.map_eq_some_iff]
  show _ ↔ (match f.env.constants.map₁[n]?, f.info? n with
    | some kept, some lm => decide (Regula.Load.readOf f.env n kept = Regula.Load.readOf f.env n info) && lm.claimed &&
        (f.unreplaced m n || f.ctorIdxEntryOnly m n info || Lean.isExtern f.env n ||
          match Lean.Compiler.getImplementedBy? f.env n, Regula.Load.ctorIdxFormOf f.env n kept with
          | some impl, .defn _ => impl != .str n "_impl"
          | some _, _ => true
          | none, _ => false) &&
        (Regula.Load.kindOf info != .definition || f.uninitialized m n || (Lean.getInitFnNameFor? f.env n).isSome)
    | none, _ | some _, none => false) = true
  simp only [BuildAnswer.ofFacts]
  cases h1 : f.env.constants.map₁[n]? with
  | none => simp
  | some kept =>
    cases h2 : f.info? n with
    | none => simp
    | some lm =>
      have hp : lm.claimed = Regula.Load.below f.rootDir lm.olean := by
        have hm : lm ∈ f.modules := by
          simp only [Regula.Load.Facts.info?, Option.bind_eq_some_iff] at h2
          obtain ⟨idx, -, hk⟩ := h2
          exact mem_modules_of_getElem hk
        have hq := f.placed lm hm
        rw [hq]
        rfl
      have hmatch : (match Lean.Compiler.getImplementedBy? f.env n, Regula.Load.ctorIdxFormOf f.env n kept with
            | some impl, .defn _ => impl != .str n "_impl"
            | some _, _ => true
            | none, _ => false) = true ↔
          ∃ impl, Lean.Compiler.getImplementedBy? f.env n = some impl ∧
            ∀ ind, ctorIdxShape f.env n kept = .defn ind → impl ≠ Name.str n "_impl" := by
        rw [← ctorIdxFormOf_eq_shape]
        cases Lean.Compiler.getImplementedBy? f.env n with
        | none => simp
        | some impl =>
          cases Regula.Load.ctorIdxFormOf f.env n kept with
          | none => simp [Link.ctorIdxForm]
          | impl _ => simp [Link.ctorIdxForm]
          | defn _ => simp [Link.ctorIdxForm, bne_iff_ne]
      have hinit : (Regula.Load.kindOf info != .definition || f.uninitialized m n ||
          (Lean.getInitFnNameFor? f.env n).isSome) = true ↔
          ((∃ v, info = .defnInfo v) → ModuleUninitialized f.env m n ∨ ∃ fn, Lean.getInitFnNameFor? f.env n = some fn) := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, kindOf_definition, uninitialized_iff, Option.isSome_iff_exists,
          or_assoc]
        constructor
        · rintro (h | h) hdef
          · exact absurd hdef h
          · exact h
        · intro h
          by_cases hdef : ∃ v, info = .defnInfo v
          · exact .inr (h hdef)
          · exact .inl hdef
      simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, hp, below_eq_true_iff, readOf_eq_iff,
        hinit, Bool.or_eq_true, unreplaced_iff, ctorIdxEntryOnly_iff, hmatch, or_assoc]
      constructor
      · rintro ⟨⟨k, x, rfl, ⟨y, rfl, rfl⟩, h3, h4, ha⟩, hb⟩
        exact ⟨⟨⟨h3, h4⟩, ha⟩, hb⟩
      · rintro ⟨⟨⟨h3, h4⟩, ha⟩, hb⟩
        exact ⟨⟨kept, (lm.name, lm.olean), rfl, ⟨lm, rfl, rfl⟩, h3, h4, ha⟩, hb⟩

theorem kindOf_theorem_iff (info : ConstantInfo) : Regula.Load.kindOf info = .theorem ↔ ∃ t, info = .thmInfo t := by
  cases info <;> simp [Regula.Load.kindOf]

theorem loadFloor_iff (f : Regula.Load.Facts) (roots : List Name) (p : Regula.Closed.Profile)
    (allow : List Regula.Closed.AllowEntry := []) :
    LoadFloor f roots p allow ↔ (BuildAnswer.ofFacts f allow).Floor roots p := by
  have hq (n : Name) : (∃ x, (BuildAnswer.ofFacts f allow).place? n = some x) ↔ ∃ m, f.info? n = some m := by
    simp only [BuildAnswer.place_ofFacts, Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, m, h, -⟩
      exact ⟨m, h⟩
    · rintro ⟨m, h⟩
      exact ⟨_, m, h, rfl⟩
  have hclaims : (∃ m, (BuildAnswer.ofFacts f allow).Claimed m) ↔ f.claimed ≠ [] := by
    simp only [BuildAnswer.claimed_ofFacts]
    constructor
    · rintro ⟨m, hm⟩ he
      rw [he] at hm
      cases hm
    · intro he
      cases hc : f.claimed with
      | nil => exact absurd hc he
      | cons x xs => exact ⟨x, by simp⟩
  have hfloor : ((∀ m, (BuildAnswer.ofFacts f allow).Claimed m → EnvModuleFile (BuildAnswer.ofFacts f allow).env m) ∧
      (∀ m, (BuildAnswer.ofFacts f allow).Claimed m →
        ModuleCSimpIn (BuildAnswer.ofFacts f allow).env (fun thm => ∃ cm info, (BuildAnswer.ofFacts f allow).Own cm thm info) m) ∧
      EnvUnusedClean (BuildAnswer.ofFacts f allow).env (BuildAnswer.ofFacts f allow).claimedModules
        (BuildAnswer.ofFacts f allow).allowlist ∧
      ∀ n info m, (BuildAnswer.ofFacts f allow).env.constants.map₁[n]? = some info → ((BuildAnswer.ofFacts f allow).place? n).map (·.1) = some m →
      (BuildAnswer.ofFacts f allow).Claimed m →
      ¬ (BuildAnswer.ofFacts f allow).Axiom n ∧
      ((info.isUnsafe = true ∨ info.isPartial = true ∨ ∃ b, n = .str b "_unsafe_rec") →
        (BuildAnswer.ofFacts f allow).Helper n info m ∨ (BuildAnswer.ofFacts f allow).CtorIdxImpl n info m) ∧
      (∀ l ∈ loopConstructs, ¬ ValueMentions info l) ∧
      ((∃ v, info = .defnInfo v) ∨ (∃ v, info = .opaqueInfo v) → ¬ ValueMentions info ``Lean.Order.fix) ∧
      (∀ e, (BuildAnswer.ofFacts f allow).Reaches n e → (BuildAnswer.ofFacts f allow).Axiom e → (BuildAnswer.ofFacts f allow).Admits p e) ∧
      (Lean.Compiler.getImplementedBy? (BuildAnswer.ofFacts f allow).env n = none ∨ (BuildAnswer.ofFacts f allow).CtorIdxDef n info m) ∧
      Lean.isExtern (BuildAnswer.ofFacts f allow).env n = false ∧
      ((∃ v, info = .defnInfo v) → Lean.getInitFnNameFor? (BuildAnswer.ofFacts f allow).env n = none) ∧
      ((∃ v, info = .defnInfo v) ∨ (∃ v, info = .opaqueInfo v) → ∀ u, ValueMentions info u → ¬ (BuildAnswer.ofFacts f allow).Panic u)) ↔
      EnvFloor f p allow := by
    simp only [EnvFloor, BuildAnswer.placeName_ofFacts, BuildAnswer.claimed_ofFacts, BuildAnswer.claimedModules_ofFacts,
      BuildAnswer.axiom_ofFacts, BuildAnswer.helper_ofFacts, BuildAnswer.ctorIdxImpl_ofFacts,
      BuildAnswer.ctorIdxDef_ofFacts, BuildAnswer.reaches_ofFacts, BuildAnswer.admits_ofFacts,
      BuildAnswer.panic_ofFacts, BuildAnswer.own_ofFacts]
    rfl
  have hunshown : (∀ m n info, (BuildAnswer.ofFacts f allow).Own m n info → ¬ (BuildAnswer.ofFacts f allow).Shown m n info →
      ModuleUnreplaced (BuildAnswer.ofFacts f allow).env m n ∧
      (∃ t, info = .thmInfo t) ∧ info.isUnsafe = false ∧ info.isPartial = false ∧
      (∀ b, n ≠ .str b "_unsafe_rec") ∧ (∀ l ∈ loopConstructs, ¬ ValueMentions info l) ∧
      ∀ u, Mentions info u → (∃ k, (BuildAnswer.ofFacts f allow).env.constants.map₁[u]? = some k) ∧
        ∀ e, (BuildAnswer.ofFacts f allow).Reaches u e → (BuildAnswer.ofFacts f allow).Axiom e → (BuildAnswer.ofFacts f allow).Admits p e) ↔ EnvUnshown f p := by
    simp only [BuildAnswer.reaches_ofFacts, BuildAnswer.axiom_ofFacts, BuildAnswer.admits_ofFacts, BuildAnswer.own_ofFacts]
    constructor
    · intro h x hx hs
      obtain ⟨m, n, info⟩ := x
      have hn : ¬ (BuildAnswer.ofFacts f allow).Shown m n info := fun hh => by
        rw [(shown_ofFacts f allow m n info).mp hh] at hs
        cases hs
      obtain ⟨ha, h1, h2, h3, h4, h5, h6⟩ := h m n info hx hn
      exact ⟨ha, (kindOf_theorem_iff _).mpr h1, (safetyOf_safe _).mpr ⟨h2, h3⟩, h4, h5, h6⟩
    · intro h m n info hx hn
      have hs : f.shown (m, n, info) = false := by
        cases hv : f.shown (m, n, info) with
        | false => rfl
        | true => exact absurd ((shown_ofFacts f allow m n info).mpr hv) hn
      obtain ⟨ha, h1, h2, h3⟩ := h _ hx hs
      obtain ⟨h4, h5⟩ := (safetyOf_safe _).mp h2
      exact ⟨ha, (kindOf_theorem_iff _).mp h1, h4, h5, h3⟩
  constructor
  · intro h
    refine ⟨fun r hr => (BuildAnswer.claimed_ofFacts f r).mpr (h.roots r hr), fun n info hn => (hq n).mpr (h.placed n info hn),
      fun n u hm => h.form.closed n u ((BuildAnswer.mention_ofFacts f n u).mp hm), hclaims.mpr h.form.claims,
      (hfloor.mpr h.floor).1, (hfloor.mpr h.floor).2.1, (hfloor.mpr h.floor).2.2.1, (hfloor.mpr h.floor).2.2.2,
      hunshown.mpr h.unshown⟩
  · intro h
    exact ⟨fun r hr => (BuildAnswer.claimed_ofFacts f r).mp (h.roots r hr), fun n info hn => (hq n).mp (h.placed n info hn),
      ⟨fun n u hm => h.closed n u ((BuildAnswer.mention_ofFacts f n u).mpr hm), hclaims.mp h.claims⟩,
      hfloor.mp ⟨h.moduleFiles, h.csimps, h.unusedClean, h.floor⟩, hunshown.mp h.unshown⟩

theorem pass_iff_answer (f : Regula.Load.Facts) (roots : List Name) (p : Regula.Closed.Profile)
    (allow : List Regula.Closed.AllowEntry := []) :
    (Regula.Closed.decision (f.input roots p allow)).verdict = .pass ↔ (BuildAnswer.ofFacts f allow).Floor roots p :=
  pass_iff_floor.trans (loadFloor_iff f roots p allow)

theorem BuildRead.answered {t : List (Event L E)} {root : Root L} {projectDir : FilePath}
    {f : Regula.Load.Facts} {roots : List Name} {allow : List Regula.Closed.AllowEntry}
    (h : BuildRead t root projectDir f roots allow) :
    BuildAnswered t root projectDir (BuildAnswer.ofFacts f allow) roots := by
  obtain ⟨hallow, modules, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hallow, modules, h1, h2, h3, h4, h5, ?_, ?_⟩
  · simpa [BuildAnswer.ofFacts, Function.comp_def] using f.names
  · intro x hx
    simp only [BuildAnswer.ofFacts, List.mem_map, Array.mem_toList_iff] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact h6 m hm

end RegulaSpecification.Effects
