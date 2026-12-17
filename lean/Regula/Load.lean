module

public import Regula.Rule
public import Regula.UnusedImports
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.Util
import Lean.Meta.Constructions.CasesOn

public section

namespace Regula.Load

open Lean (ConstantInfo DefinitionVal Environment Expr FVarId InductiveVal Level LocalContext Name
  TheoremVal findOLean isExtern)
open System (FilePath)
open Regula.Closed

abbrev parts (p : FilePath) : List String :=
  p.normalize.components.filter fun c => c != "" && c != "."

def below (dir path : FilePath) : Bool :=
  (parts dir).isPrefixOf (parts path) && parts dir != parts path

abbrev inputName (p : FilePath) : String :=
  "/".intercalate (parts p)

def exactBelow (dir path real : FilePath) : Bool :=
  parts real == parts path && (parts dir).isPrefixOf (parts path)

def kindOf : ConstantInfo → Kind
  | .axiomInfo _ => .axiom
  | .defnInfo _ => .definition
  | .thmInfo _ => .theorem
  | .opaqueInfo _ => .opaque
  | .quotInfo _ => .quotient
  | .inductInfo _ => .inductive
  | .ctorInfo _ => .constructor
  | .recInfo _ => .recursor

def dedupStep (acc : Std.HashSet Name × Array Name) (n : Name) : Std.HashSet Name × Array Name :=
  let (seen, out) := acc
  if seen.contains n then (seen, out) else (seen.insert n, out.push n)

def dedup (all : Array Name) : Array Name :=
  (all.foldl dedupStep ({}, #[])).2

theorem dedupFold_all_seen (l : List Name) (seen : Std.HashSet Name) (out : Array Name)
    (hall : ∀ x ∈ l, seen.contains x = true) :
    l.foldl dedupStep (seen, out) = (seen, out) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : seen.contains a = true := hall a List.mem_cons_self
    simp only [List.foldl_cons, dedupStep, ha, ↓reduceIte]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem dedupFold_out_nodup (l : List Name) (seen : Std.HashSet Name) (out : Array Name)
    (hinv : ∀ x, seen.contains x = true ↔ x ∈ out) (hnd : out.toList.Nodup) :
    (l.foldl dedupStep (seen, out)).2.toList.Nodup := by
  induction l generalizing seen out with
  | nil => exact hnd
  | cons a l ih =>
    simp only [List.foldl_cons, dedupStep]
    split
    · exact ih seen out hinv hnd
    · rename_i hnot
      have ha : a ∉ out.toList := fun hm =>
        hnot ((hinv a).mpr (Array.mem_toList_iff.mp hm))
      have hinv' : ∀ x, (seen.insert a).contains x = true ↔ x ∈ out.push a := fun x => by
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hinv, Array.mem_push,
          eq_comm (a := a), or_comm]
      have hnd' : (out.push a).toList.Nodup := by
        rw [Array.toList_push, List.nodup_append]
        exact ⟨hnd, by simp, fun x hx y hy heq => by
          rw [List.mem_singleton.mp hy] at heq
          exact ha (heq ▸ hx)⟩
      exact ih (seen.insert a) (out.push a) hinv' hnd'

theorem dedupFold_nodup_id (l : List Name) (seen : Std.HashSet Name) (out : Array Name)
    (hnd : l.Nodup) (hdisj : ∀ x ∈ l, seen.contains x = false) :
    (l.foldl dedupStep (seen, out)).2 = out ++ l.toArray ∧
    ∀ x, (l.foldl dedupStep (seen, out)).1.contains x = true ↔ x ∈ l ∨ seen.contains x = true := by
  induction l generalizing seen out with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ha : seen.contains a = false := hdisj a List.mem_cons_self
    simp only [List.foldl_cons, dedupStep, ha, Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ x ∈ l, (seen.insert a).contains x = false := fun x hx => by
      have hne : a ≠ x := fun h => hnd.1 (h ▸ hx)
      simp [Std.HashSet.contains_insert, beq_false_of_ne hne, hdisj x (List.mem_cons_of_mem _ hx)]
    obtain ⟨h1, h2⟩ := ih (seen.insert a) (out.push a) hnd.2 hdisj'
    refine ⟨?_, ?_⟩
    · rw [h1]
      apply Array.ext_iff.mpr
      simp
    · intro x
      rw [h2 x, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      constructor
      · rintro (hx | rfl | hs)
        · exact .inl (.inr hx)
        · exact .inl (.inl rfl)
        · exact .inr hs
      · rintro ((rfl | hx) | hs)
        · exact .inr (.inl rfl)
        · exact .inl hx
        · exact .inr (.inr hs)

theorem dedup_nodup (all : Array Name) : (dedup all).toList.Nodup := by
  have h := dedupFold_out_nodup all.toList {} #[] (by simp) (by simp)
  simpa [dedup, ← Array.foldl_toList] using h

theorem dedup_dedup (all : Array Name) : dedup (dedup all) = dedup all := by
  have h := (dedupFold_nodup_id (dedup all).toList {} #[] (dedup_nodup all) (by simp)).1
  simpa [dedup, ← Array.foldl_toList] using h

theorem dedup_append_self (all : Array Name) : dedup (dedup all ++ dedup all) = dedup all := by
  have h1 := dedupFold_nodup_id (dedup all).toList {} #[] (dedup_nodup all) (by simp)
  have h2 := dedupFold_all_seen (dedup all).toList
    ((dedup all).toList.foldl dedupStep ({}, #[])).1
    ((dedup all).toList.foldl dedupStep ({}, #[])).2
    (fun x hx => (h1.2 x).mpr (.inl hx))
  have hfold : (dedup all).toList.foldl dedupStep ((dedup all).toList.foldl dedupStep ({}, #[])) =
      (dedup all).toList.foldl dedupStep ({}, #[]) := h2
  have hstep : dedup (dedup all ++ dedup all) =
      (((dedup all).toList ++ (dedup all).toList).foldl dedupStep ({}, #[])).2 := by
    simp [dedup, ← Array.foldl_toList]
  rw [hstep, List.foldl_append, hfold]
  simpa using h1.1

def usesOf (info : ConstantInfo) : Array Name :=
  dedup <| match info with
    | .axiomInfo v => v.type.getUsedConstants
    | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
    | .quotInfo v => v.type.getUsedConstants.push `Eq
    | .ctorInfo v => v.type.getUsedConstants.push v.induct
    | .recInfo v => v.type.getUsedConstants ++ v.all.toArray
    | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray

def usesIn (info : ConstantInfo) (stated : List ConstantInfo) : Array Name :=
  dedup (stated.foldl (fun acc v => acc ++ usesOf v) (usesOf info))

def kindIn (info : ConstantInfo) (stated : List ConstantInfo) : Kind :=
  if stated.any (kindOf · == .axiom) then .axiom else kindOf info

def valueUsesOf : ConstantInfo → Array Name
  | .defnInfo v => v.value.getUsedConstants
  | .thmInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .axiomInfo _ | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => #[]

def usesWithValue (info : ConstantInfo) (valUses : Array Name) : Array Name :=
  dedup <| match info with
    | .axiomInfo v => v.type.getUsedConstants
    | .defnInfo v => v.type.getUsedConstants ++ valUses
    | .thmInfo v => v.type.getUsedConstants ++ valUses
    | .opaqueInfo v => v.type.getUsedConstants ++ valUses
    | .quotInfo v => v.type.getUsedConstants.push `Eq
    | .ctorInfo v => v.type.getUsedConstants.push v.induct
    | .recInfo v => v.type.getUsedConstants ++ v.all.toArray
    | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray

theorem usesWithValue_eq_usesOf (info : ConstantInfo) :
    usesWithValue info (valueUsesOf info) = usesOf info := by
  cases info <;> rfl

def sameUsesOf (a b : ConstantInfo) : Bool :=
  withPtrEq a b (fun _ => usesOf a == usesOf b) (fun h => by subst h; simp)

theorem sameUsesOf_eq_true (a b : ConstantInfo) :
    sameUsesOf a b = true ↔ usesOf a = usesOf b := by
  change (usesOf a == usesOf b) = true ↔ usesOf a = usesOf b
  exact beq_iff_eq

def usesInFast (info : ConstantInfo) (valUses : Array Name) (stated : List ConstantInfo) :
    Array Name :=
  let base := usesWithValue info valUses
  match stated with
  | [] => base
  | [v] => if sameUsesOf info v then base else dedup (base ++ usesOf v)
  | _ => dedup (stated.foldl (fun acc v => acc ++ usesOf v) base)

theorem usesInFast_eq_usesIn (info : ConstantInfo) (stated : List ConstantInfo) :
    usesInFast info (valueUsesOf info) stated = usesIn info stated := by
  unfold usesInFast usesIn
  rw [usesWithValue_eq_usesOf]
  cases stated with
  | nil =>
    simp only [List.foldl_nil]
    exact (dedup_dedup _).symm
  | cons v rest =>
    cases rest with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil]
      cases hs : sameUsesOf info v with
      | false => rfl
      | true =>
        have heq : usesOf info = usesOf v := (sameUsesOf_eq_true info v).mp hs
        rw [← heq]
        exact (dedup_append_self _).symm
    | cons _ _ => rfl

def safetyOf (info : ConstantInfo) : Safety :=
  if info.isUnsafe then .unsafe else if info.isPartial then .partial else .safe

def stripForalls : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .forallE _ _ b _ => stripForalls k b
  | _ + 1, _ => none

def stripIndTypeGo (env : Environment) :
    Nat → LocalContext → Array Expr → Expr → Option (List Expr × Level)
  | 0, lctx, _, e =>
    match e with
    | .sort u => some ([], u)
    | _ =>
      match Lean.Kernel.whnf env lctx e with
      | .ok (.sort u) => some ([], u)
      | _ => none
  | k + 1, lctx, fvars, e =>
    match (match e with
      | .forallE _ _ _ _ => some e
      | _ =>
        match Lean.Kernel.whnf env lctx e with
        | .ok w => some w
        | .error _ => none) with
    | some (.forallE nm d b bi) =>
      let fid := FVarId.mk (.num .anonymous fvars.size)
      let lctx' := lctx.mkLocalDecl fid nm d bi
      let fvar : Expr := .fvar fid
      match stripIndTypeGo env k lctx' (fvars.push fvar) (b.instantiate1 fvar) with
      | some (ds, u) => some (d.headBeta.abstract fvars :: ds, u)
      | none => none
    | _ => none

def stripIndType (env : Environment) (n : Nat) (e : Expr) : Option (List Expr × Level) :=
  stripIndTypeGo env n {} #[] e

def stripForallsWithDomains : List Expr → Expr → Option Expr
  | [], e => some e
  | d :: ds, .forallE _ td b _ =>
    if td == d then stripForallsWithDomains ds b else none
  | _ :: _, _ => none

def stripLamsWithDomains : List Expr → Expr → Option Expr
  | [], e => some e
  | d :: ds, .lam _ vd b _ =>
    if vd == d then stripLamsWithDomains ds b else none
  | _ :: _, _ => none

def stripLamMatchingForall : Nat → Expr → Expr → Option (Expr × Expr)
  | 0, v, t => some (v, t)
  | k + 1, .lam _ vd vb _, .forallE _ td tb _ =>
    if vd == td.headBeta then stripLamMatchingForall k vb tb else none
  | _ + 1, _, _ => none

def bvarList : Nat → Nat → List Expr
  | 0, _ => []
  | n + 1, offset => .bvar (n + offset) :: bvarList n offset

def liftIdxDomains (shift : Nat) : Nat → List Expr → List Expr
  | _, [] => []
  | depth, d :: ds => d.liftLooseBVars depth shift :: liftIdxDomains shift (depth + 1) ds

def checkCasesOn (env : Environment) (ind : Name) (indInfo : InductiveVal) : Bool :=
  match env.find? (.str ind "casesOn"), Lean.mkCasesOnImp env.toKernelEnv ind with
  | some (.defnInfo cv), .ok (.defnDecl d) =>
    cv.safety == .safe && d.levelParams.length > indInfo.levelParams.length &&
      cv.levelParams == d.levelParams && cv.type == d.type && cv.value == d.value
  | _, _ => false

def checkCtorAlts (env : Environment) (ind : Name) (np ni : Nat) :
    List Name → List Expr → Bool
  | [], [] => true
  | c :: cs, alt :: alts =>
    match env.find? c with
    | some (.ctorInfo cInfo) =>
      cInfo.induct == ind &&
        match stripForalls np cInfo.type with
        | some cRest =>
          let cInst := cRest.instantiateRev (bvarList np (ni + 1)).toArray
          match stripLamMatchingForall cInfo.numFields alt cInst with
          | some (.lit (.natVal cidx), _) =>
            cidx == cInfo.cidx && checkCtorAlts env ind np ni cs alts
          | _ => false
        | none => false
    | _ => false
  | _, _ => false

def isCtorIdxDef (env : Environment) (ind : Name) (indInfo : InductiveVal) (d : DefinitionVal) :
    Bool :=
  let np := indInfo.numParams
  let ni := indInfo.numIndices
  let n := np + ni
  let us := indInfo.levelParams.map Level.param
  !indInfo.isUnsafe && indInfo.numCtors != 1 && !Lean.Compiler.LCNF.isRuntimeBuiltinType ind &&
    d.safety == .safe && d.levelParams == indInfo.levelParams &&
    checkCasesOn env ind indInfo &&
    match stripIndType env n indInfo.type with
    | some (doms, u) =>
      let discrTy := Lean.mkAppN (.const ind us) (bvarList n 0).toArray
      let expectedDoms := doms ++ [discrTy]
      let motiveDiscrTy :=
        Lean.mkAppN (.const ind us) ((bvarList np (ni + 1 + ni) ++ bvarList ni 0).toArray)
      let motiveDoms := liftIdxDomains (ni + 1) 0 (doms.drop np) ++ [motiveDiscrTy]
      u.normalize != .zero &&
        stripForallsWithDomains expectedDoms d.type == some (.const `Nat []) &&
        match stripLamsWithDomains expectedDoms d.value with
        | some body =>
          let args := body.getAppArgs.toList
          body.getAppFn == .const (Name.str ind "casesOn") (.succ .zero :: us) &&
            match args.drop np with
            | motive :: rest2 =>
              match rest2.drop ni with
              | discr :: alts =>
                args.take np == bvarList np (ni + 1) &&
                  stripLamsWithDomains motiveDoms motive == some (.const `Nat []) &&
                  rest2.take ni == bvarList ni 1 &&
                  discr == .bvar 0 &&
                  checkCtorAlts env ind np ni indInfo.ctors alts
              | [] => false
            | [] => false
        | none => false
    | none => false

def isCtorIdxImpl (env : Environment) (ind : Name) (indInfo : InductiveVal)
    (dDef d : DefinitionVal) : Bool :=
  let n := indInfo.numParams + indInfo.numIndices
  let us := indInfo.levelParams.map Level.param
  !indInfo.isUnsafe && indInfo.numCtors != 1 && !Lean.Compiler.LCNF.isRuntimeBuiltinType ind &&
    d.safety == .unsafe &&
    d.levelParams == indInfo.levelParams && d.levelParams == dDef.levelParams &&
    d.type == dDef.type &&
    match stripIndType env n indInfo.type with
    | some (doms, u) =>
      let discrTy := Lean.mkAppN (.const ind us) (bvarList n 0).toArray
      let expectedDoms := doms ++ [discrTy]
      let expectedValDoms := doms.map Expr.headBeta ++ [discrTy]
      u.normalize != .zero &&
        stripForallsWithDomains expectedDoms d.type == some (.const `Nat []) &&
        match stripLamsWithDomains expectedValDoms d.value with
        | some (.app (.app (.const `getObjTagNat [uTag]) tyArg) (.bvar 0)) =>
          uTag == u && tyArg == Lean.mkAppN (.const ind us) (bvarList n 1).toArray
        | _ => false
    | none => false

def ctorIdxFormOf (env : Environment) (n : Name) (info : ConstantInfo) : CtorIdxForm :=
  match n, info with
  | .str (.str ind "ctorIdx") "_impl", .defnInfo d =>
    match env.find? ind, env.find? (.str ind "ctorIdx") with
    | some (.inductInfo indInfo), some (.defnInfo dDef) =>
      if isCtorIdxImpl env ind indInfo dDef d then .impl ind else .none
    | _, _ => .none
  | .str ind "ctorIdx", .defnInfo d =>
    match env.find? ind with
    | some (.inductInfo indInfo) =>
      if isCtorIdxDef env ind indInfo d then .defn ind else .none
    | _ => .none
  | _, _ => .none

structure LoadedModule where
  name : Name
  olean : FilePath
  inToolchain : Bool
  claimed : Bool

def LoadedModule.ofPlace (toolchainDir rootDir : FilePath) (name : Name) (olean : FilePath) :
    LoadedModule :=
  { name, olean, inToolchain := below toolchainDir olean, claimed := below rootDir olean }

theorem LoadedModule.ofPlace_name (toolchainDir rootDir : FilePath) (name : Name) (olean : FilePath) :
    (LoadedModule.ofPlace toolchainDir rootDir name olean).name = name := by
  simp [LoadedModule.ofPlace]

theorem LoadedModule.ofPlace_self (toolchainDir rootDir : FilePath) (name : Name) (olean : FilePath) :
    LoadedModule.ofPlace toolchainDir rootDir name olean =
      LoadedModule.ofPlace toolchainDir rootDir
        (LoadedModule.ofPlace toolchainDir rootDir name olean).name
        (LoadedModule.ofPlace toolchainDir rootDir name olean).olean := by
  simp [LoadedModule.ofPlace]

def importedMap (env : Environment) : Std.HashMap Name ConstantInfo :=
  env.constants.map₁.foldl (fun m n c => m.insert n c) {}

structure Facts where
  env : Environment
  toolchainDir : FilePath
  rootDir : FilePath
  modules : Array LoadedModule
  names : modules.toList.map (·.name) = env.header.moduleNames.toList
  placed : ∀ m ∈ modules, m = LoadedModule.ofPlace toolchainDir rootDir m.name m.olean
  imported : Std.HashMap Name ConstantInfo
  imported_eq : imported = importedMap env

def Facts.claimed (f : Facts) : List Name :=
  (f.modules.toList.filter (·.claimed)).map (·.name)

def Facts.moduleFiles (f : Facts) : List Name :=
  ((f.modules.zip f.env.header.moduleData).toList.filter (·.2.isModule)).map (·.1.name)

def Facts.info? (f : Facts) (n : Name) : Option LoadedModule :=
  (f.env.constants.map₁.findConstModIdxCached? n).bind fun idx => f.modules[idx]?

def Facts.moduleOf? (f : Facts) (n : Name) : Option Name :=
  (f.info? n).map (·.name)

def Facts.stated (f : Facts) : Std.HashMap Name (List ConstantInfo) :=
  f.env.header.moduleData.foldl (init := {}) fun acc data =>
    (data.constNames.zip data.constants).foldl (init := acc) fun acc x =>
      acc.insert x.1 (x.2 :: acc.getD x.1 [])

def Facts.declIn (f : Facts) (n : Name) (m : LoadedModule) (info : ConstantInfo)
    (stated : List ConstantInfo) : Decl :=
  let valUses := valueUsesOf info
  { name := n
    module := m.name
    kind := kindIn info stated
    safety := safetyOf info
    uses := (usesInFast info valUses stated).toList
    valueUses := valUses.toList
    implementedBy := Lean.Compiler.getImplementedBy? f.env n
    isExtern := isExtern f.env n
    initFn := Lean.getInitFnNameFor? f.env n
    inToolchain := m.inToolchain
    ctorIdxForm := ctorIdxFormOf f.env n info }

def Facts.decl (f : Facts) (n : Name) (info : ConstantInfo) (stated : List ConstantInfo) :
    Except String Decl :=
  match f.info? n with
  | some m => .ok (f.declIn n m info stated)
  | none => .error s!"the constant {n} was loaded, and Lean gives it no module"

theorem mapM_ok {α β ε : Type} (g : α → Except ε β) (name : β → Name) (key : α → Name)
    (hname : ∀ a b, g a = .ok b → name b = key a) (l : List α) (r : List β)
    (h : l.mapM g = .ok r) :
    (∀ b ∈ r, ∃ a ∈ l, g a = .ok b) ∧ (∀ a ∈ l, ∃ b ∈ r, g a = .ok b) ∧
      r.map name = l.map key := by
  induction l generalizing r with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons a l ih =>
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hg : g a with
    | error e =>
      rw [hg] at h
      cases h
    | ok b =>
      rw [hg] at h
      simp only at h
      cases hl : l.mapM g with
      | error e =>
        rw [hl] at h
        cases h
      | ok r' =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := ih r' hl
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, List.mem_cons_self .., hg⟩
          · obtain ⟨x, hx, hxy⟩ := h1 y hy
            exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨b, List.mem_cons_self .., hg⟩
          · obtain ⟨y, hy, hxy⟩ := h2 x hx
            exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
        · simp [hname a b hg, h3]

theorem Facts.decl_name (f : Facts) {n : Name} {info : ConstantInfo} {stated : List ConstantInfo}
    {d : Decl} (h : f.decl n info stated = .ok d) : d.name = n := by
  simp only [Facts.decl] at h
  split at h
  · cases h
    rfl
  · cases h

theorem Facts.decls_nodup (f : Facts) {stated : Name → List ConstantInfo} {decls : List Decl}
    (h : f.imported.toList.mapM (fun x => f.decl x.1 x.2 (stated x.1)) = .ok decls) :
    (decls.map (·.name)).Nodup := by
  rw [(mapM_ok _ (·.name) (·.1) (fun _ _ hb => f.decl_name hb) _ _ h).2.2]
  refine List.pairwise_map.mpr (Std.HashMap.distinct_keys_toList.imp ?_)
  intro a b hab heq
  simp [heq] at hab

def readOf (env : Environment) (n : Name) (info : ConstantInfo) :
    Kind × Safety × List Name × List Name × CtorIdxForm :=
  (kindOf info, safetyOf info, (usesOf info).toList, (valueUsesOf info).toList,
    ctorIdxFormOf env n info)

def Facts.claimedConstants (f : Facts) : List (Name × Name × ConstantInfo) :=
  ((f.modules.zip f.env.header.moduleData).toList.filter (·.1.claimed)).flatMap fun (m, data) =>
    (data.constNames.zip data.constants).toList.map fun (n, info) => (m.name, n, info)

def Facts.unreplaced (f : Facts) (m n : Name) : Bool :=
  match f.env.getModuleIdx? m with
  | none => false
  | some idx =>
    (Lean.Compiler.implementedByAttr.ext.getModuleEntries f.env idx).all (·.1 != n) &&
      (Lean.externAttr.ext.getModuleEntries f.env idx).all (·.1 != n)

def Facts.ctorIdxEntryOnly (f : Facts) (m n : Name) (info : ConstantInfo) : Bool :=
  match ctorIdxFormOf f.env n info, f.env.getModuleIdx? m with
  | .defn _, some idx =>
    (Lean.Compiler.implementedByAttr.ext.getModuleEntries f.env idx).all
      (fun e => e.1 != n || e.2 == .str n "_impl") &&
      (Lean.externAttr.ext.getModuleEntries f.env idx).all (·.1 != n)
  | _, _ => false

def Facts.uninitialized (f : Facts) (m n : Name) : Bool :=
  match f.env.getModuleIdx? m with
  | none => false
  | some idx =>
    (Lean.regularInitAttr.ext.getModuleEntries f.env idx).all (fun e => e.1 != n || e.2 == .anonymous) &&
      (Lean.builtinInitAttr.ext.getModuleEntries f.env idx).all (fun e => e.1 != n || e.2 == .anonymous)

def sameReadOf (env : Environment) (n : Name) (kept info : ConstantInfo) : Bool :=
  withPtrEq kept info
    (fun _ => decide (readOf env n kept = readOf env n info))
    (fun h => by subst h; simp)

theorem sameReadOf_eq (env : Environment) (n : Name) (kept info : ConstantInfo) :
    sameReadOf env n kept info = decide (readOf env n kept = readOf env n info) := by
  rfl

structure ModuleAttrIndex where
  hasIdx : Bool
  implAll : Std.HashSet Name
  externAll : Std.HashSet Name
  initNonAnon : Std.HashSet Name

def ModuleAttrIndex.unreplaced (idx : ModuleAttrIndex) (n : Name) : Bool :=
  idx.hasIdx && !idx.implAll.contains n && !idx.externAll.contains n

def ModuleAttrIndex.uninitialized (idx : ModuleAttrIndex) (n : Name) : Bool :=
  idx.hasIdx && !idx.initNonAnon.contains n

def insertFst {α : Type} (s : Std.HashSet Name) (e : Name × α) : Std.HashSet Name :=
  s.insert e.1

def insertInitNonAnon (s : Std.HashSet Name) (e : Name × Name) : Std.HashSet Name :=
  if e.2 != .anonymous then s.insert e.1 else s

def Facts.moduleAttrIndex (f : Facts) (m : Name) : ModuleAttrIndex :=
  match f.env.getModuleIdx? m with
  | none => { hasIdx := false, implAll := {}, externAll := {}, initNonAnon := {} }
  | some idx =>
    let implE := Lean.Compiler.implementedByAttr.ext.getModuleEntries f.env idx
    let extE := Lean.externAttr.ext.getModuleEntries f.env idx
    let regE := Lean.regularInitAttr.ext.getModuleEntries f.env idx
    let biE := Lean.builtinInitAttr.ext.getModuleEntries f.env idx
    { hasIdx := true
      implAll := implE.foldl insertFst {}
      externAll := extE.foldl insertFst {}
      initNonAnon := biE.foldl insertInitNonAnon (regE.foldl insertInitNonAnon {}) }

theorem contains_insertFstFold {α : Type} (l : List (Name × α)) (init : Std.HashSet Name) (n : Name) :
    (l.foldl insertFst init).contains n = true ↔ (∃ e ∈ l, e.1 = n) ∨ init.contains n = true := by
  induction l generalizing init with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, insertFst, ih, Std.HashSet.contains_insert, Bool.or_eq_true,
      beq_iff_eq, List.mem_cons]
    constructor
    · rintro (⟨x, hx, rfl⟩ | rfl | h)
      · exact .inl ⟨x, .inr hx, rfl⟩
      · exact .inl ⟨e, .inl rfl, rfl⟩
      · exact .inr h
    · rintro (⟨x, rfl | hx, rfl⟩ | h)
      · exact .inr (.inl rfl)
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr (.inr h)

theorem contains_insertInitFold (l : List (Name × Name)) (init : Std.HashSet Name) (n : Name) :
    (l.foldl insertInitNonAnon init).contains n = true ↔
      (∃ e ∈ l, e.1 = n ∧ e.2 ≠ .anonymous) ∨ init.contains n = true := by
  induction l generalizing init with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, insertInitNonAnon, ih, List.mem_cons]
    by_cases hna : e.2 ≠ .anonymous
    · have hb : (e.2 != .anonymous) = true := by simpa using hna
      simp only [hb, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨x, hx, h1, h2⟩ | rfl | h)
        · exact .inl ⟨x, .inr hx, h1, h2⟩
        · exact .inl ⟨e, .inl rfl, rfl, hna⟩
        · exact .inr h
      · rintro (⟨x, rfl | hx, h1, h2⟩ | h)
        · exact .inr (.inl h1)
        · exact .inl ⟨x, hx, h1, h2⟩
        · exact .inr (.inr h)
    · have hb : (e.2 != .anonymous) = false := by simpa using hna
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (⟨x, hx, h1, h2⟩ | h)
        · exact .inl ⟨x, .inr hx, h1, h2⟩
        · exact .inr h
      · rintro (⟨x, rfl | hx, _, h2⟩ | h)
        · exact absurd h2 hna
        · exact .inl ⟨x, hx, ‹_›, h2⟩
        · exact .inr h

theorem moduleAttrIndex_unreplaced (f : Facts) (m n : Name) :
    (f.moduleAttrIndex m).unreplaced n = f.unreplaced m n := by
  unfold Facts.moduleAttrIndex Facts.unreplaced ModuleAttrIndex.unreplaced
  cases f.env.getModuleIdx? m with
  | none => rfl
  | some idx =>
    dsimp only
    rw [Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      Array.all_eq_true_iff_forall_mem, bne_iff_ne]
    have h1 : ((Lean.Compiler.implementedByAttr.ext.getModuleEntries f.env idx).foldl insertFst {}).contains n = false ↔
        ∀ e ∈ Lean.Compiler.implementedByAttr.ext.getModuleEntries f.env idx, e.1 ≠ n := by
      rw [Bool.eq_false_iff, ne_eq, ← Array.foldl_toList, contains_insertFstFold]
      simp only [Std.HashSet.contains_empty, Bool.false_eq_true, or_false, Array.mem_toList_iff,
        not_exists, not_and]
    have h2 : ((Lean.externAttr.ext.getModuleEntries f.env idx).foldl insertFst {}).contains n = false ↔
        ∀ e ∈ Lean.externAttr.ext.getModuleEntries f.env idx, e.1 ≠ n := by
      rw [Bool.eq_false_iff, ne_eq, ← Array.foldl_toList, contains_insertFstFold]
      simp only [Std.HashSet.contains_empty, Bool.false_eq_true, or_false, Array.mem_toList_iff,
        not_exists, not_and]
    rw [h1, h2]

theorem moduleAttrIndex_uninitialized (f : Facts) (m n : Name) :
    (f.moduleAttrIndex m).uninitialized n = f.uninitialized m n := by
  unfold Facts.moduleAttrIndex Facts.uninitialized ModuleAttrIndex.uninitialized
  cases f.env.getModuleIdx? m with
  | none => rfl
  | some idx =>
    dsimp only
    rw [Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_true,
      Array.all_eq_true_iff_forall_mem, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    rw [Bool.eq_false_iff, ne_eq, ← Array.foldl_toList, contains_insertInitFold,
      ← Array.foldl_toList, contains_insertInitFold]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, or_false, Array.mem_toList_iff,
      not_or, not_exists, not_and, Classical.not_not]
    constructor
    · rintro ⟨hbi, hreg⟩
      exact ⟨fun e he => Classical.byCases (fun h1 => .inr (hreg e he h1)) .inl,
        fun e he => Classical.byCases (fun h1 => .inr (hbi e he h1)) .inl⟩
    · rintro ⟨hreg, hbi⟩
      exact ⟨fun e he h1 => (hbi e he).elim (fun hne => absurd h1 hne) id,
        fun e he h1 => (hreg e he).elim (fun hne => absurd h1 hne) id⟩

def Facts.shownWith (f : Facts) (idx : ModuleAttrIndex) (x : Name × Name × ConstantInfo) : Bool :=
  match f.imported[x.2.1]?, f.info? x.2.1 with
  | some kept, some m =>
    sameReadOf f.env x.2.1 kept x.2.2 && m.claimed &&
      (idx.unreplaced x.2.1 ||
        f.ctorIdxEntryOnly x.1 x.2.1 x.2.2 ||
        isExtern f.env x.2.1 ||
        match Lean.Compiler.getImplementedBy? f.env x.2.1, ctorIdxFormOf f.env x.2.1 kept with
        | some impl, .defn _ => impl != .str x.2.1 "_impl"
        | some _, _ => true
        | none, _ => false) &&
      (kindOf x.2.2 != .definition || idx.uninitialized x.2.1 ||
        (Lean.getInitFnNameFor? f.env x.2.1).isSome)
  | none, _ | some _, none => false

def Facts.shown (f : Facts) (x : Name × Name × ConstantInfo) : Bool :=
  match f.imported[x.2.1]?, f.info? x.2.1 with
  | some kept, some m =>
    sameReadOf f.env x.2.1 kept x.2.2 && m.claimed &&
      (f.unreplaced x.1 x.2.1 ||
        f.ctorIdxEntryOnly x.1 x.2.1 x.2.2 ||
        isExtern f.env x.2.1 ||
        match Lean.Compiler.getImplementedBy? f.env x.2.1, ctorIdxFormOf f.env x.2.1 kept with
        | some impl, .defn _ => impl != .str x.2.1 "_impl"
        | some _, _ => true
        | none, _ => false) &&
      (kindOf x.2.2 != .definition || f.uninitialized x.1 x.2.1 ||
        (Lean.getInitFnNameFor? f.env x.2.1).isSome)
  | none, _ | some _, none => false

theorem Facts.shownWith_eq_shown (f : Facts) (x : Name × Name × ConstantInfo) :
    f.shownWith (f.moduleAttrIndex x.1) x = f.shown x := by
  unfold Facts.shownWith Facts.shown
  rw [moduleAttrIndex_unreplaced, moduleAttrIndex_uninitialized]

def fitsUnshown (f : Facts) {i : Input} (t : Tables i) (m n : Name) (info : ConstantInfo) : Bool :=
  f.unreplaced m n && (kindOf info == .theorem && safetyOf info == .safe &&
    (Lean.Compiler.isUnsafeRecName? n).isNone &&
    loopConstructs.all (!(valueUsesOf info).contains ·) &&
    (usesOf info).all fun u => t.index.contains u && (t.axiomSet u).all (t.admits i.profile ·))

def Facts.unshown (f : Facts) : List (Name × Name × ConstantInfo) :=
  f.claimedConstants.filter (!f.shown ·)

def Facts.unshownFast (f : Facts) : List (Name × Name × ConstantInfo) :=
  (((f.modules.zip f.env.header.moduleData).toList.filter (·.1.claimed)).flatMap fun (m, data) =>
    let idx := f.moduleAttrIndex m.name
    ((data.constNames.zip data.constants).toList.map fun (n, info) => (m.name, n, info)).filter
      (!f.shownWith idx ·))

theorem Facts.unshownFast_eq_unshown (f : Facts) : f.unshownFast = f.unshown := by
  unfold Facts.unshownFast Facts.unshown Facts.claimedConstants
  rw [List.filter_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun p _ => ?_)
  rcases p with ⟨m, data⟩
  dsimp only
  rw [List.filter_map, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun q _ => ?_)
  rcases q with ⟨n, info⟩
  simp only [Function.comp_def]
  rw [Facts.shownWith_eq_shown f (m.name, n, info)]

def Facts.unread? (f : Facts) {i : Input} (t : Tables i) : Option (Name × Name) :=
  (f.unshownFast.find? fun x => !fitsUnshown f t x.1 x.2.1 x.2.2).map fun x => (x.1, x.2.1)

def Facts.moduleCSimps (f : Facts) (m : Name) : Except String (List CSimpEntry) :=
  match f.env.getModuleIdx? m with
  | none => .error s!"the claimed module {m} has no index in the loaded environment, so its \
      @[csimp] entries cannot be read"
  | some idx =>
    .ok ((Lean.Compiler.CSimp.ext.ext.getModuleEntries f.env idx).toList.map fun e =>
      { module := m, thm := match e with | .global ce => ce.thmName | .scoped _ ce => ce.thmName })

def Facts.csimps (f : Facts) (claimed : List Name) : Except String (List CSimpEntry) :=
  (claimed.mapM f.moduleCSimps).map List.flatten

def Facts.claimedCSimpTargets (f : Facts) (csimps : List CSimpEntry) : List Name :=
  if csimps.isEmpty then []
  else
    let targets := setOf (csimps.map (·.thm))
    (f.claimedConstants.foldl (init := ({} : Std.HashSet Name)) fun acc x =>
      if targets.contains x.2.1 then acc.insert x.2.1 else acc).toList

def Facts.admitDraft (f : Facts) (roots : List Name) (profile : Profile)
    (allowlist : List AllowEntry := []) : Except String Input :=
  let claimed := f.claimed
  match roots.find? (!claimed.contains ·) with
  | some m => .error s!"the module {m} of a default target has its .olean outside the root \
      package's build"
  | none =>
    match f.csimps claimed with
    | .error why => .error why
    | .ok csimps =>
      match Regula.UnusedImports.collectUnusedImports f.env claimed with
      | .error why => .error why
      | .ok unusedImports =>
        let stated := f.stated
        match h : mapMPar 2048 (fun x => f.decl x.1 x.2 (stated.getD x.1 [])) f.imported.toList with
        | .error why => .error why
        | .ok decls =>
          let draft : Draft :=
            { profile, modules := claimed, moduleFiles := f.moduleFiles,
              claimedConstants := f.claimedCSimpTargets csimps, csimps,
              unusedImports, allowlist, decls,
              unique := f.decls_nodup (stated := (stated.getD · [])) (mapMPar_eq_mapM 2048 _ _ ▸ h) }
          draft.admit

def Facts.checkUnread (f : Facts) {i : Input} (t : Tables i) : Except String Unit :=
  match f.unread? t with
  | some (m, n) => .error s!"the module {m} holds the constant {n}, which the merged environment \
      does not show to the rules, and this one is no theorem within the profile or \
      has a recursion helper's name or unread or forbidden compiled-code attributes"
  | none => .ok ()

def Facts.prepare (f : Facts) (roots : List Name) (profile : Profile)
    (allowlist : List AllowEntry := []) : Except String Prepared :=
  match f.admitDraft roots profile allowlist with
  | .error why => .error why
  | .ok i =>
    let t := i.tables
    match f.checkUnread t with
    | .error why => .error why
    | .ok () => .ok ⟨i, t⟩

theorem Facts.prepare_tables (f : Facts) (roots : List Name) (profile : Profile)
    (allowlist : List AllowEntry := []) {p : Prepared}
    (h : f.prepare roots profile allowlist = .ok p) : p.tables = p.input.tables := by
  simp only [Facts.prepare] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl

def Facts.input (f : Facts) (roots : List Name) (profile : Profile)
    (allowlist : List AllowEntry := []) : Except String Input :=
  match f.admitDraft roots profile allowlist with
  | .error why => .error why
  | .ok i =>
    if f.unshownFast.isEmpty then .ok i
    else
      match f.checkUnread i.tables with
      | .error why => .error why
      | .ok () => .ok i

theorem Facts.input_eq_prepare_map (f : Facts) (roots : List Name) (profile : Profile)
    (allowlist : List AllowEntry := []) :
    f.input roots profile allowlist = (f.prepare roots profile allowlist).map (·.input) := by
  simp only [Facts.input, Facts.prepare, Facts.checkUnread, Facts.unread?]
  cases f.admitDraft roots profile allowlist with
  | error why => rfl
  | ok i =>
    cases hu : f.unshownFast with
    | nil => simp [Except.map]
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases ((List.find? _ _).map _) <;> rfl

def replays : ConstantInfo → Bool
  | .quotInfo v =>
    match v.kind with
    | .type => true
    | _ => false
  | _ => true

def replayStep (constants m : Std.HashMap Name ConstantInfo) (n : Name) : Std.HashMap Name ConstantInfo :=
  match constants[n]? with
  | some info => if replays info then m.insert n info else m
  | none => m

def depth : Name → Nat
  | .anonymous => 0
  | .str p _ => depth p + 1
  | .num p _ => depth p + 1

def zeros : Nat → Name
  | 0 => .anonymous
  | d + 1 => .num (zeros d) 0

def copyRoot (constants : Std.HashMap Name ConstantInfo) : Name :=
  zeros (constants.keys.foldl (fun d n => max d (depth n)) 0 + 1)

def Facts.copies (f : Facts) : List TheoremVal :=
  f.claimedConstants.filterMap fun (_, n, info) =>
    match info with
    | .thmInfo v => if f.imported[n]? == some info then none else some v
    | _ => none

def copyAt (root : Name) (x : TheoremVal × Nat) : Name × ConstantInfo :=
  (.num root x.2, .thmInfo { x.1 with name := .num root x.2, all := [.num root x.2] })

def Facts.coneSeeds (f : Facts) : List Name :=
  f.claimedConstants.map (·.2.1) ++ Input.kernelNames

def Facts.replayConstants (f : Facts) (i : Input) : Std.HashMap Name ConstantInfo :=
  ((f.copies.zipIdx.map (copyAt (copyRoot f.imported))).foldl (fun m x => m.insert x.1 x.2)
    ((i.cone f.coneSeeds).toList.foldl (replayStep f.imported) {}))

def startsSearchPath (loaded received : List String) : Bool :=
  loaded.isPrefixOf received

end Regula.Load
