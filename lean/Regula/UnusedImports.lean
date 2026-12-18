module

public import Lean.Environment
public import Regula.Input
import Lean.ExtraModUses

public section

namespace Regula.UnusedImports

open Lean (ConstantInfo Environment Expr Import ModuleIdx Name)
open Regula.Closed (UnusedImport setOf)

structure Bitset where
  toNat : Nat
  deriving Inhabited, DecidableEq, Repr

def Bitset.empty : Bitset := ⟨0⟩

def Bitset.singleton (i : Nat) : Bitset := ⟨1 <<< i⟩

def Bitset.union (a b : Bitset) : Bitset := ⟨a.toNat ||| b.toNat⟩

def Bitset.inter (a b : Bitset) : Bitset := ⟨a.toNat &&& b.toNat⟩

def Bitset.has (s : Bitset) (i : Nat) : Bool := s.toNat.testBit i

def Bitset.subset (a b : Bitset) : Bool := (a.toNat ^^^ (a.toNat &&& b.toNat)) == 0

structure TransImps where
  pub : Bitset := Bitset.empty
  priv : Bitset := Bitset.empty
  metaPub : Bitset := Bitset.empty
  metaPriv : Bitset := Bitset.empty
  deriving Inhabited, DecidableEq, Repr

def TransImps.unionAll (a b : TransImps) : TransImps :=
  ⟨a.pub.union b.pub, a.priv.union b.priv, a.metaPub.union b.metaPub, a.metaPriv.union b.metaPriv⟩

structure Needs where
  dataPriv : Bitset := Bitset.empty
  dataPub : Bitset := Bitset.empty
  irRuntime : Bitset := Bitset.empty
  irComptime : Bitset := Bitset.empty
  deriving Inhabited, DecidableEq, Repr

def TransImps.toNeeds (t : TransImps) : Needs where
  dataPriv := (t.pub.union t.priv).union (t.metaPub.union t.metaPriv)
  dataPub := t.pub.union t.metaPub
  irRuntime := t.pub.union t.priv
  irComptime := t.metaPub.union t.metaPriv

def Needs.unionAll (a b : Needs) : Needs :=
  ⟨a.dataPriv.union b.dataPriv, a.dataPub.union b.dataPub,
   a.irRuntime.union b.irRuntime, a.irComptime.union b.irComptime⟩

def Needs.addNeed (n : Needs) (j : Nat) (needPub needRuntime needComptime : Bool) : Needs :=
  let sj := Bitset.singleton j
  { dataPriv := n.dataPriv.union sj
    dataPub := if needPub then n.dataPub.union sj else n.dataPub
    irRuntime := if needRuntime then n.irRuntime.union sj else n.irRuntime
    irComptime := if needComptime then n.irComptime.union sj else n.irComptime }

def Needs.clampPhases (selfAvail raw : Needs) : Needs where
  dataPriv := raw.dataPriv
  dataPub := raw.dataPub.inter selfAvail.dataPub
  irRuntime := raw.irRuntime.inter selfAvail.irRuntime
  irComptime := raw.irComptime.inter selfAvail.irComptime

def Needs.covers (avail req : Needs) : Bool :=
  req.dataPriv.subset avail.dataPriv &&
  req.dataPub.subset avail.dataPub &&
  req.irRuntime.subset avail.irRuntime &&
  req.irComptime.subset avail.irComptime

def importTransContrib (imp : Import) (j : Nat) (dep : TransImps) : TransImps :=
  let sj := Bitset.singleton j
  let pub :=
    if imp.isExported && !imp.isMeta then sj.union dep.pub
    else Bitset.empty
  let priv :=
    if !imp.isExported then
      if !imp.isMeta then
        let base := sj.union dep.pub
        if imp.importAll then base.union dep.priv else base
      else if imp.importAll then sj
      else Bitset.empty
    else Bitset.empty
  let metaPub :=
    if imp.isExported then
      if imp.isMeta then (sj.union dep.pub).union dep.metaPub
      else dep.metaPub
    else Bitset.empty
  let metaPriv :=
    if !imp.isExported then
      let base := dep.metaPub
      let base := if imp.isMeta then (base.union sj).union dep.pub else base
      let base := if imp.importAll then (base.union sj).union dep.metaPriv else base
      if imp.isMeta && imp.importAll then base.union dep.priv else base
    else Bitset.empty
  ⟨pub, priv, metaPub, metaPriv⟩

def addTransitiveImps (t : TransImps) (imp : Import) (j : Nat) (dep : TransImps) : TransImps :=
  t.unionAll (importTransContrib imp j dep)

def unionContribs (xs : List (Import × Needs)) : Needs :=
  xs.foldl (fun acc p => acc.unionAll p.2) {}

def suffixUnionsGo (acc : Needs) (out : List (Import × Needs × Needs)) :
    List (Import × Needs) → List (Import × Needs × Needs)
  | [] => out
  | (imp, c) :: rest =>
    suffixUnionsGo (c.unionAll acc) ((imp, c, acc) :: out) rest

def withSuffixUnions (cands : List (Import × Needs)) : List (Import × Needs × Needs) :=
  suffixUnionsGo {} [] cands.reverse

def greedyRedundantLoop (needs keptCaps : Needs)
    (droppedRev : List Import) (keptRev : List (Import × Needs)) :
    List (Import × Needs × Needs) → List Import × List (Import × Needs)
  | [] => (droppedRev.reverse, keptRev)
  | (imp, c, afterCaps) :: rest =>
    let avail := keptCaps.unionAll afterCaps
    if avail.covers needs then
      greedyRedundantLoop needs keptCaps (imp :: droppedRev) keptRev rest
    else
      greedyRedundantLoop needs (keptCaps.unionAll c) droppedRev ((imp, c) :: keptRev) rest

def greedyRedundantSplit (base needs : Needs) (cands : List (Import × Needs)) :
    List Import × List (Import × Needs) :=
  greedyRedundantLoop needs base [] [] (withSuffixUnions cands)

def greedyRedundant (base needs : Needs) (cands : List (Import × Needs)) : List Import :=
  (greedyRedundantSplit base needs cands).1

def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    match declName with
    | .str p s => if s.startsWith "match_" || s == "_unsafe_rec" then p else declName
    | _ => declName
  Lean.isMarkedMeta env inferFor || Lean.isDeclMeta env inferFor

def isReservedNameCached (env : Environment) (cache : Std.HashMap Name Bool) (ref : Name) :
    Bool × Std.HashMap Name Bool :=
  match cache.get? ref with
  | some b => (b, cache)
  | none =>
    let b := Lean.isReservedName env ref
    (b, cache.insert ref b)

def getDepConstName? (env : Environment) (cache : Std.HashMap Name Bool) (ref : Name) :
    Option Name × Std.HashMap Name Bool :=
  let (isRes, cache) := isReservedNameCached env cache ref
  if isRes then (none, cache)
  else match ref with
    | .str p s => if s.startsWith "_simp_" then (some p, cache) else (some ref, cache)
    | _ => (some ref, cache)

def resolveOwner (selfAvail : Needs) (altOwners : Std.HashMap Name (Array Nat))
    (c : Name) (primary : Nat) (needPub : Bool) : Nat :=
  let primaryFits :=
    if needPub then selfAvail.dataPub.has primary else selfAvail.dataPriv.has primary
  if primaryFits then primary
  else
    match altOwners.get? c with
    | none => primary
    | some alts =>
      match alts.find? (fun j => if needPub then selfAvail.dataPub.has j else selfAvail.dataPriv.has j) with
      | some j => j
      | none =>
        match alts.find? (fun j => selfAvail.dataPriv.has j) with
        | some j => j
        | none => primary

def visitExprNeeds (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (selfAvail : Needs) (selfConsts : Std.HashSet Name) (selfIdx : Nat)
    (needPub checkIR declIsMeta : Bool) (e : Expr)
    (acc : Needs × Std.HashMap Name Bool) : Needs × Std.HashMap Name Bool :=
  e.getUsedConstants.foldl (init := acc) fun acc c =>
    let (deps, cache) := acc
    let (dep?, cache) := getDepConstName? env cache c
    match dep? with
    | none => (deps, cache)
    | some c =>
      if selfConsts.contains c then (deps, cache)
      else
        match env.constants.map₁.findConstModIdxCached? c with
        | none => (deps, cache)
        | some j =>
          if j == selfIdx then (deps, cache)
          else
            let owner := resolveOwner selfAvail altOwners c j needPub
            let targetIsMeta := isDeclMeta' env c
            let needRuntime := checkIR && !declIsMeta && !targetIsMeta
            let needComptime := checkIR && declIsMeta && !targetIsMeta
            let deps := deps.addNeed owner needPub needRuntime needComptime
            let deps := (indirectUses.getD c #[]).foldl (init := deps) fun deps indMod =>
              let idx := indMod.toNat
              if needPub && selfAvail.dataPub.has idx then
                deps.addNeed idx true false false
              else if selfAvail.dataPriv.has idx then
                deps.addNeed idx false false false
              else deps
            (deps, cache)

def addExtraModUses (env : Environment) (needs : Needs) :
    List (Name × Bool × Bool) → Except String Needs
  | [] => .ok needs
  | (mod, isExported, isMeta) :: rest =>
    match env.getModuleIdx? mod with
    | some j =>
      addExtraModUses env (needs.addNeed j.toNat isExported false isMeta) rest
    | none =>
      .error s!"loaded environment missing extra-use module {mod}"

def calcModuleNeeds (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (selfAvail : Needs) (i : Nat) (cache : Std.HashMap Name Bool) :
    Except String (Needs × Std.HashMap Name Bool) :=
  match env.header.moduleData[i]? with
  | none => .error s!"missing module data at index {i}"
  | some modData =>
    let selfConsts := modData.constNames.foldl (init := ({} : Std.HashSet Name)) fun s n => s.insert n
    let (rawNeeds, cache) := modData.constants.foldl (init := ({}, cache)) fun acc ci =>
      let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
      let isPub := pubCI?.isSome
      let declMeta := isDeclMeta' env ci.name
      let acc := visitExprNeeds env indirectUses altOwners selfAvail selfConsts i isPub false declMeta ci.type acc
      match ci.value? (allowOpaque := true) with
      | none => acc
      | some e =>
        let valPub := if declMeta then isPub else pubCI?.any (·.hasValue (allowOpaque := true))
        let checkIR := match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false
        visitExprNeeds env indirectUses altOwners selfAvail selfConsts i valPub checkIR declMeta e acc
    match addExtraModUses env rawNeeds
        ((Lean.getExtraModUses env i).toList.map fun u => (u.module, u.isExported, u.isMeta)) with
    | .error e => .error e
    | .ok withExtra => .ok (selfAvail.clampPhases withExtra, cache)

def addRevPreserveNeeds (selfAvail : Needs) (revPreserve : Bitset) (needs : Needs) : Needs :=
  if revPreserve.toNat == 0 then needs
  else
    { needs with
      dataPriv := needs.dataPriv.union (selfAvail.dataPriv.inter revPreserve)
      irRuntime := needs.irRuntime.union (selfAvail.irRuntime.inter revPreserve)
      irComptime := needs.irComptime.union (selfAvail.irComptime.inter revPreserve) }

def collectModuleTransDeps (env : Environment) (transDeps : Array TransImps) (t : TransImps) :
    List Import → Except String TransImps
  | [] => .ok t
  | imp :: rest =>
    match env.getModuleIdx? imp.module with
    | none => .error s!"loaded environment missing imported module {imp.module}"
    | some j =>
      match transDeps[j.toNat]? with
      | none => .error s!"non-topological module index {j.toNat} for import {imp.module}"
      | some depTrans =>
        collectModuleTransDeps env transDeps (addTransitiveImps t imp j.toNat depTrans) rest

def addAltOwners (env : Environment) (i : Nat) (altOwners : Std.HashMap Name (Array Nat))
    (constNames : Array Name) : Std.HashMap Name (Array Nat) :=
  constNames.foldl (init := altOwners) fun acc cname =>
    match env.constants.map₁.findConstModIdxCached? cname with
    | some j =>
      if j != i then
        acc.alter cname fun prev => some ((prev.getD #[]).push i)
      else acc
    | none => acc

def collectTransDepsAux (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (transDeps : Array TransImps) (revPreserve : Bitset) :
    List Nat → Except String
      (Std.HashMap Name (Array ModuleIdx) × Std.HashMap Name (Array Nat) × Array TransImps × Bitset)
  | [] => .ok (indirectUses, altOwners, transDeps, revPreserve)
  | i :: rest =>
    let indirectUses := (Lean.getIndirectModUses env i).foldl (init := indirectUses) fun acc e =>
      acc.alter e.declName fun prev => some ((prev.getD #[]).push i)
    let revPreserve :=
      if Lean.isExtraRevModUse env i then revPreserve.union (Bitset.singleton i) else revPreserve
    match env.header.moduleData[i]? with
    | none => .error s!"missing module data at index {i}"
    | some mod =>
      let altOwners := addAltOwners env i altOwners mod.constNames
      match collectModuleTransDeps env transDeps {} mod.imports.toList with
      | .error e => .error e
      | .ok t =>
        collectTransDepsAux env indirectUses altOwners (transDeps.push t) revPreserve rest

def collectTransDeps (env : Environment) :
    Except String
      (Std.HashMap Name (Array ModuleIdx) × Std.HashMap Name (Array Nat) × Array TransImps × Bitset) :=
  collectTransDepsAux env {} {} #[] Bitset.empty (List.range env.header.moduleData.size)

def collectImportCandidates (env : Environment) (transDeps : Array TransImps) :
    List Import → Except String (Needs × List (Nat × Import × Needs))
  | [] => .ok ({}, [])
  | imp :: rest =>
    match env.getModuleIdx? imp.module with
    | none => .error s!"loaded environment missing imported module {imp.module}"
    | some j =>
      match transDeps[j.toNat]? with
      | none => .error s!"missing transitive imports for module {imp.module} at index {j.toNat}"
      | some depTrans =>
        match collectImportCandidates env transDeps rest with
        | .error e => .error e
        | .ok (baseAvail, cands) =>
          let c := (importTransContrib imp j.toNat depTrans).toNeeds
          if imp.module == `Init || imp.importAll then
            .ok (baseAvail.unionAll c, cands)
          else
            .ok (baseAvail, (j.toNat, imp, c) :: cands)

def checkClaimedModules (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (transDeps : Array TransImps) (revPreserve : Bitset) (claimedSet : Std.HashSet Name)
    (cache : Std.HashMap Name Bool) (observed : List UnusedImport) :
    List Nat → Except String (List UnusedImport)
  | [] => .ok observed
  | i :: rest =>
    match env.header.moduleNames[i]?, env.header.moduleData[i]?, transDeps[i]? with
    | some modName, some modData, some selfTrans =>
      if !claimedSet.contains modName || !modData.isModule then
        checkClaimedModules env indirectUses altOwners transDeps revPreserve claimedSet cache observed rest
      else
        let selfAvail := selfTrans.toNeeds
        match calcModuleNeeds env indirectUses altOwners selfAvail i cache with
        | .error e => .error e
        | .ok (rawNeeds, cache) =>
          let needs := addRevPreserveNeeds selfAvail revPreserve rawNeeds
          match collectImportCandidates env transDeps modData.imports.toList with
          | .error e => .error e
          | .ok (baseAvail, cands) =>
            let sortedCands := (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)
            let suffixed := withSuffixUnions sortedCands
            let candAvail := match suffixed with
              | [] => {}
              | (_, c, after) :: _ => c.unionAll after
            if !(baseAvail.unionAll candAvail).covers needs then
              .error s!"module {modName} has import needs not covered by its declared imports"
            else
              let redundant := (greedyRedundantLoop needs baseAvail [] [] suffixed).1
              let entries := redundant.map fun imp =>
                { module := modName, imported := imp.module, isExported := imp.isExported, isMeta := imp.isMeta }
              checkClaimedModules env indirectUses altOwners transDeps revPreserve claimedSet cache
                (observed ++ entries) rest
    | _, _, _ =>
      .error s!"module header array mismatch at index {i}"

def collectUnusedImports (env : Environment) (claimed : List Name) : Except String (List UnusedImport) :=
  match collectTransDeps env with
  | .error e => .error e
  | .ok (indirectUses, altOwners, transDeps, revPreserve) =>
    checkClaimedModules env indirectUses altOwners transDeps revPreserve (setOf claimed) {} []
      (List.range env.header.moduleData.size)

end Regula.UnusedImports
