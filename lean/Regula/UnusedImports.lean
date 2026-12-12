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

def Bitset.has (s : Bitset) (i : Nat) : Bool := s.toNat.testBit i

structure NeedsKind where
  isExported : Bool
  isMeta : Bool
  deriving Inhabited, DecidableEq, Repr

def NeedsKind.priv : NeedsKind := ⟨false, false⟩

def NeedsKind.pub : NeedsKind := ⟨true, false⟩

def NeedsKind.metaPriv : NeedsKind := ⟨false, true⟩

def NeedsKind.metaPub : NeedsKind := ⟨true, true⟩

def NeedsKind.all : List NeedsKind := [.pub, .priv, .metaPub, .metaPriv]

structure Needs where
  pub : Bitset := Bitset.empty
  priv : Bitset := Bitset.empty
  metaPub : Bitset := Bitset.empty
  metaPriv : Bitset := Bitset.empty
  deriving Inhabited, DecidableEq, Repr

def Needs.get (n : Needs) (k : NeedsKind) : Bitset :=
  match k.isExported, k.isMeta with
  | true, false => n.pub
  | false, false => n.priv
  | true, true => n.metaPub
  | false, true => n.metaPriv

def Needs.set (n : Needs) (k : NeedsKind) (s : Bitset) : Needs :=
  match k.isExported, k.isMeta with
  | true, false => { n with pub := s }
  | false, false => { n with priv := s }
  | true, true => { n with metaPub := s }
  | false, true => { n with metaPriv := s }

def Needs.has (n : Needs) (k : NeedsKind) (i : Nat) : Bool := (n.get k).has i

def Needs.union (n : Needs) (k : NeedsKind) (s : Bitset) : Needs :=
  n.set k ((n.get k).union s)

def Needs.unionAll (a b : Needs) : Needs :=
  ⟨a.pub.union b.pub, a.priv.union b.priv, a.metaPub.union b.metaPub, a.metaPriv.union b.metaPriv⟩

def Needs.coversKind (avail req : Needs) (k : NeedsKind) : Bool :=
  let r := req.get k
  let a := avail.get k
  let a' := if !k.isExported then a.union (avail.get { k with isExported := true }) else a
  (r.toNat ^^^ (r.toNat &&& a'.toNat)) == 0

def Needs.covers (avail req : Needs) : Bool :=
  NeedsKind.all.all (Needs.coversKind avail req)

def addTransitiveImps (transImps : Needs) (imp : Import) (j : Nat) (impTransImps : Needs) : Needs :=
  let sj := Bitset.singleton j
  let t :=
    if imp.isExported && !imp.isMeta then
      (transImps.union .pub sj).union .pub (impTransImps.get .pub)
    else transImps
  let t :=
    if !imp.isExported && !imp.isMeta then
      let t := (t.union .priv sj).union .priv (impTransImps.get .pub)
      if imp.importAll then t.union .priv ((impTransImps.get .pub).union (impTransImps.get .priv)) else t
    else t
  let t :=
    if imp.isExported then
      let t := t.union .metaPub (impTransImps.get .metaPub)
      if imp.isMeta then
        (t.union .metaPub sj).union .metaPub ((impTransImps.get .pub).union (impTransImps.get .metaPub))
      else t
    else t
  if !imp.isExported then
    let t :=
      if imp.isMeta then
        (t.union .metaPriv sj).union .metaPriv ((impTransImps.get .pub).union (impTransImps.get .metaPub))
      else t
    if imp.importAll then
      t.union .metaPriv ((impTransImps.get .metaPub).union (impTransImps.get .metaPriv))
    else
      t.union .metaPriv (impTransImps.get .metaPub)
  else t

def unionContribs (xs : List (Import × Needs)) : Needs :=
  xs.foldl (fun acc p => acc.unionAll p.2) {}

def greedyRedundantSplit (base needs : Needs) :
    List (Import × Needs) → List (Import × Needs) → List Import × List (Import × Needs)
  | keptRev, [] => ([], keptRev)
  | keptRev, (imp, c) :: rest =>
    let avail := (base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)
    if avail.covers needs then
      let (dropped, kept) := greedyRedundantSplit base needs keptRev rest
      (imp :: dropped, kept)
    else
      greedyRedundantSplit base needs ((imp, c) :: keptRev) rest

def greedyRedundant (base needs : Needs) (cands : List (Import × Needs)) : List Import :=
  (greedyRedundantSplit base needs [] cands).1

def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    match declName with
    | .str p s => if s.startsWith "match_" || s == "_unsafe_rec" then p else declName
    | _ => declName
  Lean.isMarkedMeta env inferFor || Lean.isDeclMeta env inferFor

def getDepConstName? (env : Environment) (ref : Name) : Option Name :=
  if Lean.isReservedName env ref then none
  else match ref with
    | .str p s => if s.startsWith "_simp_" then some p else some ref
    | _ => some ref

def visitExprNeeds (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (selfTrans : Needs)
    (selfIdx : Nat) (k : NeedsKind) (e : Expr) (deps : Needs) : Needs :=
  Expr.foldConsts e deps fun c deps =>
    match getDepConstName? env c with
    | none => deps
    | some c =>
      match env.getModuleIdxFor? c with
      | none => deps
      | some j =>
        let k := { k with isMeta := k.isMeta && !isDeclMeta' env c }
        if j.toNat != selfIdx then
          let deps := deps.union k (Bitset.singleton j.toNat)
          (indirectUses.getD c #[]).foldl (init := deps) fun deps indMod =>
            if selfTrans.has k indMod.toNat then
              deps.union k (Bitset.singleton indMod.toNat)
            else deps
        else deps

def addExtraModUses (env : Environment) (needs : Needs) :
    List (Name × Bool × Bool) → Except String Needs
  | [] => .ok needs
  | (mod, isExported, isMeta) :: rest =>
    match env.getModuleIdx? mod with
    | some j =>
      addExtraModUses env (needs.union ⟨isExported, isMeta⟩ (Bitset.singleton j.toNat)) rest
    | none =>
      .error s!"loaded environment missing extra-use module {mod}"

def calcModuleNeeds (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (selfTrans : Needs)
    (i : Nat) : Except String Needs :=
  match env.header.moduleData[i]? with
  | none => .error s!"missing module data at index {i}"
  | some modData =>
    let needs := modData.constants.foldl (init := {}) fun needs ci =>
      let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
      let k : NeedsKind := ⟨pubCI?.isSome, isDeclMeta' env ci.name⟩
      let needs := visitExprNeeds env indirectUses selfTrans i k ci.type needs
      match ci.value? (allowOpaque := true) with
      | none => needs
      | some e =>
        let kv := if k.isMeta then k else
          if pubCI?.any (·.hasValue (allowOpaque := true)) then NeedsKind.pub else NeedsKind.priv
        visitExprNeeds env indirectUses selfTrans i kv e needs
    addExtraModUses env needs
      ((Lean.getExtraModUses env i).toList.map fun u => (u.module, u.isExported, u.isMeta))

def addRevPreserveNeeds (selfTrans : Needs) (revPreserve : Bitset) (modCount : Nat) (needs : Needs) : Needs :=
  (List.range modCount).foldl (init := needs) fun needs j =>
    if revPreserve.has j then
      NeedsKind.all.foldl (init := needs) fun needs k =>
        if selfTrans.has k j then
          needs.union { k with isExported := false } (Bitset.singleton j)
        else needs
    else needs

def collectModuleTransDeps (env : Environment) (transDeps : Array Needs) (t : Needs) :
    List Import → Except String Needs
  | [] => .ok t
  | imp :: rest =>
    match env.getModuleIdx? imp.module with
    | none => .error s!"loaded environment missing imported module {imp.module}"
    | some j =>
      match transDeps[j.toNat]? with
      | none => .error s!"non-topological module index {j.toNat} for import {imp.module}"
      | some depTrans =>
        collectModuleTransDeps env transDeps (addTransitiveImps t imp j.toNat depTrans) rest

def collectTransDepsAux (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (transDeps : Array Needs) (revPreserve : Bitset) :
    List Nat → Except String (Std.HashMap Name (Array ModuleIdx) × Array Needs × Bitset)
  | [] => .ok (indirectUses, transDeps, revPreserve)
  | i :: rest =>
    let indirectUses := (Lean.getIndirectModUses env i).foldl (init := indirectUses) fun acc e =>
      acc.alter e.declName fun prev => some ((prev.getD #[]).push i)
    let revPreserve :=
      if Lean.isExtraRevModUse env i then revPreserve.union (Bitset.singleton i) else revPreserve
    match env.header.moduleData[i]? with
    | none => .error s!"missing module data at index {i}"
    | some mod =>
      match collectModuleTransDeps env transDeps {} mod.imports.toList with
      | .error e => .error e
      | .ok t =>
        collectTransDepsAux env indirectUses (transDeps.push t) revPreserve rest

def collectTransDeps (env : Environment) :
    Except String (Std.HashMap Name (Array ModuleIdx) × Array Needs × Bitset) :=
  collectTransDepsAux env {} #[] Bitset.empty (List.range env.header.moduleData.size)

def collectImportCandidates (env : Environment) (transDeps : Array Needs) :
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
          let c := addTransitiveImps {} imp j.toNat depTrans
          if imp.module == `Init || imp.importAll then
            .ok (baseAvail.unionAll c, cands)
          else
            .ok (baseAvail, (j.toNat, imp, c) :: cands)

def checkClaimedModules (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (transDeps : Array Needs)
    (revPreserve : Bitset) (claimedSet : Std.HashSet Name)
    (observed : List UnusedImport) :
    List Nat → Except String (List UnusedImport)
  | [] => .ok observed
  | i :: rest =>
    match env.header.moduleNames[i]?, env.header.moduleData[i]?, transDeps[i]? with
    | some modName, some modData, some selfTrans =>
      if !claimedSet.contains modName || !modData.isModule then
        checkClaimedModules env indirectUses transDeps revPreserve claimedSet observed rest
      else
        match calcModuleNeeds env indirectUses selfTrans i with
        | .error e => .error e
        | .ok rawNeeds =>
          let needs := addRevPreserveNeeds selfTrans revPreserve env.header.moduleData.size rawNeeds
          match collectImportCandidates env transDeps modData.imports.toList with
          | .error e => .error e
          | .ok (baseAvail, cands) =>
            let sortedCands := (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)
            if !(baseAvail.unionAll (unionContribs sortedCands)).covers needs then
              .error s!"module {modName} has import needs not covered by its declared imports"
            else
              let redundant := greedyRedundant baseAvail needs sortedCands
              let entries := redundant.map fun imp =>
                { module := modName, imported := imp.module, isExported := imp.isExported, isMeta := imp.isMeta }
              checkClaimedModules env indirectUses transDeps revPreserve claimedSet (observed ++ entries) rest
    | _, _, _ =>
      .error s!"module header array mismatch at index {i}"

def collectUnusedImports (env : Environment) (claimed : List Name) : Except String (List UnusedImport) :=
  match collectTransDeps env with
  | .error e => .error e
  | .ok (indirectUses, transDeps, revPreserve) =>
    checkClaimedModules env indirectUses transDeps revPreserve (setOf claimed) []
      (List.range env.header.moduleData.size)

end Regula.UnusedImports
