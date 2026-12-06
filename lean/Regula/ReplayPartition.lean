module

public import Lean.Environment
public import Regula.Tables

public section

namespace Regula.ReplayPartition

open Lean (ConstantInfo ConstructorVal Declaration Expr InductiveType InductiveVal
  Name QuotVal RecursorVal)

inductive ReplayUnit where
  | decl (name : Name) (decl : Declaration) (deps : List Name)
  | induct (rep : Name) (all : List Name) (decl : Declaration)
      (ctors : List (Name × ConstructorVal))
      (recs : List (Name × RecursorVal))
      (deps : List Name)
  | quot (entries : List (Name × QuotVal)) (deps : List Name)

def ReplayUnit.key : ReplayUnit → Name
  | .decl n _ _ => n
  | .induct rep _ _ _ _ _ => rep
  | .quot _ _ => `Quot

def ReplayUnit.deps : ReplayUnit → List Name
  | .decl _ _ ds => ds
  | .induct _ _ _ _ _ ds => ds
  | .quot _ ds => ds

def quotCompanions : List Name :=
  [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def quotOwnedNames (entries : List (Name × QuotVal)) : List Name :=
  let entryNames := entries.map (·.1)
  entryNames ++ quotCompanions.filter (!entryNames.contains ·)

def ReplayUnit.ownedNames : ReplayUnit → List Name
  | .decl n _ _ => [n]
  | .induct _ all _ ctors recs _ => all ++ ctors.map (·.1) ++ recs.map (·.1)
  | .quot entries _ => quotOwnedNames entries

def ReplayUnit.isDecl : ReplayUnit → Bool
  | .decl .. => true
  | _ => false

structure Batch where
  unitIndices : Array Nat

structure ReplayPlan where
  units : Array ReplayUnit
  owner : Std.HashMap Name Nat
  order : Array Nat
  batches : Array Batch

inductive ReplayFailure where
  | message (msg : String)
  | kernel (name : Name) (ex : Lean.Kernel.Exception)

def nameLt (a b : Name) : Bool :=
  Name.quickCmp a b == .lt

def nameLe (a b : Name) : Bool :=
  Name.quickCmp a b != .gt

def qsortSmall {α : Type} (xs : Array α) (lt : α → α → Bool) : Array α :=
  if xs.size ≤ 1 then xs else xs.qsort lt

def isSafeReplayable (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !ci.isPartial

def exprDeps (e : Expr) : List Name :=
  e.getUsedConstants.toList

def infoDeps (ci : ConstantInfo) : List Name :=
  exprDeps ci.type ++ match ci.value? (allowOpaque := true) with
    | some v => exprDeps v
    | none => []

def safeEntries (constants : Std.HashMap Name ConstantInfo) :
    Except String (Array (Name × ConstantInfo)) := do
  let raw := constants.toList.filter fun (_, ci) => isSafeReplayable ci
  let sorted := raw.mergeSort fun a b => nameLe a.1 b.1
  sorted.foldlM (init := #[]) fun acc pair =>
    if pair.2.name == pair.1 then
      .ok (acc.push pair)
    else
      .error s!"replay constant key {pair.1} disagrees with declaration name {pair.2.name}"

def collectCtorTypes (safeMap : Std.HashMap Name ConstantInfo) (tName : Name)
    (ctorNames : List Name) :
    Except String (Array Lean.Constructor × Array (Name × ConstructorVal) × Array Name) :=
  ctorNames.foldlM (init := (#[], #[], #[])) fun (ctors, allCtors, deps) cName =>
    match (safeMap[cName]? : Option ConstantInfo) with
    | some (.ctorInfo cv) =>
      if cv.induct != tName then
        .error s!"constructor {cName} does not belong to inductive {tName}"
      else
        let deps' := cv.type.getUsedConstants.foldl (init := deps) Array.push
        .ok (ctors.push { name := cv.name, type := cv.type }, allCtors.push (cName, cv), deps')
    | _ => .error s!"missing or invalid constructor {cName} for inductive {tName}"

def buildInductUnit (safeMap : Std.HashMap Name ConstantInfo)
    (recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)))
    (iv : InductiveVal) : Except String ReplayUnit :=
  match iv.all with
  | [] => .error s!"inductive {iv.name} has empty mutual block"
  | rep :: _ =>
    if !iv.all.contains iv.name then
      .error s!"inductive {iv.name} is absent from its mutual block"
    else do
      let (indTypes, allCtors, rawDeps) ←
        iv.all.foldlM (init := (#[], #[], #[])) fun (inds, ctorsAcc, depsAcc) tName =>
          match safeMap[tName]? with
          | some (.inductInfo ti) =>
            if ti.all != iv.all || ti.levelParams != iv.levelParams ||
                ti.numParams != iv.numParams then
              .error s!"inconsistent mutual inductive block at {tName}"
            else do
              let deps1 := ti.type.getUsedConstants.foldl (init := depsAcc) Array.push
              let (tCtors, tAllCtors, deps2) ← collectCtorTypes safeMap tName ti.ctors
              let ctorsAcc' := tAllCtors.foldl (init := ctorsAcc) Array.push
              let deps3 := deps2.foldl (init := deps1) Array.push
              .ok (inds.push { name := ti.name, type := ti.type, ctors := tCtors.toList },
                ctorsAcc', deps3)
          | _ => .error s!"missing or invalid inductive {tName} in mutual block {rep}"
      let recs := (recsByAll.getD iv.all #[]).toList.mergeSort fun a b => nameLe a.1 b.1
      let ctorsList := allCtors.toList
      let owned := Regula.Closed.setOf (iv.all ++ ctorsList.map (·.1) ++ recs.map (·.1))
      let extDeps := rawDeps.toList.filter (!owned.contains ·)
      let decl := Declaration.inductDecl iv.levelParams iv.numParams indTypes.toList false
      .ok (.induct rep iv.all decl ctorsList recs extDeps)

def entryDepsOf (pair : Name × ConstantInfo) : List Name :=
  match pair.2 with
  | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ => infoDeps pair.2
  | _ => []

def collectUnitStep (safeMap : Std.HashMap Name ConstantInfo)
    (recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)))
    (st : Array ReplayUnit × Std.HashSet Name) (k : Name) (ci : ConstantInfo) (deps : List Name) :
    Except String (Array ReplayUnit × Std.HashSet Name) :=
  let (acc, seenReps) := st
  match ci with
  | .axiomInfo v => .ok (acc.push (.decl k (.axiomDecl v) deps), seenReps)
  | .defnInfo v => .ok (acc.push (.decl k (.defnDecl v) deps), seenReps)
  | .thmInfo v => .ok (acc.push (.decl k (.thmDecl v) deps), seenReps)
  | .opaqueInfo v => .ok (acc.push (.decl k (.opaqueDecl v) deps), seenReps)
  | .inductInfo iv =>
    match iv.all with
    | [] => .error s!"inductive {k} has empty mutual block"
    | rep :: _ =>
      if seenReps.contains rep then
        match safeMap[rep]? with
        | some (.inductInfo repIv) =>
          if repIv.all == iv.all && repIv.all.contains k then
            .ok (acc, seenReps)
          else
            .error s!"inconsistent mutual inductive block at {k}"
        | _ => .error s!"missing or invalid inductive {rep} in mutual block"
      else do
        let u ← buildInductUnit safeMap recsByAll iv
        .ok (acc.push u, seenReps.insert rep)
  | .ctorInfo cv =>
    match safeMap[cv.induct]? with
    | some (.inductInfo iv) =>
      if iv.ctors.contains k then
        .ok (acc, seenReps)
      else
        .error s!"orphan constructor {k} not listed by inductive {cv.induct}"
    | _ => .error s!"no inductive {cv.induct} for constructor {k}"
  | .recInfo rv =>
    match rv.all with
    | rep :: _ =>
      match safeMap[rep]? with
      | some (.inductInfo iv) =>
        if iv.all == rv.all then
          .ok (acc, seenReps)
        else
          .error s!"recursor {k} mutual block disagrees with inductive {rep}"
      | _ => .error s!"no inductive block {rep} for recursor {k}"
    | [] => .error s!"recursor {k} has empty mutual block"
  | .quotInfo _ => .ok (acc, seenReps)

theorem collectUnitStep_entryDepsOf (safeMap : Std.HashMap Name ConstantInfo)
    (recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)))
    (st : Array ReplayUnit × Std.HashSet Name) (k : Name) (ci : ConstantInfo) :
    collectUnitStep safeMap recsByAll st k ci (entryDepsOf (k, ci)) =
      collectUnitStep safeMap recsByAll st k ci (infoDeps ci) := by
  cases ci <;> rfl

def collectUnitsGo (safeMap : Std.HashMap Name ConstantInfo)
    (recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)))
    (entries : Array (Name × ConstantInfo)) (depsByEntry : Array (List Name)) :
    Nat → Nat → Array ReplayUnit × Std.HashSet Name →
    Except String (Array ReplayUnit × Std.HashSet Name)
  | 0, _, st => .ok st
  | fuel + 1, idx, st =>
    if h : idx < entries.size then
      let (k, ci) := entries[idx]
      let deps := depsByEntry.getD idx (infoDeps ci)
      match collectUnitStep safeMap recsByAll st k ci deps with
      | .error e => .error e
      | .ok st' => collectUnitsGo safeMap recsByAll entries depsByEntry fuel (idx + 1) st'
    else .ok st

theorem collectUnitsGo_eq_foldlM (safeMap : Std.HashMap Name ConstantInfo)
    (recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)))
    (entries : Array (Name × ConstantInfo)) :
    ∀ (fuel idx : Nat) (st : Array ReplayUnit × Std.HashSet Name),
      idx + fuel = entries.size →
      collectUnitsGo safeMap recsByAll entries (entries.map entryDepsOf) fuel idx st =
        (entries.toList.drop idx).foldlM (init := st) fun acc pair =>
          collectUnitStep safeMap recsByAll acc pair.1 pair.2 (infoDeps pair.2)
  | 0, idx, st, hsum => by
    have hge : entries.toList.length ≤ idx := by simp; omega
    rw [List.drop_eq_nil_of_le hge]
    rfl
  | fuel + 1, idx, st, hsum => by
    have hidx : idx < entries.size := by omega
    have hdrop : entries.toList.drop idx = entries[idx] :: entries.toList.drop (idx + 1) := by
      rw [← List.getElem_cons_drop (i := idx) (by simpa using hidx)]
      rfl
    unfold collectUnitsGo
    simp only [hidx, ↓reduceDIte]
    have hget : (entries.map entryDepsOf).getD idx (infoDeps entries[idx].2) =
        entryDepsOf entries[idx] := by
      simp [Array.getD, hidx]
    rw [hget, collectUnitStep_entryDepsOf, hdrop, List.foldlM_cons]
    simp only [bind, Except.bind]
    cases collectUnitStep safeMap recsByAll st entries[idx].1 entries[idx].2 (infoDeps entries[idx].2) with
    | error e => rfl
    | ok st' => exact collectUnitsGo_eq_foldlM safeMap recsByAll entries fuel (idx + 1) st' (by omega)

def collectUnitsSeq (constants : Std.HashMap Name ConstantInfo) :
    Except String (Array ReplayUnit × Std.HashMap Name Nat) := do
  let entries ← safeEntries constants
  let safeMap : Std.HashMap Name ConstantInfo :=
    entries.foldl (init := {}) fun m (k, ci) => m.insert k ci
  let recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)) :=
    entries.foldl (init := {}) fun m (k, ci) =>
      match ci with
      | .recInfo rv => m.insert rv.all ((m.getD rv.all #[]).push (k, rv))
      | _ => m
  let quotEntries : Array (Name × QuotVal) :=
    entries.foldl (init := #[]) fun acc (k, ci) =>
      match ci with
      | .quotInfo qv => acc.push (k, qv)
      | _ => acc
  let (units0, _) ←
    entries.foldlM (init := (#[], ({} : Std.HashSet Name))) fun acc (k, ci) =>
      collectUnitStep safeMap recsByAll acc k ci (infoDeps ci)
  let units1 := if quotEntries.isEmpty then units0 else units0.push (.quot quotEntries.toList [`Eq])
  let sortedUnits := (units1.toList.mergeSort fun a b => nameLe a.key b.key).toArray
  let owner ←
    sortedUnits.zipIdx.foldlM (init := ({} : Std.HashMap Name Nat)) fun m (u, idx) =>
      u.ownedNames.foldlM (init := m) fun m' n =>
        if m'.contains n then
          .error s!"duplicate unit ownership for constant {n}"
        else
          .ok (m'.insert n idx)
  .ok (sortedUnits, owner)

def collectUnits (constants : Std.HashMap Name ConstantInfo) :
    Except String (Array ReplayUnit × Std.HashMap Name Nat) := do
  let entries ← safeEntries constants
  let safeMap : Std.HashMap Name ConstantInfo :=
    entries.foldl (init := {}) fun m (k, ci) => m.insert k ci
  let recsByAll : Std.HashMap (List Name) (Array (Name × RecursorVal)) :=
    entries.foldl (init := {}) fun m (k, ci) =>
      match ci with
      | .recInfo rv => m.insert rv.all ((m.getD rv.all #[]).push (k, rv))
      | _ => m
  let quotEntries : Array (Name × QuotVal) :=
    entries.foldl (init := #[]) fun acc (k, ci) =>
      match ci with
      | .quotInfo qv => acc.push (k, qv)
      | _ => acc
  let depsByEntry := Regula.Closed.mapArrayPar 2048 entryDepsOf entries
  let (units0, _) ← collectUnitsGo safeMap recsByAll entries depsByEntry entries.size 0 (#[], {})
  let units1 := if quotEntries.isEmpty then units0 else units0.push (.quot quotEntries.toList [`Eq])
  let sortedUnits := (units1.toList.mergeSort fun a b => nameLe a.key b.key).toArray
  let owner ←
    sortedUnits.zipIdx.foldlM (init := ({} : Std.HashMap Name Nat)) fun m (u, idx) =>
      u.ownedNames.foldlM (init := m) fun m' n =>
        if m'.contains n then
          .error s!"duplicate unit ownership for constant {n}"
        else
          .ok (m'.insert n idx)
  .ok (sortedUnits, owner)

theorem collectUnits_eq_seq (constants : Std.HashMap Name ConstantInfo) :
    collectUnits constants = collectUnitsSeq constants := by
  unfold collectUnits collectUnitsSeq
  simp only [bind, Except.bind]
  cases safeEntries constants with
  | error e => rfl
  | ok entries =>
    dsimp only
    rw [Regula.Closed.mapArrayPar_eq_map, collectUnitsGo_eq_foldlM _ _ entries entries.size 0 _ (by omega)]
    simp only [List.drop_zero, ← Array.foldlM_toList]

def unitOf (owner : Std.HashMap Name Nat) (units : Array ReplayUnit) (k : Name) : Option Nat :=
  match owner[k]? with
  | some u =>
    match units[u]? with
    | some unit => if unit.ownedNames.contains k then some u else none
    | none => none
  | none => none

def safeCovered (constants : Std.HashMap Name ConstantInfo) (owner : Std.HashMap Name Nat)
    (units : Array ReplayUnit) : Bool :=
  constants.toList.all fun (k, ci) =>
    !isSafeReplayable ci || (ci.name == k && (unitOf owner units k).isSome)

def ownersUnique (owner : Std.HashMap Name Nat) (units : Array ReplayUnit) : Bool :=
  (List.range units.size).all fun u =>
    match units[u]? with
    | some unit => unit.ownedNames.all fun k => owner[k]? == some u
    | none => false

def unitDeps (units : Array ReplayUnit) (owner : Std.HashMap Name Nat) (u : Nat) : List Nat :=
  match units[u]? with
  | none => []
  | some unit =>
    let (_, out) := unit.deps.foldl (init := (({} : Std.HashSet Nat), #[])) fun (seen, acc) d =>
      match owner[d]? with
      | some du =>
        if seen.contains du then (seen, acc) else (seen.insert du, acc.push du)
      | none => (seen, acc)
    out.toList

def buildRank (n : Nat) (order : Array Nat) : Array Nat :=
  (List.range order.size).foldl (init := Array.replicate n n) fun r pos =>
    match order[pos]? with
    | some u => r.setIfInBounds u pos
    | none => r

def validateOrder (n : Nat) (depsOf : Nat → List Nat) (order : Array Nat) : Option (Array Nat) :=
  if order.size != n then
    none
  else
    let rank := buildRank n order
    let covers := (List.range n).all fun u =>
      match rank[u]? with
      | some pos => order[pos]? == some u
      | none => false
    let uniquePos := (List.range order.size).all fun pos =>
      match order[pos]? with
      | some u => rank[u]? == some pos
      | none => false
    let acyclic := (List.range order.size).all fun pos =>
      match order[pos]? with
      | some u =>
        (depsOf u).all fun dep =>
          dep < n && match rank[dep]? with
            | some dPos => dPos < pos
            | none => false
      | none => false
    if covers && uniquePos && acyclic then some rank else none

def sortUnitIds (units : Array ReplayUnit) (xs : Array Nat) : Array Nat :=
  qsortSmall xs fun a b =>
    match units[a]?, units[b]? with
    | some ua, some ub => nameLt ua.key ub.key
    | _, _ => a < b

def kahnGo (units : Array ReplayUnit) (succs : Array (List Nat)) (priority : Std.HashSet Nat) :
    Nat → Array Nat → Array Nat → Array Nat → Array Nat → Array Nat
  | 0, _, _, _, out => out
  | fuel + 1, inDeg, prioReady, normReady, out =>
    let (wave, nextPrio0, nextNorm0) :=
      if !prioReady.isEmpty then (sortUnitIds units prioReady, #[], normReady)
      else (sortUnitIds units normReady, #[], #[])
    if wave.isEmpty then
      out
    else
      let (inDeg', out', nextPrio, nextNorm) :=
        wave.foldl (init := (inDeg, out, nextPrio0, nextNorm0)) fun (deg, acc, pr, nr) u =>
          let (deg', pr', nr') := (succs.getD u []).foldl (init := (deg, pr, nr)) fun (d, p, n) v =>
            let nv := d.getD v 0 - 1
            let d' := d.setIfInBounds v nv
            if nv == 0 then
              if priority.contains v then (d', p.push v, n) else (d', p, n.push v)
            else
              (d', p, n)
          (deg', acc.push u, pr', nr')
      kahnGo units succs priority fuel inDeg' nextPrio nextNorm out'

def kahnWaves (units : Array ReplayUnit) (depsOf : Nat → List Nat)
    (succs : Array (List Nat)) (priority : Std.HashSet Nat) : Array Nat :=
  let inDeg0 := (List.range units.size).foldl (init := Array.replicate units.size 0) fun arr u =>
    arr.setIfInBounds u (depsOf u).length
  let (p0, n0) := (List.range units.size).foldl (init := (#[], #[])) fun (pr, nr) u =>
    if inDeg0.getD u 1 == 0 then
      if priority.contains u then (pr.push u, nr) else (pr, nr.push u)
    else
      (pr, nr)
  kahnGo units succs priority (units.size + 1) inDeg0 p0 n0 #[]

def backReach (depsOf : Nat → List Nat) : Nat → Std.HashSet Nat → List Nat → Std.HashSet Nat
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | k + 1, seen, u :: rest =>
    if seen.contains u then backReach depsOf k seen rest
    else backReach depsOf k (seen.insert u) (depsOf u ++ rest)

def defaultBatchSize : Nat := 16

def isDeclUnit (units : Array ReplayUnit) (u : Nat) : Bool :=
  match units[u]? with
  | some unit => unit.isDecl
  | none => false

def buildBatchesGo (units : Array ReplayUnit) (cap : Nat) :
    List Nat → Array Batch → Array Nat → Array Batch
  | [], done, cur => if cur.isEmpty then done else done.push ⟨cur⟩
  | u :: rest, done, cur =>
    if isDeclUnit units u then
      let cur' := cur.push u
      if cap ≤ cur'.size then
        buildBatchesGo units cap rest (done.push ⟨cur'⟩) #[]
      else
        buildBatchesGo units cap rest done cur'
    else
      let done' := if cur.isEmpty then done else done.push ⟨cur⟩
      buildBatchesGo units cap rest done' #[]

def buildBatches (units : Array ReplayUnit) (order : Array Nat) (batchSize : Nat) : Array Batch :=
  buildBatchesGo units (max 1 batchSize) order.toList #[] #[]

def buildPlanWithBatchSizeSeq (constants : Std.HashMap Name ConstantInfo) (batchSize : Nat) :
    Except String ReplayPlan := do
  let (units, owner) ← collectUnitsSeq constants
  if !safeCovered constants owner units || !ownersUnique owner units then
    .error "replay partition did not cover every safe constant uniquely"
  else
    let depsArr : Array (List Nat) := (Array.range units.size).map (unitDeps units owner)
    let depsOf (u : Nat) : List Nat := depsArr.getD u []
    let succs := (List.range units.size).foldl (init := Array.replicate units.size []) fun s u =>
      (depsOf u).foldl (init := s) fun s' d => s'.setIfInBounds d (u :: s'.getD d [])
    let kernelSeeds := (Regula.Closed.Input.kernelNames ++ [`Eq, `Quot]).filterMap (owner[·]?)
    let kernelWeight := (depsArr.map (·.length)).toList.sum
    let kernelPrefix := backReach depsOf (kernelSeeds.length + kernelWeight) {} kernelSeeds
    let order := kahnWaves units depsOf succs kernelPrefix
    match validateOrder units.size depsOf order with
    | none => .error "cyclic or incomplete dependency graph in replay constants"
    | some _ => .ok { units, owner, order, batches := buildBatches units order batchSize }

def buildPlanWithBatchSize (constants : Std.HashMap Name ConstantInfo) (batchSize : Nat) :
    Except String ReplayPlan := do
  let (units, owner) ← collectUnits constants
  if !safeCovered constants owner units || !ownersUnique owner units then
    .error "replay partition did not cover every safe constant uniquely"
  else
    let depsArr : Array (List Nat) :=
      Regula.Closed.mapArrayPar 2048 (unitDeps units owner) (Array.range units.size)
    let depsOf (u : Nat) : List Nat := depsArr.getD u []
    let succs := (List.range units.size).foldl (init := Array.replicate units.size []) fun s u =>
      (depsOf u).foldl (init := s) fun s' d => s'.setIfInBounds d (u :: s'.getD d [])
    let kernelSeeds := (Regula.Closed.Input.kernelNames ++ [`Eq, `Quot]).filterMap (owner[·]?)
    let kernelWeight := (depsArr.map (·.length)).toList.sum
    let kernelPrefix := backReach depsOf (kernelSeeds.length + kernelWeight) {} kernelSeeds
    let order := kahnWaves units depsOf succs kernelPrefix
    match validateOrder units.size depsOf order with
    | none => .error "cyclic or incomplete dependency graph in replay constants"
    | some _ => .ok { units, owner, order, batches := buildBatches units order batchSize }

def buildPlan (constants : Std.HashMap Name ConstantInfo) : Except String ReplayPlan :=
  buildPlanWithBatchSize constants defaultBatchSize

theorem buildPlanWithBatchSize_eq_seq (constants : Std.HashMap Name ConstantInfo) (batchSize : Nat) :
    buildPlanWithBatchSize constants batchSize = buildPlanWithBatchSizeSeq constants batchSize := by
  unfold buildPlanWithBatchSize buildPlanWithBatchSizeSeq
  simp only [bind, Except.bind, collectUnits_eq_seq]
  cases collectUnitsSeq constants with
  | error e => rfl
  | ok res =>
    rcases res with ⟨units, owner⟩
    dsimp only
    split
    · rfl
    · simp only [Regula.Closed.mapArrayPar_eq_map]

def checkExpectedCtor (env : Lean.Kernel.Environment) (p : Name × ConstructorVal) :
    Except ReplayFailure Unit :=
  match env.find? p.1 with
  | some (.ctorInfo actual) =>
    if actual == p.2 then .ok () else .error (.message s!"Invalid constructor {p.1}")
  | _ => .error (.message s!"No such constructor {p.1}")

def checkExpectedRec (env : Lean.Kernel.Environment) (p : Name × RecursorVal) :
    Except ReplayFailure Unit :=
  match env.find? p.1 with
  | some (.recInfo actual) =>
    if actual == p.2 then .ok () else .error (.message s!"Invalid recursor {p.1}")
  | _ => .error (.message s!"No such recursor {p.1}")

def checkExpectedQuot (env : Lean.Kernel.Environment) (p : Name × QuotVal) :
    Except ReplayFailure Unit :=
  match env.find? p.1 with
  | some (.quotInfo actual) =>
    if actual == p.2 then .ok () else .error (.message s!"Invalid quotient constant {p.1}")
  | _ => .error (.message s!"No such quotient constant {p.1}")

def replayMaxHeartbeats : USize := 50000000

def replayMaxRecDepth : USize := 65536

def verifyBatch (env0 : Lean.Kernel.Environment) (units : Array ReplayUnit) (batch : Batch)
    (cancelTk? : Option IO.CancelToken := none) :
    Except ReplayFailure Unit := do
  let _ ← batch.unitIndices.foldlM (init := env0) fun env u =>
    match (units[u]? : Option ReplayUnit) with
    | some (.decl name d _) =>
      match env.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? with
      | .ok env' => .ok env'
      | .error ex => .error (.kernel name ex)
    | _ => .error (.message s!"non-decl unit index {u} in replay batch")
  .ok ()

def shardSelects (shardIdx shardCount batchIdx : Nat) : Bool :=
  shardCount > 0 && batchIdx % shardCount == shardIdx

def selectShardWork (shardIdx shardCount : Nat)
    (work : Array (Lean.Kernel.Environment × Batch)) :
    Array (Lean.Kernel.Environment × Batch) :=
  work.zipIdx.foldl (init := #[]) fun acc (item, idx) =>
    if shardSelects shardIdx shardCount idx then acc.push item else acc

structure SpineState where
  env : Lean.Kernel.Environment
  selected : Array (Lean.Kernel.Environment × Batch)
  batchCursor : Nat
  inBatch : Bool
  batchStartEnv : Lean.Kernel.Environment
  curCount : Nat

def stepSpine (plan : ReplayPlan) (cancelTk? : Option IO.CancelToken) (st : SpineState) (u : Nat) :
    Except ReplayFailure SpineState :=
  match plan.units[u]? with
  | none => .error (.message s!"internal replay unit index {u} out of bounds")
  | some (.decl name d _) =>
    let st0 :=
      if st.inBatch then st
      else { st with inBatch := true, batchStartEnv := st.env, curCount := 0 }
    match plan.batches[st0.batchCursor]? with
    | none => .error (.message s!"internal replay batch cursor {st0.batchCursor} out of bounds")
    | some b =>
      if b.unitIndices[st0.curCount]? != some u then
        .error (.message s!"replay batch {st0.batchCursor} disagrees with order at unit {u}")
      else
        match st0.env.addDeclWithoutChecking d with
        | .error ex => .error (.kernel name ex)
        | .ok env' =>
          let nextCount := st0.curCount + 1
          if nextCount == b.unitIndices.size then
            .ok {
              env := env'
              selected := st0.selected.push (st0.batchStartEnv, b)
              batchCursor := st0.batchCursor + 1
              inBatch := false
              batchStartEnv := st0.batchStartEnv
              curCount := 0
            }
          else
            .ok { st0 with env := env', curCount := nextCount }
  | some (.induct rep _ d ctors recs _) =>
    if st.inBatch then
      .error (.message s!"unclosed replay batch before inductive {rep}")
    else
      match st.env.addDeclCore replayMaxHeartbeats replayMaxRecDepth d cancelTk? with
      | .error ex => .error (.kernel rep ex)
      | .ok env' => do
        let _ ← ctors.foldlM (init := ()) fun () p => checkExpectedCtor env' p
        let _ ← recs.foldlM (init := ()) fun () p => checkExpectedRec env' p
        .ok { st with env := env' }
  | some (.quot entries _) =>
    if st.inBatch then
      .error (.message "unclosed replay batch before Quot")
    else
      match st.env.addDeclCore replayMaxHeartbeats replayMaxRecDepth .quotDecl cancelTk? with
      | .error ex => .error (.kernel `Quot ex)
      | .ok env' => do
        let _ ← entries.foldlM (init := ()) fun () p => checkExpectedQuot env' p
        .ok { st with env := env' }

def buildSpine (emptyEnv : Lean.Kernel.Environment) (plan : ReplayPlan)
    (cancelTk? : Option IO.CancelToken := none) :
    Except ReplayFailure (Array (Lean.Kernel.Environment × Batch)) := do
  let init : SpineState := {
    env := emptyEnv
    selected := #[]
    batchCursor := 0
    inBatch := false
    batchStartEnv := emptyEnv
    curCount := 0
  }
  let fin ← plan.order.foldlM (init := init) (stepSpine plan cancelTk?)
  if fin.inBatch || fin.batchCursor != plan.batches.size then
    .error (.message "replay spine did not cover every planned batch")
  else
    .ok fin.selected

end Regula.ReplayPartition
