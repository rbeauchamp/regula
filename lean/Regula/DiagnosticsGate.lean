module

public import Lean.Environment
import Lean.Elab.Import
import Lean.ExtraModUses

public section

namespace Regula.DiagnosticsGate

def fullVariable : String := "REGULA_FULL"

def proofVariable : String := "REGULA_PROOF"

def shardVariable : String := "REGULA_SHARD"

def receiptOutVariable : String := "REGULA_RECEIPT_OUT"

def builtModulesVariable : String := "REGULA_BUILT_MODULES"

def requiredModulesTarget : String := "@/RegulaSpecification:modules"

def requiredGateFile : String := "RequiredGate.lean"

def builtModulesFileName : String := "specification-built-modules.json"

def noCommentsVersion : String := "v0.7.0"

def noCommentsRemoteBaseRef : String := "refs/remotes/origin/main"

def noCommentsLocalBaseRef : String := "refs/heads/main"

def noCommentsArgs (baseRef : String) : List String := ["check", "--base-ref", baseRef]

inductive NoCommentsTarget where
  | darwinArm64
  | linuxX86_64
  deriving DecidableEq, Repr

def NoCommentsTarget.asset : NoCommentsTarget → String
  | .darwinArm64 => "no-comments-darwin-arm64"
  | .linuxX86_64 => "no-comments-linux-x86_64"

def NoCommentsTarget.sha256 : NoCommentsTarget → String
  | .darwinArm64 => "071190b3c7fde9653ae7013492339f6a85f694da7357b8da3dc3a7671917d63a"
  | .linuxX86_64 => "d0edc7d21059a0e9607c55cb6492825e8cb88cc0f3984f357f490369dcbb7fe9"

def NoCommentsTarget.url (t : NoCommentsTarget) : String :=
  s!"https://github.com/rbeauchamp/lean-no-comments/releases/download/{noCommentsVersion}/{t.asset}"

def hostNoCommentsTarget? : Option NoCommentsTarget :=
  if System.Platform.isOSX && System.Platform.target.startsWith "arm64-" then
    some .darwinArm64
  else if !System.Platform.isOSX && System.Platform.isLinux && System.Platform.target.startsWith "x86_64-" then
    some .linuxX86_64
  else
    none

def executableRight : IO.FileRight where
  user := { read := true, write := true, execution := true }
  group := { read := true, execution := true }
  other := { read := true, execution := true }

def pathParts (p : System.FilePath) : List String :=
  p.normalize.components.filter fun c => c != "" && c != "."

def samePath (a b : System.FilePath) : Bool :=
  a.isAbsolute == b.isAbsolute && pathParts a == pathParts b

def isSingleFileLine (cs : List Char) : Bool :=
  match cs.reverse with
  | '\n' :: rname => !rname.isEmpty && !rname.contains '\n'
  | _ => false

def sha256Request (target : NoCommentsTarget) (path : System.FilePath) : IO.Process.SpawnArgs :=
  match target with
  | .darwinArm64 => { cmd := "shasum", args := #["-a", "256", "--", path.toString], stdin := .null }
  | .linuxX86_64 => { cmd := "sha256sum", args := #["--", path.toString], stdin := .null }

def sha256Matches (expected : String) (out : IO.Process.Output) : Bool :=
  let cs := out.stdout.toList
  let pref := (expected ++ "  ").toList
  out.exitCode == 0 &&
    ((pref.isPrefixOf cs && isSingleFileLine (cs.drop pref.length)) ||
     (('\\' :: pref).isPrefixOf cs && isSingleFileLine (cs.drop (pref.length + 1))))

def verifySha256 (target : NoCommentsTarget) (path : System.FilePath) : IO Unit := do
  let out ← IO.Process.output (sha256Request target path)
  if sha256Matches target.sha256 out then
    pure ()
  else
    throw <| IO.userError s!"local gate: SHA-256 verification failed for {path} (expected {target.sha256})"

def symlinkType? (p : System.FilePath) : IO (Option IO.FS.FileType) :=
  try
    let m ← p.symlinkMetadata
    pure (some m.type)
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e

def requireExactRealPath (label : String) (p : System.FilePath) : IO System.FilePath := do
  let real ← IO.FS.realPath p
  if samePath real p then
    pure real
  else
    throw <| IO.userError s!"local gate: {label} resolves outside expected location: {p} -> {real}"

def ensureSubdir (parent : System.FilePath) (name : String) : IO System.FilePath := do
  let p := parent / name
  match ← symlinkType? p with
  | some .dir => requireExactRealPath "cache directory" p
  | some _ =>
    throw <| IO.userError s!"local gate: cache directory component is not a directory: {p}"
  | none =>
    try
      IO.FS.createDir p
    catch e =>
      match ← symlinkType? p with
      | some .dir => pure ()
      | _ => throw e
    requireExactRealPath "cache directory" p

def ensureNoCommentsCacheDir : IO System.FilePath := do
  let root ← IO.FS.realPath "."
  let d1 ← ensureSubdir root ".cache"
  let d2 ← ensureSubdir d1 "no-comments"
  ensureSubdir d2 noCommentsVersion

def stageNoComments (target : NoCommentsTarget) (cachePath tmpPath : System.FilePath) : IO Unit := do
  IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})"
  (← IO.getStdout).flush
  let out ← IO.Process.output {
    cmd := "curl"
    args := #["-fsSL", "--retry", "3", "--retry-delay", "2", "-o", tmpPath.toString, target.url]
    stdin := .null
  }
  if out.exitCode != 0 then
    throw <| IO.userError s!"local gate: failed to download {target.url}: {out.stderr.trimAscii.toString}"
  else
    let tmpMeta ← tmpPath.symlinkMetadata
    if tmpMeta.type != .file then
      throw <| IO.userError s!"local gate: downloaded file is not a regular file: {tmpPath}"
    else
      let realTmp ← requireExactRealPath "downloaded file" tmpPath
      verifySha256 target realTmp
      IO.setAccessRights realTmp executableRight
      IO.FS.rename realTmp cachePath

def downloadNoComments (target : NoCommentsTarget) (cacheDir : System.FilePath) : IO System.FilePath := do
  let cachePath := cacheDir / target.asset
  let pid ← IO.Process.getPID
  let tmpPath := cacheDir / s!"{target.asset}.download.{pid}"
  match ← symlinkType? tmpPath with
  | some .file => IO.FS.removeFile tmpPath
  | some _ =>
    throw <| IO.userError s!"local gate: download staging path is not a regular file: {tmpPath}"
  | none => pure ()
  try
    stageNoComments target cachePath tmpPath
  finally
    match ← symlinkType? tmpPath with
    | some .file => IO.FS.removeFile tmpPath
    | _ => pure ()
  pure cachePath

def resolveCachedNoCommentsBin (target : NoCommentsTarget) : IO System.FilePath := do
  let cacheDir ← ensureNoCommentsCacheDir
  let cachePath := cacheDir / target.asset
  match ← symlinkType? cachePath with
  | some .file => requireExactRealPath "cache path" cachePath
  | some _ =>
    throw <| IO.userError s!"local gate: cache path is not a regular file: {cachePath}"
  | none =>
    downloadNoComments target cacheDir

def resolveNoCommentsBin (target : NoCommentsTarget) : IO System.FilePath := do
  match ← IO.getEnv "NO_COMMENTS_BIN" with
  | some raw =>
    if raw == "" then
      throw <| IO.userError "local gate: NO_COMMENTS_BIN is empty"
    else
      pure (System.FilePath.mk raw)
  | none =>
    resolveCachedNoCommentsBin target

def gitShowRefRequest (fullRef : String) : IO.Process.SpawnArgs where
  cmd := "git"
  args := #["show-ref", "--verify", "--quiet", fullRef]
  cwd := some (System.FilePath.mk ".")
  stdin := .null

def gitRevParseCommitRequest (fullRef : String) : IO.Process.SpawnArgs where
  cmd := "git"
  args := #["rev-parse", "--verify", "--quiet", fullRef ++ "^{commit}"]
  cwd := some (System.FilePath.mk ".")
  stdin := .null

def hasCommitRef (fullRef : String) : IO Bool := do
  let showOut ← IO.Process.output (gitShowRefRequest fullRef)
  if showOut.exitCode != 0 then
    pure false
  else
    let revOut ← IO.Process.output (gitRevParseCommitRequest fullRef)
    pure (revOut.exitCode == 0)

def resolveNoCommentsBaseRef : IO String := do
  if ← hasCommitRef noCommentsRemoteBaseRef then
    pure noCommentsRemoteBaseRef
  else if ← hasCommitRef noCommentsLocalBaseRef then
    pure noCommentsLocalBaseRef
  else
    throw <| IO.userError
      s!"local gate: neither '{noCommentsRemoteBaseRef}' nor '{noCommentsLocalBaseRef}' exists as a commit"

def noCommentsRequest (bin : System.FilePath) (baseRef : String) : IO.Process.SpawnArgs where
  cmd := bin.toString
  args := (noCommentsArgs baseRef).toArray
  cwd := some (System.FilePath.mk ".")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none),
    ("LAKE_ARTIFACT_CACHE", some "false"), (fullVariable, none), (proofVariable, none),
    (shardVariable, none), (receiptOutVariable, none), (builtModulesVariable, none)]

def announceNoComments (baseRef : String) : IO Unit := do
  IO.println s!"local gate: no-comments {" ".intercalate (noCommentsArgs baseRef)} (in .)"
  (← IO.getStdout).flush

def runNoCommentsStep (bin : System.FilePath) (baseRef : String) : IO UInt32 := do
  let child ← IO.Process.spawn (noCommentsRequest bin baseRef)
  child.wait

def runNoComments : IO UInt32 := do
  match hostNoCommentsTarget? with
  | none =>
    throw <| IO.userError s!"local gate: unsupported platform for no-comments {noCommentsVersion}: {System.Platform.target}"
  | some target =>
    let baseRef ← resolveNoCommentsBaseRef
    let binPath ← resolveNoCommentsBin target
    let meta_ ← binPath.metadata
    if meta_.type == .file then
      let realBin ← IO.FS.realPath binPath
      announceNoComments baseRef
      verifySha256 target realBin
      runNoCommentsStep realBin baseRef
    else
      throw <| IO.userError s!"local gate: no-comments path is not a regular file: {binPath}"

structure Step where
  arguments : List String
  dir : String
  full : Option String
  deriving DecidableEq, Repr

def localSteps (checker root : String) : List Step :=
  [⟨["clean"], "specification", none⟩,
    ⟨["build", "lint"], checker, none⟩,
    ⟨["exe", "lint", "standard-logical"], checker, some root⟩,
    ⟨["build", "--wfail"], ".", none⟩,
    ⟨["build", "--wfail", "Regula", "lint", "verify_shards"], ".", none⟩,
    ⟨["lint"], ".", none⟩,
    ⟨["build", "--wfail"], "specification", none⟩,
    ⟨["lint"], "specification", none⟩,
    ⟨["build", "--wfail", "LeanIntent.Implementation.Read", "LeanIntent.Required.Read"], "specification", none⟩]

def runSteps {m : Type → Type} [Monad m] (run : Step → m UInt32) :
    List Step → m (Option (Step × UInt32))
  | [] => pure none
  | step :: rest => do
    let code ← run step
    if code == 0 then runSteps run rest else pure (some (step, code))

theorem runSteps_cons (code : Step → UInt32) (step : Step) (rest : List Step) :
    runSteps (m := Id) (fun s => pure (code s)) (step :: rest) =
      if code step == 0 then runSteps (m := Id) (fun s => pure (code s)) rest
      else some (step, code step) := by
  rfl

theorem runSteps_eq_none_iff (code : Step → UInt32) (steps : List Step) :
    runSteps (m := Id) (fun s => pure (code s)) steps = none ↔ ∀ s ∈ steps, code s = 0 := by
  induction steps with
  | nil => exact ⟨(fun _ _ m => nomatch m), fun _ => rfl⟩
  | cons step rest ih =>
    rw [runSteps_cons]
    by_cases h : code step = 0
    · simp [h, ih]
    · simp [h]

def exitOf : Option (Step × UInt32) → UInt32
  | some _ => 1
  | none => 0

theorem exitOf_eq_zero_iff (r : Option (Step × UInt32)) : exitOf r = 0 ↔ r = none := by
  cases r <;> simp [exitOf]

def announce (step : Step) : IO Unit := do
  IO.println s!"local gate: lake {" ".intercalate step.arguments} (in {step.dir}){(step.full.map (s!", on {·}")).getD ""}"
  (← IO.getStdout).flush

def runStep (step : Step) : IO UInt32 := do
  announce step
  let child ← IO.Process.spawn
    { cmd := "lake", args := step.arguments.toArray, cwd := some (System.FilePath.mk step.dir),
      stdin := .null,
      env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none),
        ("LAKE_ARTIFACT_CACHE", some "false"), (fullVariable, step.full), (proofVariable, none),
        (shardVariable, none), (receiptOutVariable, none), (builtModulesVariable, none)] }
  child.wait

def requiredQueryRequest : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["query", "--json", requiredModulesTarget]
  cwd := some (System.FilePath.mk "specification")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none),
    ("LAKE_ARTIFACT_CACHE", some "false"), (fullVariable, none), (proofVariable, none),
    (shardVariable, none), (receiptOutVariable, none), (builtModulesVariable, none)]

def requiredCheckRequest (builtPath : System.FilePath) : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["env", "lean", "-DwarningAsError=true", "--run", requiredGateFile]
  cwd := some (System.FilePath.mk "specification")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none),
    ("LAKE_ARTIFACT_CACHE", some "false"), (fullVariable, none), (proofVariable, none),
    (shardVariable, none), (receiptOutVariable, none), (builtModulesVariable, some builtPath.toString)]

def announceRequiredQuery : IO Unit := do
  IO.println s!"local gate: lake query --json {requiredModulesTarget} (in specification)"
  (← IO.getStdout).flush

def announceRequiredCheck : IO Unit := do
  IO.println s!"local gate: lake env lean -DwarningAsError=true --run {requiredGateFile} (in specification)"
  (← IO.getStdout).flush

def runRequiredCheckStep (builtPath : System.FilePath) : IO UInt32 := do
  let child ← IO.Process.spawn (requiredCheckRequest builtPath)
  child.wait

def runRequiredTheorems (target : String) : IO UInt32 := do
  let realTarget ← IO.FS.realPath (System.FilePath.mk target)
  let builtPath := realTarget / builtModulesFileName
  announceRequiredQuery
  let out ← IO.Process.output requiredQueryRequest
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"local gate: lake query --json {requiredModulesTarget} (in specification) ended with \
        exit code {out.exitCode}: {out.stderr.trimAscii.toString}"
  else
    IO.FS.writeFile builtPath out.stdout
    announceRequiredCheck
    runRequiredCheckStep builtPath

def rootModulesTargets : List String :=
  ["@/RegulaChecker:modules", "@/RegulaContract:modules", "@/Regula:modules"]

def rootModulesQueryRequest : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["query", "--json"] ++ rootModulesTargets.toArray
  cwd := some (System.FilePath.mk ".")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none),
    ("LAKE_ARTIFACT_CACHE", some "false"), (fullVariable, none), (proofVariable, none),
    (shardVariable, none), (receiptOutVariable, none), (builtModulesVariable, none)]

def specLeanPathRequest : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["env", "printenv", "LEAN_PATH"]
  cwd := some (System.FilePath.mk "specification")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none),
    ("LAKE_ARTIFACT_CACHE", some "false"), (fullVariable, none), (proofVariable, none),
    (shardVariable, none), (receiptOutVariable, none), (builtModulesVariable, none)]

def parseModuleName (s : String) : Option Lean.Name :=
  if s.isEmpty then none
  else
    let parts := s.splitOn "."
    if parts.any String.isEmpty then none
    else some (parts.foldl Lean.Name.str .anonymous)

def parseModuleJsonArray : List Lean.Json → Except String (List Lean.Name)
  | [] => pure []
  | .str s :: rest => do
    match parseModuleName s with
    | some n => return n :: (← parseModuleJsonArray rest)
    | none => throw s!"local gate: invalid module name in lake query output: {s.quote}"
  | j :: _ => throw s!"local gate: non-string module entry in lake query output: {j.compress}"

def parseModuleJsonLine (line : String) : Except String (List Lean.Name) := do
  match Lean.Json.parse line with
  | .error err => throw s!"local gate: failed to parse lake query JSON: {err}"
  | .ok (.arr items) =>
    if items.isEmpty then
      throw "local gate: lake query returned an empty module list"
    else
      parseModuleJsonArray items.toList
  | .ok j => throw s!"local gate: expected JSON array from lake query, got: {j.compress}"

def parseModuleJsonLinesAux : List String → Except String (List Lean.Name)
  | [] => pure []
  | line :: rest => do
    let head ← parseModuleJsonLine line
    let tail ← parseModuleJsonLinesAux rest
    pure (head ++ tail)

def nonEmptyLines (s : String) : List String :=
  (s.splitOn "\n").filterMap fun line =>
    let t := line.trimAscii.toString
    if t.isEmpty then none else some t

def hasDupName : List Lean.Name → Bool
  | [] => false
  | m :: rest => rest.contains m || hasDupName rest

def parseModuleJsonLines (expectedCount : Nat) (stdout : String) : Except String (List Lean.Name) := do
  let lines := nonEmptyLines stdout
  if lines.length != expectedCount then
    throw s!"local gate: expected {expectedCount} JSON array line(s) from lake query, got {lines.length}"
  else
    let mods ← parseModuleJsonLinesAux lines
    if mods.isEmpty then
      throw "local gate: lake query returned zero modules"
    else if hasDupName mods then
      throw "local gate: lake query returned duplicate module names"
    else
      pure mods

def nameComponents : Lean.Name → List String
  | .anonymous => []
  | .str p s => nameComponents p ++ [s]
  | .num p n => nameComponents p ++ [toString n]

def moduleSourcePath (srcDir : System.FilePath) (mod : Lean.Name) : System.FilePath :=
  ((nameComponents mod).foldl (· / ·) srcDir).withExtension "lean"

structure SourceCoverage where
  missing : List System.FilePath
  extra : List System.FilePath
  deriving DecidableEq, Repr

def checkSourceCoverage (expected actual : List System.FilePath) : SourceCoverage where
  missing := expected.filter fun e => !actual.any (samePath e)
  extra := actual.filter fun a => !expected.any (samePath a)

def SourceCoverage.isOk (c : SourceCoverage) : Bool :=
  c.missing.isEmpty && c.extra.isEmpty

def importSubsumes (a b : Lean.Import) : Bool :=
  a.module == b.module &&
  a.isMeta == b.isMeta &&
  (!b.isExported || a.isExported) &&
  (!b.importAll || a.importAll)

def importIsSubsumedBy (imp : Lean.Import) (prev next : List Lean.Import) : Bool :=
  prev.any (fun other => importSubsumes other imp) ||
  next.any (fun other => importSubsumes other imp && !importSubsumes imp other)

def findDuplicateImportsAux : List Lean.Import → List Lean.Import → List Lean.Import
  | _, [] => []
  | prev, imp :: rest =>
    if importIsSubsumedBy imp prev rest then
      imp :: findDuplicateImportsAux (imp :: prev) rest
    else
      findDuplicateImportsAux (imp :: prev) rest

def findDuplicateImports (imps : List Lean.Import) : List Lean.Import :=
  findDuplicateImportsAux [] imps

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

def addTransitiveImps (transImps : Needs) (imp : Lean.Import) (j : Nat) (impTransImps : Needs) : Needs :=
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

def unionContribs (xs : List (Lean.Import × Needs)) : Needs :=
  xs.foldl (fun acc p => acc.unionAll p.2) {}

def greedyRedundantSplit (base needs : Needs) :
    List (Lean.Import × Needs) → List (Lean.Import × Needs) → List Lean.Import × List (Lean.Import × Needs)
  | keptRev, [] => ([], keptRev)
  | keptRev, (imp, c) :: rest =>
    let avail := (base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)
    if avail.covers needs then
      let (dropped, kept) := greedyRedundantSplit base needs keptRev rest
      (imp :: dropped, kept)
    else
      greedyRedundantSplit base needs ((imp, c) :: keptRev) rest

def greedyRedundant (base needs : Needs) (cands : List (Lean.Import × Needs)) : List Lean.Import :=
  (greedyRedundantSplit base needs [] cands).1

structure AllowedUnusedImport where
  module : Lean.Name
  imported : Lean.Name
  isExported : Bool
  isMeta : Bool
  deriving DecidableEq, Repr

def AllowedUnusedImport.matchesImport (a : AllowedUnusedImport) (mod : Lean.Name) (imp : Lean.Import) : Bool :=
  a.module == mod && a.imported == imp.module && a.isExported == imp.isExported &&
    a.isMeta == imp.isMeta && !imp.importAll

def unusedImportBarrelRoots : List Lean.Name := [`RegulaSpecification]

def matchesBarrelRoot (root mod : Lean.Name) (imp : Lean.Import) : Bool :=
  mod == root && root.isPrefixOf imp.module && imp.isExported && !imp.isMeta && !imp.importAll

def unusedImportAllowlist : List AllowedUnusedImport :=
  [⟨`Regula.TestListing, `Lake.CLI.Error, false, true⟩,
    ⟨`Regula.TestListing, `Lake.Load.Package, false, true⟩,
    ⟨`Regula.TestListing, `Lake.Util.IO, false, true⟩,
    ⟨`Regula.ProgramCheck.Effects, `Lean.Elab.Command, false, true⟩,
    ⟨`Regula.ProgramCheck.Effects, `Lean.Util.Path, false, true⟩,
    ⟨`Regula.ProgramCheck.Effects, `Regula.ProgramCheck.EffectScan, false, true⟩,
    ⟨`Regula.ProgramCheck.Effects, `Regula.LintMain, true, false⟩,
    ⟨`Regula.ProgramCheck.Effects, `Regula.Contract, true, false⟩,
    ⟨`Regula.ProgramCheck.Effects, `Regula.Decision, true, false⟩,
    ⟨`RegulaSpecification.Assumptions, `Lean.Elab.Command, false, true⟩]

structure UnusedImportVerdict where
  unexpected : List (Lean.Name × Lean.Import)
  staleAllowlist : List AllowedUnusedImport
  staleBarrels : List Lean.Name
  deriving BEq, Repr

def judgeUnusedImports (barrels : List Lean.Name) (allowlist : List AllowedUnusedImport)
    (observed : List (Lean.Name × Lean.Import)) : UnusedImportVerdict where
  unexpected := observed.filter fun p =>
    !(barrels.any fun b => matchesBarrelRoot b p.1 p.2) &&
    !(allowlist.any fun a => a.matchesImport p.1 p.2)
  staleAllowlist := allowlist.filter fun a =>
    !(observed.any fun p => a.matchesImport p.1 p.2)
  staleBarrels := barrels.filter fun b =>
    !(observed.any fun p => matchesBarrelRoot b p.1 p.2)

def UnusedImportVerdict.isOk (v : UnusedImportVerdict) : Bool :=
  v.unexpected.isEmpty && v.staleAllowlist.isEmpty && v.staleBarrels.isEmpty

def formatImport (imp : Lean.Import) : String :=
  let pub := if imp.isExported then "public " else ""
  let meta_ := if imp.isMeta then "meta " else ""
  let all_ := if imp.importAll then "all " else ""
  s!"{pub}{meta_}import {all_}{imp.module}"

def formatAllowedUnused (a : AllowedUnusedImport) : String :=
  let pub := if a.isExported then "public " else ""
  let meta_ := if a.isMeta then "meta " else ""
  s!"{a.module} -> {pub}{meta_}import {a.imported}"

def isDeclMeta' (env : Lean.Environment) (declName : Lean.Name) : Bool :=
  let inferFor :=
    match declName with
    | .str p s => if s.startsWith "match_" || s == "_unsafe_rec" then p else declName
    | _ => declName
  Lean.isMarkedMeta env inferFor || Lean.isDeclMeta env inferFor

def getDepConstName? (reserved : Std.HashSet Lean.Name) (ref : Lean.Name) : Option Lean.Name :=
  if reserved.contains ref then none
  else match ref with
    | .str p s => if s.startsWith "_simp_" then some p else some ref
    | _ => some ref

def Needs.hasCov (n : Needs) (k : NeedsKind) (i : Nat) : Bool :=
  n.has k i || (!k.isExported && n.has { k with isExported := true } i)

def findAltOwner (env : Lean.Environment) (selfTrans : Needs) (k : NeedsKind) (c : Lean.Name) :
    Nat → Nat → Nat
  | 0, primary => primary
  | n + 1, primary =>
    if selfTrans.hasCov k n &&
        match env.header.moduleData[n]? with
        | some md => md.constNames.contains c
        | none => false then
      n
    else
      findAltOwner env selfTrans k c n primary

def resolveOwner (env : Lean.Environment) (selfTrans : Needs) (k : NeedsKind)
    (c : Lean.Name) (primary : Nat) : Nat :=
  if selfTrans.hasCov k primary then primary
  else findAltOwner env selfTrans k c env.header.moduleData.size primary

def visitExprNeeds (env : Lean.Environment) (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (selfTrans : Needs)
    (selfConsts : Std.HashSet Lean.Name) (selfIdx : Nat) (k : NeedsKind) (e : Lean.Expr)
    (deps : Needs) : Needs :=
  Lean.Expr.foldConsts e deps fun c deps =>
    match getDepConstName? reserved c with
    | none => deps
    | some c =>
      if selfConsts.contains c then deps
      else
        match env.constants.map₁.findConstModIdxCached? c with
        | none => deps
        | some j =>
          let k := { k with isMeta := k.isMeta && !isDeclMeta' env c }
          if j != selfIdx then
            let owner := resolveOwner env selfTrans k c j
            let deps := deps.union k (Bitset.singleton owner)
            (indirectUses.getD c #[]).foldl (init := deps) fun deps indMod =>
              if selfTrans.has k indMod.toNat then
                deps.union k (Bitset.singleton indMod.toNat)
              else deps
          else deps

def addExtraModUses (env : Lean.Environment) (needs : Needs) :
    List (Lean.Name × Bool × Bool) → Except String Needs
  | [] => pure needs
  | (mod, isExported, isMeta) :: rest =>
    match env.getModuleIdx? mod with
    | some j =>
      addExtraModUses env (needs.union ⟨isExported, isMeta⟩ (Bitset.singleton j.toNat)) rest
    | none =>
      throw s!"local gate: loaded environment missing extra-use module {mod}"

def calcModuleNeeds (env : Lean.Environment) (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (selfTrans : Needs)
    (i : Nat) : Except String Needs := do
  match env.header.moduleData[i]? with
  | none => throw s!"local gate: missing module data at index {i}"
  | some modData =>
    let selfConsts : Std.HashSet Lean.Name :=
      modData.constNames.foldl (init := {}) fun s n => s.insert n
    let needs := modData.constants.foldl (init := {}) fun needs ci =>
      let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
      let k : NeedsKind := ⟨pubCI?.isSome, isDeclMeta' env ci.name⟩
      let needs := visitExprNeeds env reserved indirectUses selfTrans selfConsts i k ci.type needs
      match ci.value? (allowOpaque := true) with
      | none => needs
      | some e =>
        let kv := if k.isMeta then k else
          if pubCI?.any (·.hasValue (allowOpaque := true)) then NeedsKind.pub else NeedsKind.priv
        visitExprNeeds env reserved indirectUses selfTrans selfConsts i kv e needs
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

def collectModuleTransDeps (env : Lean.Environment) (transDeps : Array Needs) (t : Needs) :
    List Lean.Import → Except String Needs
  | [] => pure t
  | imp :: rest =>
    match env.getModuleIdx? imp.module with
    | none => throw s!"local gate: loaded environment missing imported module {imp.module}"
    | some j =>
      match transDeps[j.toNat]? with
      | none => throw s!"local gate: non-topological module index {j.toNat} for import {imp.module}"
      | some depTrans =>
        collectModuleTransDeps env transDeps (addTransitiveImps t imp j.toNat depTrans) rest

def collectTransDepsAux (env : Lean.Environment)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx))
    (transDeps : Array Needs) (revPreserve : Bitset) :
    List Nat → Except String (Std.HashMap Lean.Name (Array Lean.ModuleIdx) × Array Needs × Bitset)
  | [] => pure (indirectUses, transDeps, revPreserve)
  | i :: rest => do
    let indirectUses := (Lean.getIndirectModUses env i).foldl (init := indirectUses) fun acc e =>
      acc.alter e.declName fun prev => some ((prev.getD #[]).push i)
    let revPreserve :=
      if Lean.isExtraRevModUse env i then revPreserve.union (Bitset.singleton i) else revPreserve
    match env.header.moduleData[i]? with
    | none => throw s!"local gate: missing module data at index {i}"
    | some mod =>
      let t ← collectModuleTransDeps env transDeps {} mod.imports.toList
      collectTransDepsAux env indirectUses (transDeps.push t) revPreserve rest

def collectTransDeps (env : Lean.Environment) :
    Except String (Std.HashMap Lean.Name (Array Lean.ModuleIdx) × Array Needs × Bitset) :=
  collectTransDepsAux env {} #[] Bitset.empty (List.range env.header.moduleData.size)

def collectImportCandidates (env : Lean.Environment) (transDeps : Array Needs) :
    List Lean.Import → Except String (Needs × List (Nat × Lean.Import × Needs))
  | [] => pure ({}, [])
  | imp :: rest => do
    match env.getModuleIdx? imp.module with
    | none => throw s!"local gate: loaded environment missing imported module {imp.module}"
    | some j =>
      match transDeps[j.toNat]? with
      | none => throw s!"local gate: missing transitive imports for module {imp.module} at index {j.toNat}"
      | some depTrans =>
        let (baseAvail, cands) ← collectImportCandidates env transDeps rest
        let c := addTransitiveImps {} imp j.toNat depTrans
        if imp.module == `Init || imp.importAll then
          pure (baseAvail.unionAll c, cands)
        else
          pure (baseAvail, (j.toNat, imp, c) :: cands)

def checkEnvModules (env : Lean.Environment) (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (transDeps : Array Needs)
    (revPreserve : Bitset) (targetSet : Std.HashSet Lean.Name)
    (checked : Std.HashSet Lean.Name) (observed : List (Lean.Name × Lean.Import)) :
    List Nat → Except String (Std.HashSet Lean.Name × List (Lean.Name × Lean.Import))
  | [] => pure (checked, observed)
  | i :: rest => do
    match env.header.moduleNames[i]?, env.header.moduleData[i]?, transDeps[i]? with
    | some modName, some modData, some selfTrans =>
      if !targetSet.contains modName || checked.contains modName then
        checkEnvModules env reserved indirectUses transDeps revPreserve targetSet checked observed rest
      else
        let checked := checked.insert modName
        let rawNeeds ← calcModuleNeeds env reserved indirectUses selfTrans i
        let needs := addRevPreserveNeeds selfTrans revPreserve env.header.moduleData.size rawNeeds
        let (baseAvail, cands) ← collectImportCandidates env transDeps modData.imports.toList
        let sortedCands := (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)
        if !(baseAvail.unionAll (unionContribs sortedCands)).covers needs then
          throw s!"local gate: module {modName} has import needs not covered by its declared imports"
        else
          let redundant := greedyRedundant baseAvail needs sortedCands
          let observed := observed ++ redundant.map fun imp => (modName, imp)
          checkEnvModules env reserved indirectUses transDeps revPreserve targetSet checked observed rest
    | _, _, _ =>
      throw s!"local gate: module header array mismatch at index {i}"

def checkOneRootEnv (root : Lean.Name) (targetSet checked : Std.HashSet Lean.Name)
    (observed : List (Lean.Name × Lean.Import)) :
    IO (Std.HashSet Lean.Name × List (Lean.Name × Lean.Import)) := do
  let imps := #[({ module := root } : Lean.Import)]
  let (_, s) ← (Lean.importModulesCore imps (isExported := true)).run
  let s := s.markAllExported
  let env ← Lean.finalizeImport s (isModule := true) imps {} (leakEnv := false) (loadExts := false)
  let reserved : Std.HashSet Lean.Name :=
    env.constants.fold (init := {}) fun acc c _ => if Lean.isReservedName env c then acc.insert c else acc
  let (indirectUses, transDeps, revPreserve) ← IO.ofExcept <| collectTransDeps env
  IO.ofExcept <| checkEnvModules env reserved indirectUses transDeps revPreserve targetSet
    checked observed (List.range env.header.moduleData.size)

def checkEnvsForRoots (targetSet : Std.HashSet Lean.Name) (checked : Std.HashSet Lean.Name)
    (observed : List (Lean.Name × Lean.Import)) :
    List Lean.Name → IO (Std.HashSet Lean.Name × List (Lean.Name × Lean.Import))
  | [] => pure (checked, observed)
  | r :: rest => do
    if checked.contains r then
      checkEnvsForRoots targetSet checked observed rest
    else
      let (checked, observed) ← checkOneRootEnv r targetSet checked observed
      checkEnvsForRoots targetSet checked observed rest

def verifyOLeansExist : List Lean.Name → IO Unit
  | [] => pure ()
  | m :: rest => do
    let olean ← Lean.findOLean m
    if ← olean.pathExists then
      verifyOLeansExist rest
    else
      throw <| IO.userError s!"local gate: missing .olean file for module {m}: {olean}"

def leanFilesOnly : List System.FilePath → IO (List System.FilePath)
  | [] => pure []
  | p :: rest => do
    let dir ← p.isDir
    let others ← leanFilesOnly rest
    pure (if !dir && p.extension == some "lean" then p :: others else others)

def walkLeanSources (dir : System.FilePath) : IO (List System.FilePath) := do
  let entries ← System.FilePath.walkDir dir (fun p => pure (p.fileName != some ".lake"))
  leanFilesOnly entries.toList

def checkHeadersList : List System.FilePath → IO (List String × List (System.FilePath × Lean.Import))
  | [] => pure ([], [])
  | path :: rest => do
    let text ← IO.FS.readFile path
    let inputCtx := Lean.Parser.mkInputContext text path.toString
    let (header, _, messages) ← Lean.Parser.parseHeader inputCtx
    let (restErrs, restDups) ← checkHeadersList rest
    if messages.hasErrors then
      pure (s!"header parse error in {path}" :: restErrs, restDups)
    else
      let imps := (Lean.Elab.headerToImports header (includeInit := false)).toList
      let dups := (findDuplicateImports imps).map fun imp => (path, imp)
      pure (restErrs, dups ++ restDups)

def printLinesToStderr : List String → IO Unit
  | [] => pure ()
  | line :: rest => do
    IO.eprintln line
    printLinesToStderr rest

def checkUnusedImportsLoaded (rootMods specMods : List Lean.Name) (leanPath : String) : IO UInt32 := do
  let allTargets := rootMods ++ specMods
  if hasDupName allTargets then
    throw <| IO.userError "local gate: duplicate module name across root and specification queries"
  else
    let expectedPaths :=
      rootMods.map (moduleSourcePath "lean") ++
      specMods.map (moduleSourcePath "specification") ++
      [System.FilePath.mk "specification" / requiredGateFile]
    let actualPaths := (← walkLeanSources "lean") ++ (← walkLeanSources "specification")
    let cov := checkSourceCoverage expectedPaths actualPaths
    if !cov.isOk then
      printLinesToStderr (cov.missing.map fun p => s!"local gate: missing Lean source file: {p}")
      printLinesToStderr (cov.extra.map fun p => s!"local gate: untracked Lean source file outside Lake targets: {p}")
      return 1
    else
      let (headerErrs, dupImports) ← checkHeadersList expectedPaths
      let sysroot ← Lean.findSysroot
      Lean.initSearchPath sysroot (System.SearchPath.parse leanPath)
      verifyOLeansExist allTargets
      let targetSet : Std.HashSet Lean.Name := allTargets.foldl (init := {}) fun s m => s.insert m
      let (checked, observed) ← checkEnvsForRoots targetSet {} [] allTargets.reverse
      if checked.size != allTargets.length then
        throw <| IO.userError
          s!"local gate: unused-imports check inspected {checked.size} of {allTargets.length} target modules"
      else
        let verdict := judgeUnusedImports unusedImportBarrelRoots unusedImportAllowlist observed
        if headerErrs.isEmpty && dupImports.isEmpty && verdict.isOk then
          IO.println s!"unused-imports check: {allTargets.length} built modules and {expectedPaths.length} source headers clean ({unusedImportAllowlist.length} allowlisted, {unusedImportBarrelRoots.length} barrel root)"
          return 0
        else
          printLinesToStderr (headerErrs.map fun e => s!"local gate: {e}")
          printLinesToStderr (dupImports.map fun p =>
            s!"local gate: duplicate or subsumed direct import in {p.1}: {formatImport p.2}")
          printLinesToStderr (verdict.unexpected.map fun p =>
            s!"local gate: unused direct import in {p.1}: {formatImport p.2}")
          printLinesToStderr (verdict.staleAllowlist.map fun a =>
            s!"local gate: stale unused-import allowlist entry: {formatAllowedUnused a}")
          printLinesToStderr (verdict.staleBarrels.map fun b =>
            s!"local gate: stale unused-import barrel root: {b}")
          return 1

def announceUnusedImports : IO Unit := do
  IO.println "local gate: unused-imports check (ExtraModUses across lean/ and specification/)"
  (← IO.getStdout).flush

def runUnusedImports : IO UInt32 := do
  announceUnusedImports
  let rootOut ← IO.Process.output rootModulesQueryRequest
  if rootOut.exitCode != 0 then
    throw <| IO.userError
      s!"local gate: lake query --json {" ".intercalate rootModulesTargets} (in .) ended with \
        exit code {rootOut.exitCode}: {rootOut.stderr.trimAscii.toString}"
  else
    let specOut ← IO.Process.output requiredQueryRequest
    if specOut.exitCode != 0 then
      throw <| IO.userError
        s!"local gate: lake query --json {requiredModulesTarget} (in specification) ended with \
          exit code {specOut.exitCode}: {specOut.stderr.trimAscii.toString}"
    else
      let leanPathOut ← IO.Process.output specLeanPathRequest
      if leanPathOut.exitCode != 0 then
        throw <| IO.userError
          s!"local gate: lake env printenv LEAN_PATH (in specification) ended with \
            exit code {leanPathOut.exitCode}: {leanPathOut.stderr.trimAscii.toString}"
      else
        let leanPath := leanPathOut.stdout.trimAscii.toString
        if leanPath.isEmpty then
          throw <| IO.userError "local gate: lake env printenv LEAN_PATH (in specification) returned empty output"
        else
          match parseModuleJsonLines rootModulesTargets.length rootOut.stdout,
              parseModuleJsonLines 1 specOut.stdout with
          | .error e, _ => throw <| IO.userError e
          | _, .error e => throw <| IO.userError e
          | .ok rootMods, .ok specMods =>
            checkUnusedImportsLoaded rootMods specMods leanPath

def regularFiles : List System.FilePath → IO (List System.FilePath)
  | [] => pure []
  | p :: rest => do
    let dir ← p.isDir
    let others ← regularFiles rest
    pure (if dir then others else p :: others)

def checkerFiles : IO (List System.FilePath) := do
  let sources ← System.FilePath.walkDir "lean"
  let files ← regularFiles sources.toList
  pure (["lakefile.toml", "lake-manifest.json", "lean-toolchain"].map System.FilePath.mk ++ files)

def copyFile (target file : System.FilePath) : IO Unit := do
  let to := target / file
  if let some dir := to.parent then IO.FS.createDirAll dir
  IO.FS.writeBinFile to (← IO.FS.readBinFile file)

def copyAll (target : System.FilePath) : List System.FilePath → IO Unit
  | [] => pure ()
  | file :: rest => do
    copyFile target file
    copyAll target rest

def copyChecker (target : System.FilePath) : IO Unit := do
  copyAll target (← checkerFiles)

def sayResult (steps : List Step) : Option (Step × UInt32) → IO Unit
  | some (step, code) =>
    IO.eprintln s!"local gate: lake {" ".intercalate step.arguments} (in {step.dir}) ended with \
      exit code {code}, so the local gate refuses the change"
  | none =>
    IO.println s!"local gate: each of its {steps.length} lake steps, lean-intent gate, unused-imports check, and no-comments ({noCommentsVersion}) ended with exit code 0"

def sayRequiredResult (reqCode : UInt32) : IO Unit :=
  IO.eprintln s!"local gate: lean-intent gate ended with \
    exit code {reqCode}, so the local gate refuses the change"

def sayUnusedImportsResult (uiCode : UInt32) : IO Unit :=
  IO.eprintln s!"local gate: unused-imports check ended with \
    exit code {uiCode}, so the local gate refuses the change"

def sayNoCommentsResult (steps : List Step) (ncCode : UInt32) : IO Unit :=
  if ncCode == 0 then
    sayResult steps none
  else
    IO.eprintln s!"local gate: no-comments check ended with \
      exit code {ncCode}, so the local gate refuses the change"

def runIn (target root : String) : IO UInt32 := do
  let steps := localSteps target root
  let result ← runSteps runStep steps
  match result with
  | some _ =>
    sayResult steps result
    return exitOf result
  | none =>
    let reqCode ← runRequiredTheorems target
    if reqCode != 0 then
      sayRequiredResult reqCode
      return 1
    else
      let uiCode ← runUnusedImports
      if uiCode != 0 then
        sayUnusedImportsResult uiCode
        return 1
      else
        let ncCode ← runNoComments
        sayNoCommentsResult steps ncCode
        return if ncCode == 0 then 0 else 1

def runLocal : IO UInt32 := do
  let target ← IO.FS.createTempDir
  try
    copyChecker target
    runIn target.toString (← IO.currentDir).toString
  finally
    IO.FS.removeDirAll target

end Regula.DiagnosticsGate

def main (args : List String) : IO UInt32 := do
  match args with
  | ["local"] => Regula.DiagnosticsGate.runLocal
  | _ =>
    IO.eprintln "usage: lean --run lean/Regula/DiagnosticsGate.lean local"
    return 2
