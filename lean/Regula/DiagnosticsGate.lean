module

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

def noCommentsVersion : String := "v0.5.0"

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
  | .darwinArm64 => "9ed77cb8c9d4eed400f7b48bb5dba95b2b12a1230e54701ca23a4dcc86d1ba96"
  | .linuxX86_64 => "25997584fac09d29dfc7c7cd693a31df72cea6d7ebb000dafc60ad04b7b9ca18"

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
    IO.println s!"local gate: each of its {steps.length} lake steps, lean-intent gate, and no-comments ({noCommentsVersion}) ended with exit code 0"

def sayRequiredResult (reqCode : UInt32) : IO Unit :=
  IO.eprintln s!"local gate: lean-intent gate ended with \
    exit code {reqCode}, so the local gate refuses the change"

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
