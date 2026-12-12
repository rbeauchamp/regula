module

public import Lean.Elab.Import
public import Regula.Effect

public section

namespace Regula.Effect

open Lean (Name Syntax Environment Import MessageLog)
open Lean.Parser (InputContext ModuleParserState)
open System (FilePath)

structure LakeCalls (L : Type) where
  parseToml : InputContext → BaseIO (Except MessageLog Lake.Toml.Table)
  lakeInstall : String → BaseIO (FilePath × FilePath)
  loadWorkspace : String → FilePath → BaseIO (Except String (Option (Root L) × List String))
  loadRoot : String → FilePath → BaseIO (Except String (Option (Root L) × List String))
  libModules : L → BaseIO (Except IO.Error (Array (Name × FilePath)))

def scopedParsersOf (env : Environment) : List Name :=
  (Lean.Parser.parserExtension.ext.getState env).scopedEntries.map.toList.map (·.1)

def spawnLake (program cwd : FilePath) (args : List String) : IO UInt32 := do
  let child ← IO.Process.spawn
    { cmd := "/usr/bin/env", args := #["-i", "PATH=/usr/bin:/bin", "LAKE_ARTIFACT_CACHE=false", program.toString] ++ args.toArray,
      cwd := some cwd, stdin := .null }
  child.wait

def importParsers (enable : BaseIO Unit) (modules : List Name) : IO (Environment × List Name) := do
  enable
  let env ← Lean.importModules (modules.toArray.map ({ module := · })) {} (loadExts := true)
    (level := .exported)
  return (env, scopedParsersOf env)

def firstBatchError :
    List (Task (Except Regula.ReplayPartition.ReplayFailure Unit)) →
    Except Regula.ReplayPartition.ReplayFailure Unit
  | [] => .ok ()
  | t :: rest =>
    match t.get with
    | .ok () => firstBatchError rest
    | .error err => .error err

def formatReplayFailure : Regula.ReplayPartition.ReplayFailure → IO String
  | .message msg => pure msg
  | .kernel name ex => do
    let msg ← (ex.toMessageData {}).toString
    pure s!"while replaying declaration '{name}':\n{msg}"

def replayParallel (constants : Std.HashMap Name Lean.ConstantInfo) : IO Unit := do
  let plan ← IO.ofExcept (Regula.ReplayPartition.buildPlan constants)
  let emptyEnv := (← Lean.mkEmptyEnvironment).toKernelEnv
  let cancelTk ← IO.CancelToken.new
  let work ← match Regula.ReplayPartition.buildSpine emptyEnv plan (some cancelTk) with
    | .ok w => pure w
    | .error err => throw <| IO.userError (← formatReplayFailure err)
  let spawnedRev := work.toList.reverse.map fun (env, batch) =>
    Task.spawn (prio := .default) fun _ =>
      Regula.ReplayPartition.verifyBatch env plan.units batch (some cancelTk)
  match firstBatchError spawnedRev with
  | .ok () => pure ()
  | .error err =>
    cancelTk.set
    throw <| IO.userError (← formatReplayFailure err)

def replayPlanShard (plan : Regula.ReplayPartition.ReplayPlan)
    (shard : Regula.ShardReceipt.ShardSpec) : IO Unit := do
  let emptyEnv := (← Lean.mkEmptyEnvironment).toKernelEnv
  let cancelTk ← IO.CancelToken.new
  let work ← match Regula.ReplayPartition.buildSpine emptyEnv plan (some cancelTk) with
    | .ok w => pure w
    | .error err => throw <| IO.userError (← formatReplayFailure err)
  let shardWork := Regula.ReplayPartition.selectShardWork shard.index shard.count work
  let spawnedRev := shardWork.toList.reverse.map fun (env, batch) =>
    Task.spawn (prio := .default) fun _ =>
      Regula.ReplayPartition.verifyBatch env plan.units batch (some cancelTk)
  match firstBatchError spawnedRev with
  | .ok () => pure ()
  | .error err =>
    cancelTk.set
    throw <| IO.userError (← formatReplayFailure err)

def importForRulesModules (modules : Array Name) : IO Environment := do
  if modules.any (· == .anonymous) then
    throw <| IO.userError "import failed, trying to import module with anonymous name"
  else
    let imps := modules.map ({ module := · })
    let (_, s) ← (Lean.importModulesCore imps (globalLevel := .private) (isExported := true)).run
    Lean.finalizeImport s.markAllExported (isModule := true) imps {} (leakEnv := false) (loadExts := false)
      (level := .private)

def table {L : Type} (enable : BaseIO Unit) (lake : LakeCalls L) : (o : Op L Environment) → BaseIO (Resp o)
  | .leanVersion => pure (Lean.versionString, Lean.githash)
  | .getEnv name => IO.getEnv name
  | .realPath path => (IO.FS.realPath path).toBaseIO
  | .readFile path => (IO.FS.readFile path).toBaseIO
  | .symlinkMetadata path => path.symlinkMetadata.toBaseIO
  | .writeFile path text => (IO.FS.writeFile path text).toBaseIO
  | .createDirAll path => (IO.FS.createDirAll path).toBaseIO
  | .createTempDir => IO.FS.createTempDir.toBaseIO
  | .removeDirAll path => (IO.FS.removeDirAll path).toBaseIO
  | .println text => (IO.println text).toBaseIO
  | .flush => (do (← IO.getStdout).flush : IO Unit).toBaseIO
  | .parseHeader input =>
    (do
      let (header, state, messages) ← Lean.Parser.parseHeader input
      return (header.raw, state, messages, Lean.Elab.HeaderSyntax.imports header) :
        IO (Syntax × ModuleParserState × MessageLog × Array Import)).toBaseIO
  | .parseCommand input env state messages =>
    pure (Lean.Parser.parseCommand input { env, options := {} } state messages)
  | .findOLean path module => (do Lean.searchPathRef.set path; Lean.findOLean module : IO FilePath).toBaseIO
  | .importForRules path modules =>
    (do
      Lean.searchPathRef.set path
      importForRulesModules modules : IO Environment).toBaseIO
  | .importForParser path modules =>
    (do Lean.searchPathRef.set path; importParsers enable modules : IO (Environment × List Name)).toBaseIO
  | .kernelReplay constants => (replayParallel constants).toBaseIO
  | .kernelReplayShard plan shard => (replayPlanShard plan shard).toBaseIO
  | .parseToml input => lake.parseToml input
  | .lakeInstall sysroot => lake.lakeInstall sysroot
  | .loadWorkspace sysroot dir => lake.loadWorkspace sysroot dir
  | .loadRoot sysroot dir => lake.loadRoot sysroot dir
  | .libModules lib => lake.libModules lib
  | .runLake program cwd args => (spawnLake program cwd args).toBaseIO

end Regula.Effect
