module

public import Regula.ShardReceipt

public section

namespace Regula.VerifyShards

open Regula.Closed (Verdict detailText)
open Regula.ShardReceipt

def readReceipts : List String → IO (Except String (List String))
  | [] => pure (.ok [])
  | path :: rest => do
    let first ← (IO.FS.readFile (System.FilePath.mk path)).toBaseIO
    match first with
    | .error e => pure (.error s!"could not read shard receipt {path}: {e}")
    | .ok text =>
      match ← readReceipts rest with
      | .error why => pure (.error why)
      | .ok others => pure (.ok (text :: others))

def failIncomplete (why : String) : IO UInt32 := do
  IO.println ("  " ++ detailText s!"RG2001: {why}")
  IO.println Verdict.shardedIncompleteLine
  pure 2

def runWith (version commit : String) (args : List String) : IO UInt32 := do
  match parseVerifyShardsArgs version commit args with
  | .error why => failIncomplete why
  | .ok (profile, expectedK, paths) =>
    match ← readReceipts paths with
    | .error why => failIncomplete why
    | .ok rawTexts =>
      match verifyShardReceipts profile expectedK rawTexts with
      | .error why => failIncomplete why
      | .ok verified =>
        IO.println ("  " ++ detailText
          s!"regula: verified {verified.shardCount} shards ({verified.claimedModuleCount} claimed modules, {verified.claimedConstantCount} constants, {verified.totalBatches} batches, route {verified.route.spelling})")
        IO.println verified.passLine
        pure 0

end Regula.VerifyShards
