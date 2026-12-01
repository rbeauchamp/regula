module

public import Lean.Data.Json
public import Regula.Input
public import Regula.ReplayPartition
public import Regula.Sha256
public import Regula.Verdict

public section

namespace Regula.ShardReceipt

open Lean (ConstantInfo DataValue DefinitionSafety Expr Json KVMap Level Name
  QuotKind RecursorRule ReducibilityHints Syntax)
open Regula.Closed (Profile Verdict)
open Regula.ReplayPartition (ReplayPlan nameLe nameLt qsortSmall shardSelects)

def schemaVersion : Nat := 1

def expectedRegulaVersion : String := "0.17.1"

def maxShardCount : Nat := 1024

def envDigestChunkSize : Nat := 512

def envDigestMemoCap : Nat := 65536

def envDigestFlushBytes : Nat := 8192

inductive ShardRoute where
  | proof
  | outOfTreeProof
  deriving DecidableEq, Repr

def ShardRoute.spelling : ShardRoute → String
  | .proof => "proof"
  | .outOfTreeProof => "out-of-tree-proof"

def ShardRoute.ofSpelling? : String → Option ShardRoute
  | "proof" => some .proof
  | "out-of-tree-proof" => some .outOfTreeProof
  | _ => none

structure ShardSpec where
  index : Nat
  count : Nat
  hCountPos : 0 < count
  hCountLe : count ≤ maxShardCount
  hIndexLt : index < count

instance : DecidableEq ShardSpec := fun a b =>
  if h1 : a.index = b.index then
    if h2 : a.count = b.count then
      isTrue (by
        cases a
        cases b
        cases h1
        cases h2
        rfl)
    else
      isFalse (fun h => h2 (congrArg ShardSpec.count h))
  else
    isFalse (fun h => h1 (congrArg ShardSpec.index h))

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def isNonZeroAsciiDigit (c : Char) : Bool :=
  '1' ≤ c && c ≤ '9'

def parseDigitsGo : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    if isAsciiDigit c then
      parseDigitsGo rest (acc * 10 + (c.toNat - '0'.toNat))
    else
      none

def parseNatStrict (s : String) : Option Nat :=
  match s.toList with
  | ['0'] => some 0
  | c :: rest =>
    if isNonZeroAsciiDigit c then
      parseDigitsGo rest (c.toNat - '0'.toNat)
    else
      none
  | [] => none

def parsePosNatStrict (s : String) : Option Nat :=
  match s.toList with
  | c :: rest =>
    if isNonZeroAsciiDigit c then
      parseDigitsGo rest (c.toNat - '0'.toNat)
    else
      none
  | [] => none

def parseShardSpec (raw : String) : Option ShardSpec :=
  match raw.toList.splitOn '/' with
  | [sChars, kChars] =>
    match parseNatStrict (String.ofList sChars), parsePosNatStrict (String.ofList kChars) with
    | some s, some k =>
      if h : 0 < k ∧ k ≤ maxShardCount ∧ s < k then
        some { index := s, count := k, hCountPos := h.1, hCountLe := h.2.1, hIndexLt := h.2.2 }
      else
        none
    | _, _ => none
  | _ => none

def parseExpectedShardCount (raw : String) : Option Nat :=
  match parsePosNatStrict raw with
  | some k => if k ≤ maxShardCount then some k else none
  | none => none

def pushU32BE (st : Sha256.State) (v : UInt32) : Sha256.State :=
  (((st.pushByte ((v >>> 24).toUInt8)).pushByte ((v >>> 16).toUInt8)).pushByte ((v >>> 8).toUInt8)).pushByte v.toUInt8

def pushU64BE (st : Sha256.State) (v : UInt64) : Sha256.State :=
  (((((((st.pushByte ((v >>> 56).toUInt8)).pushByte ((v >>> 48).toUInt8)).pushByte
    ((v >>> 40).toUInt8)).pushByte ((v >>> 32).toUInt8)).pushByte
    ((v >>> 24).toUInt8)).pushByte ((v >>> 16).toUInt8)).pushByte
    ((v >>> 8).toUInt8)).pushByte v.toUInt8

def natBytesGo (n : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | k + 1, acc =>
    if n == 0 then acc
    else natBytesGo (n / 256) k ((n % 256).toUInt8 :: acc)

def pushNat (st : Sha256.State) (n : Nat) : Sha256.State :=
  let bs := natBytesGo n (n.log2 + 1) []
  let st1 := pushU32BE st bs.length.toUInt32
  bs.foldl (init := st1) Sha256.State.pushByte

def pushBytes (st : Sha256.State) (bs : ByteArray) : Sha256.State :=
  (pushU64BE st bs.size.toUInt64).update bs

def pushString (st : Sha256.State) (s : String) : Sha256.State :=
  pushBytes st s.toUTF8

def pushName (st : Sha256.State) : Name → Sha256.State
  | .anonymous => st.pushByte 0x00
  | .str p s => pushString (pushName (st.pushByte 0x01) p) s
  | .num p k => pushNat (pushName (st.pushByte 0x02) p) k

def pushList {α : Type} (f : Sha256.State → α → Sha256.State) (st : Sha256.State) (xs : List α) : Sha256.State :=
  xs.foldl (init := pushU64BE st xs.length.toUInt64) f

@[inline] def encBool (b : ByteArray) (v : Bool) : ByteArray :=
  b.push (if v then 1 else 0)

@[inline] def encU32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push ((v >>> 24).toUInt8)).push ((v >>> 16).toUInt8)).push ((v >>> 8).toUInt8)).push v.toUInt8

def encVarNatGo : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | k + 1, n, b =>
    if n < 128 then
      b.push n.toUInt8
    else
      encVarNatGo k (n / 128) (b.push ((n % 128).toUInt8 ||| 0x80))

@[inline] def encVarNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then
    b.push n.toUInt8
  else if n < 16384 then
    (b.push ((n % 128).toUInt8 ||| 0x80)).push (n / 128).toUInt8
  else if n < 2097152 then
    ((b.push ((n % 128).toUInt8 ||| 0x80)).push (((n / 128) % 128).toUInt8 ||| 0x80)).push (n / 16384).toUInt8
  else
    encVarNatGo (n.log2 + 1) n b

def encInt (b : ByteArray) : Int → ByteArray
  | .ofNat n => encVarNat (b.push 0x00) n
  | .negSucc n => encVarNat (b.push 0x01) n

@[inline] def encBytes (b : ByteArray) (bs : ByteArray) : ByteArray :=
  let b1 := encVarNat b bs.size
  bs.copySlice 0 b1 b1.size bs.size false

@[inline] def encString (b : ByteArray) (s : String) : ByteArray :=
  encBytes b s.toUTF8

def encName (b : ByteArray) : Name → ByteArray
  | .anonymous => b.push 0x00
  | .str p s => encString (encName (b.push 0x01) p) s
  | .num p k => encVarNat (encName (b.push 0x02) p) k

def encList {α : Type} (f : ByteArray → α → ByteArray) (b : ByteArray) (xs : List α) : ByteArray :=
  xs.foldl (init := encVarNat b xs.length) f

def encLevel (b : ByteArray) : Level → ByteArray
  | .zero => b.push 0x10
  | .succ u => encLevel (b.push 0x11) u
  | .max u v => encLevel (encLevel (b.push 0x12) u) v
  | .imax u v => encLevel (encLevel (b.push 0x13) u) v
  | .param n => encName (b.push 0x14) n
  | .mvar id => encName (b.push 0x15) id.name

def encPreresolved (b : ByteArray) : Syntax.Preresolved → ByteArray
  | .namespace ns => encName (b.push 0x20) ns
  | .decl n fields => encList encString (encName (b.push 0x21) n) fields

mutual
  def encSyntax (b : ByteArray) : Syntax → ByteArray
    | .missing => b.push 0x22
    | .node _ kind args =>
      let b1 := encVarNat (encName (b.push 0x23) kind) args.size
      encSyntaxList b1 args.toList
    | .atom _ val => encString (b.push 0x24) val
    | .ident _ rawVal val pre =>
      encList encPreresolved (encName (encString (b.push 0x25) rawVal.toString) val) pre

  def encSyntaxList (b : ByteArray) : List Syntax → ByteArray
    | [] => b
    | s :: rest => encSyntaxList (encSyntax b s) rest
end

def canonicalKVEntries (m : KVMap) : List (Name × DataValue) :=
  let (_, rev) := m.entries.foldl (init := (({} : Std.HashSet Name), [])) fun (seen, acc) (k, v) =>
    if seen.contains k then (seen, acc) else (seen.insert k, (k, v) :: acc)
  rev.mergeSort fun a b => nameLe a.1 b.1

def encDataValue (b : ByteArray) : DataValue → ByteArray
  | .ofString v => encString (b.push 0x30) v
  | .ofBool v => encBool (b.push 0x31) v
  | .ofName v => encName (b.push 0x32) v
  | .ofNat v => encVarNat (b.push 0x33) v
  | .ofInt v => encInt (b.push 0x34) v
  | .ofSyntax v => encSyntax (b.push 0x35) v

def encKVMap (b : ByteArray) (m : KVMap) : ByteArray :=
  encList (fun s (k, v) => encDataValue (encName s k) v) b (canonicalKVEntries m)

structure ExprEncState where
  buf : ByteArray
  memo : Std.HashMap Expr Nat
  nextId : Nat

def encExpr (st : ExprEncState) : Expr → ExprEncState
  | .bvar idx => { st with buf := encVarNat (st.buf.push 0x00) idx }
  | .fvar id => { st with buf := encName (st.buf.push 0x01) id.name }
  | .mvar id => { st with buf := encName (st.buf.push 0x02) id.name }
  | .sort u => { st with buf := encLevel (st.buf.push 0x03) u }
  | .lit (.natVal n) => { st with buf := encVarNat (st.buf.push 0x09) n }
  | .lit (.strVal s) => { st with buf := encString (st.buf.push 0x0a) s }
  | e@(.const n us) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let buf1 := encList encLevel (encName (st.buf.push 0x04) n) us
      { buf := buf1, memo := st.memo.insert e st.nextId, nextId := st.nextId + 1 }
  | e@(.app fn arg) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let s1 := encExpr { st with buf := st.buf.push 0x05 } fn
      let s2 := encExpr s1 arg
      { buf := s2.buf, memo := s2.memo.insert e s2.nextId, nextId := s2.nextId + 1 }
  | e@(.lam _ ty body _) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let s1 := encExpr { st with buf := st.buf.push 0x06 } ty
      let s2 := encExpr s1 body
      { buf := s2.buf, memo := s2.memo.insert e s2.nextId, nextId := s2.nextId + 1 }
  | e@(.forallE _ ty body _) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let s1 := encExpr { st with buf := st.buf.push 0x07 } ty
      let s2 := encExpr s1 body
      { buf := s2.buf, memo := s2.memo.insert e s2.nextId, nextId := s2.nextId + 1 }
  | e@(.letE _ ty val body nondep) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let s1 := encExpr { st with buf := encBool (st.buf.push 0x08) nondep } ty
      let s2 := encExpr s1 val
      let s3 := encExpr s2 body
      { buf := s3.buf, memo := s3.memo.insert e s3.nextId, nextId := s3.nextId + 1 }
  | e@(.mdata md body) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let s1 := encExpr { st with buf := encKVMap (st.buf.push 0x0b) md } body
      { buf := s1.buf, memo := s1.memo.insert e s1.nextId, nextId := s1.nextId + 1 }
  | e@(.proj s idx struct) =>
    match st.memo[e]? with
    | some id => { st with buf := encVarNat (st.buf.push 0x0d) id }
    | none =>
      let s1 := encExpr { st with buf := encVarNat (encName (st.buf.push 0x0c) s) idx } struct
      { buf := s1.buf, memo := s1.memo.insert e s1.nextId, nextId := s1.nextId + 1 }

def encHints (b : ByteArray) : ReducibilityHints → ByteArray
  | .opaque => b.push 0x00
  | .abbrev => b.push 0x01
  | .regular h => encU32BE (b.push 0x02) h

def encSafety (b : ByteArray) : DefinitionSafety → ByteArray
  | .unsafe => b.push 0x00
  | .safe => b.push 0x01
  | .partial => b.push 0x02

def encQuotKind (b : ByteArray) : QuotKind → ByteArray
  | .type => b.push 0x00
  | .ctor => b.push 0x01
  | .lift => b.push 0x02
  | .ind => b.push 0x03

def encConstantVal (st : ExprEncState) (v : Lean.ConstantVal) : ExprEncState :=
  let buf1 := encList encName (encName st.buf v.name) v.levelParams
  encExpr { st with buf := buf1 } v.type

def encRecursorRules (st : ExprEncState) (rules : List RecursorRule) : ExprEncState :=
  rules.foldl (init := { st with buf := encVarNat st.buf rules.length }) fun s r =>
    encExpr { s with buf := encVarNat (encName s.buf r.ctor) r.nfields } r.rhs

def encConstantInfo (st : ExprEncState) (ci : ConstantInfo) : ExprEncState :=
  match ci with
  | .axiomInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x40 } v.toConstantVal
    { s1 with buf := encBool s1.buf v.isUnsafe }
  | .defnInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x41 } v.toConstantVal
    let s2 := encExpr s1 v.value
    { s2 with buf := encList encName (encSafety (encHints s2.buf v.hints) v.safety) v.all }
  | .thmInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x42 } v.toConstantVal
    let s2 := encExpr s1 v.value
    { s2 with buf := encList encName s2.buf v.all }
  | .opaqueInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x43 } v.toConstantVal
    let s2 := encExpr s1 v.value
    { s2 with buf := encList encName (encBool s2.buf v.isUnsafe) v.all }
  | .quotInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x44 } v.toConstantVal
    { s1 with buf := encQuotKind s1.buf v.kind }
  | .inductInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x45 } v.toConstantVal
    let buf2 := encBool (encBool (encBool (encVarNat (encList encName (encList encName
      (encVarNat (encVarNat s1.buf v.numParams) v.numIndices) v.all) v.ctors) v.numNested)
      v.isRec) v.isUnsafe) v.isReflexive
    { s1 with buf := buf2 }
  | .ctorInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x46 } v.toConstantVal
    let buf2 := encBool (encVarNat (encVarNat (encVarNat (encName s1.buf v.induct) v.cidx) v.numParams) v.numFields) v.isUnsafe
    { s1 with buf := buf2 }
  | .recInfo v =>
    let s1 := encConstantVal { st with buf := st.buf.push 0x47 } v.toConstantVal
    let buf2 := encVarNat (encVarNat (encVarNat (encVarNat (encList encName s1.buf v.all)
      v.numParams) v.numIndices) v.numMotives) v.numMinors
    let s2 := encRecursorRules { s1 with buf := buf2 } v.rules
    { s2 with buf := encBool (encBool s2.buf v.k) v.isUnsafe }

def envChunkCount (total : Nat) : Nat :=
  (total + envDigestChunkSize - 1) / envDigestChunkSize

def hashEnvChunkGo (sorted : Array (Name × ConstantInfo)) (stop : Nat) :
    Nat → Nat → Sha256.State → ExprEncState → ByteArray
  | 0, _, sha, enc => (sha.update enc.buf).finish
  | fuel + 1, idx, sha, enc =>
    if idx < stop then
      if h : idx < sorted.size then
        let (k, ci) := sorted[idx]
        let (sha1, buf1) :=
          if enc.buf.size ≥ envDigestFlushBytes then
            (sha.update enc.buf, ByteArray.emptyWithCapacity (envDigestFlushBytes * 2))
          else
            (sha, enc.buf)
        let (memo1, nextId1) :=
          if enc.nextId ≥ envDigestMemoCap then ({}, 0) else (enc.memo, enc.nextId)
        let enc1 := encConstantInfo { buf := encName buf1 k, memo := memo1, nextId := nextId1 } ci
        hashEnvChunkGo sorted stop fuel (idx + 1) sha1 enc1
      else
        (sha.update enc.buf).finish
    else
      (sha.update enc.buf).finish

def hashEnvChunk (sorted : Array (Name × ConstantInfo)) (chunkIdx start count : Nat) : ByteArray :=
  let stop := min (start + count) sorted.size
  let tag := "regula:env-chunk:v2\n".toUTF8
  let buf0 := tag.copySlice 0 (ByteArray.emptyWithCapacity (envDigestFlushBytes * 2)) 0 tag.size false
  let header := encVarNat (encVarNat buf0 chunkIdx) (stop - start)
  hashEnvChunkGo sorted stop (stop - start) start Sha256.State.init
    { buf := header, memo := {}, nextId := 0 }

def foldEnvChunkDigests (totalCount : Nat) (digests : List ByteArray) : String :=
  let tag := "regula:env-table:v2\n".toUTF8
  let buf0 := tag.copySlice 0 (ByteArray.emptyWithCapacity (64 + digests.length * 40)) 0 tag.size false
  let header := encVarNat (encVarNat (encVarNat buf0 totalCount) envDigestChunkSize) digests.length
  let (bufFin, _) := digests.foldl (init := (header, 0)) fun (b, idx) d =>
    (encBytes (encVarNat b idx) d, idx + 1)
  Sha256.bytesToHex (Sha256.State.init.update bufFin).finish

def sortConstants (constants : Std.HashMap Name ConstantInfo) : Array (Name × ConstantInfo) :=
  qsortSmall constants.toArray fun a b => nameLt a.1 b.1

def envTableDigestSeq (constants : Std.HashMap Name ConstantInfo) : String :=
  let sorted := sortConstants constants
  let numChunks := envChunkCount sorted.size
  let digests := (List.range numChunks).map fun chunkIdx =>
    let start := chunkIdx * envDigestChunkSize
    let count := min envDigestChunkSize (sorted.size - start)
    hashEnvChunk sorted chunkIdx start count
  foldEnvChunkDigests sorted.size digests

def envTableDigest (constants : Std.HashMap Name ConstantInfo) : String :=
  let sorted := sortConstants constants
  let numChunks := envChunkCount sorted.size
  let tasks := (List.range numChunks).map fun chunkIdx =>
    let start := chunkIdx * envDigestChunkSize
    let count := min envDigestChunkSize (sorted.size - start)
    Task.spawn (prio := .default) fun _ =>
      hashEnvChunk sorted chunkIdx start count
  foldEnvChunkDigests sorted.size (tasks.map Task.get)

def claimedModulesDigest (modules : List Name) : String :=
  let sorted := modules.mergeSort nameLe
  let st := pushList pushName (Sha256.State.init.update "regula:claimed-modules:v1\n".toUTF8) sorted
  Sha256.bytesToHex st.finish

def unitKeyAt (plan : ReplayPlan) (u : Nat) : Name :=
  match plan.units[u]? with
  | some unit => unit.key
  | none => .anonymous

def chunkPlanDigest (plan : ReplayPlan) : String :=
  let st0 := pushNat (Sha256.State.init.update "regula:chunk-plan:v1\n".toUTF8) plan.units.size
  let st1 := pushList (fun s u => pushName s (unitKeyAt plan u)) st0 plan.order.toList
  let st2 := pushList (fun s b => pushList (fun s' u => pushName s' (unitKeyAt plan u)) s b.unitIndices.toList)
    st1 plan.batches.toList
  Sha256.bytesToHex st2.finish

def expectedCheckedBatches (shardIdx shardCount totalBatches : Nat) : Nat :=
  (List.range totalBatches).countP (shardSelects shardIdx shardCount)

structure ShardReceipt where
  schemaVersion : Nat
  regulaVersion : String
  leanVersion : String
  leanGithash : String
  route : String
  profile : String
  subjectDir : String
  claimedModuleCount : Nat
  claimedConstantCount : Nat
  claimedModulesDigest : String
  envTableDigest : String
  chunkPlanDigest : String
  totalUnits : Nat
  totalBatches : Nat
  shardIndex : Nat
  shardCount : Nat
  checkedBatchCount : Nat
  verdict : String
  deriving DecidableEq, Repr

structure VerifiedShards where
  route : ShardRoute
  profile : Profile
  shardCount : Nat
  envTableDigest : String
  claimedModuleCount : Nat
  claimedConstantCount : Nat
  totalUnits : Nat
  totalBatches : Nat
  deriving DecidableEq, Repr

def buildShardReceipt (leanVersion leanGithash : String) (route : ShardRoute) (profile : Profile)
    (subjectDir : String) (input : Regula.Closed.Input) (constants : Std.HashMap Name ConstantInfo)
    (plan : ReplayPlan) (shard : ShardSpec) : ShardReceipt where
  schemaVersion := schemaVersion
  regulaVersion := expectedRegulaVersion
  leanVersion := leanVersion
  leanGithash := leanGithash
  route := route.spelling
  profile := profile.spelling
  subjectDir := subjectDir
  claimedModuleCount := input.modules.length
  claimedConstantCount := input.claimedDecls.length
  claimedModulesDigest := claimedModulesDigest input.modules
  envTableDigest := envTableDigest constants
  chunkPlanDigest := chunkPlanDigest plan
  totalUnits := plan.units.size
  totalBatches := plan.batches.size
  shardIndex := shard.index
  shardCount := shard.count
  checkedBatchCount := expectedCheckedBatches shard.index shard.count plan.batches.size
  verdict := Verdict.pass.label

def expectedReceiptKeys : List String :=
  ["schema_version", "regula_version", "lean_version", "lean_githash",
    "route", "profile", "subject_dir", "claimed_module_count",
    "claimed_constant_count", "claimed_modules_digest", "env_table_digest",
    "chunk_plan_digest", "total_units", "total_batches", "shard_index",
    "shard_count", "checked_batch_count", "verdict"]

def renderReceiptJson (r : ShardReceipt) : String :=
  "{\n" ++
  s!"  \"schema_version\": {r.schemaVersion},\n" ++
  s!"  \"regula_version\": {Json.renderString r.regulaVersion},\n" ++
  s!"  \"lean_version\": {Json.renderString r.leanVersion},\n" ++
  s!"  \"lean_githash\": {Json.renderString r.leanGithash},\n" ++
  s!"  \"route\": {Json.renderString r.route},\n" ++
  s!"  \"profile\": {Json.renderString r.profile},\n" ++
  s!"  \"subject_dir\": {Json.renderString r.subjectDir},\n" ++
  s!"  \"claimed_module_count\": {r.claimedModuleCount},\n" ++
  s!"  \"claimed_constant_count\": {r.claimedConstantCount},\n" ++
  s!"  \"claimed_modules_digest\": {Json.renderString r.claimedModulesDigest},\n" ++
  s!"  \"env_table_digest\": {Json.renderString r.envTableDigest},\n" ++
  s!"  \"chunk_plan_digest\": {Json.renderString r.chunkPlanDigest},\n" ++
  s!"  \"total_units\": {r.totalUnits},\n" ++
  s!"  \"total_batches\": {r.totalBatches},\n" ++
  s!"  \"shard_index\": {r.shardIndex},\n" ++
  s!"  \"shard_count\": {r.shardCount},\n" ++
  s!"  \"checked_batch_count\": {r.checkedBatchCount},\n" ++
  s!"  \"verdict\": {Json.renderString r.verdict}\n" ++
  "}\n"

def keysUnique : List String → Bool
  | [] => true
  | k :: rest => !rest.contains k && keysUnique rest

def decodeNatField (pairs : List (String × Json)) (key : String) : Except String Nat :=
  match pairs.lookup key with
  | some (.num ⟨.ofNat n, 0⟩) => .ok n
  | some _ => .error s!"receipt field {key} must be a non-negative integer"
  | none => .error s!"receipt missing required field {key}"

def decodeStrField (pairs : List (String × Json)) (key : String) : Except String String :=
  match pairs.lookup key with
  | some (.str s) => .ok s
  | some _ => .error s!"receipt field {key} must be a string"
  | none => .error s!"receipt missing required field {key}"

def decodeReceiptJson (j : Json) : Except String ShardReceipt :=
  match j with
  | .obj kvs =>
    let pairs := kvs.toList
    let keys := pairs.map (·.1)
    if !keysUnique keys then
      .error "receipt JSON object contains duplicate keys"
    else if !keys.all (expectedReceiptKeys.contains ·) then
      .error "receipt JSON object contains unknown keys"
    else if keys.length != expectedReceiptKeys.length then
      .error s!"receipt JSON object must have exactly {expectedReceiptKeys.length} keys, got {keys.length}"
    else do
      let sv ← decodeNatField pairs "schema_version"
      let rv ← decodeStrField pairs "regula_version"
      let lv ← decodeStrField pairs "lean_version"
      let lg ← decodeStrField pairs "lean_githash"
      let rt ← decodeStrField pairs "route"
      let pr ← decodeStrField pairs "profile"
      let sd ← decodeStrField pairs "subject_dir"
      let cmc ← decodeNatField pairs "claimed_module_count"
      let ccc ← decodeNatField pairs "claimed_constant_count"
      let cmd ← decodeStrField pairs "claimed_modules_digest"
      let etd ← decodeStrField pairs "env_table_digest"
      let cpd ← decodeStrField pairs "chunk_plan_digest"
      let tu ← decodeNatField pairs "total_units"
      let tb ← decodeNatField pairs "total_batches"
      let si ← decodeNatField pairs "shard_index"
      let sc ← decodeNatField pairs "shard_count"
      let cbc ← decodeNatField pairs "checked_batch_count"
      let vd ← decodeStrField pairs "verdict"
      .ok {
        schemaVersion := sv
        regulaVersion := rv
        leanVersion := lv
        leanGithash := lg
        route := rt
        profile := pr
        subjectDir := sd
        claimedModuleCount := cmc
        claimedConstantCount := ccc
        claimedModulesDigest := cmd
        envTableDigest := etd
        chunkPlanDigest := cpd
        totalUnits := tu
        totalBatches := tb
        shardIndex := si
        shardCount := sc
        checkedBatchCount := cbc
        verdict := vd
      }
  | _ => .error "receipt JSON must be an object"

def receiptConsistentWith (expectedProfile : Profile) (expectedK : Nat)
    (r0 : ShardReceipt) (r : ShardReceipt) : Except String Unit :=
  if r.schemaVersion != schemaVersion then
    .error s!"unsupported receipt schema_version {r.schemaVersion}"
  else if (r.leanVersion, r.leanGithash) != Regula.Closed.pinnedLean then
    .error s!"receipt Lean toolchain {r.leanVersion} ({r.leanGithash}) does not match pinned toolchain"
  else if r.regulaVersion != expectedRegulaVersion then
    .error s!"receipt regula_version {r.regulaVersion} does not match expected {expectedRegulaVersion}"
  else if r.profile != expectedProfile.spelling then
    .error s!"receipt profile {r.profile} does not match expected {expectedProfile.spelling}"
  else if r.verdict != Verdict.pass.label then
    .error s!"receipt verdict {r.verdict} is not pass"
  else if r.route != r0.route then
    .error s!"receipt route {r.route} disagrees with {r0.route}"
  else if r.shardCount != expectedK then
    .error s!"receipt shard_count {r.shardCount} does not match expected {expectedK}"
  else if r.shardIndex ≥ expectedK then
    .error s!"receipt shard_index {r.shardIndex} is out of range for shard_count {expectedK}"
  else if !Sha256.isHex64 r.claimedModulesDigest || !Sha256.isHex64 r.envTableDigest || !Sha256.isHex64 r.chunkPlanDigest then
    .error "receipt digest field is not a 64-character lowercase hex SHA-256 digest"
  else if r.claimedModuleCount != r0.claimedModuleCount ||
      r.claimedConstantCount != r0.claimedConstantCount ||
      r.claimedModulesDigest != r0.claimedModulesDigest ||
      r.envTableDigest != r0.envTableDigest ||
      r.chunkPlanDigest != r0.chunkPlanDigest ||
      r.totalUnits != r0.totalUnits ||
      r.totalBatches != r0.totalBatches then
    .error "receipt environment or plan metadata disagrees across shards"
  else if r.checkedBatchCount != expectedCheckedBatches r.shardIndex expectedK r0.totalBatches then
    .error s!"receipt shard {r.shardIndex}/{expectedK} checked_batch_count {r.checkedBatchCount} disagrees with plan"
  else
    .ok ()

def shardIndicesBijective (expectedK : Nat) (receipts : List ShardReceipt) : Bool :=
  (List.range expectedK).all fun s =>
    (receipts.countP fun r => r.shardIndex == s) == 1

def verifyDecodedReceipts (expectedProfile : Profile) (expectedK : Nat)
    (receipts : List ShardReceipt) : Except String VerifiedShards :=
  if expectedK == 0 || expectedK > maxShardCount then
    .error s!"expected shard count {expectedK} must be between 1 and {maxShardCount}"
  else if receipts.length != expectedK then
    .error s!"expected {expectedK} shard receipts, got {receipts.length}"
  else
    match receipts with
    | [] => .error "no shard receipts provided"
    | r0 :: _ =>
      match ShardRoute.ofSpelling? r0.route with
      | none => .error s!"invalid receipt route {r0.route}"
      | some route => do
        let _ ← receipts.mapM (receiptConsistentWith expectedProfile expectedK r0)
        if !shardIndicesBijective expectedK receipts then
          .error s!"shard indices do not form a bijection onto 0..{expectedK - 1}"
        else if (receipts.map (·.checkedBatchCount)).sum != r0.totalBatches then
          .error "sum of checked_batch_count across shards disagrees with total_batches"
        else
          .ok {
            route := route
            profile := expectedProfile
            shardCount := expectedK
            envTableDigest := r0.envTableDigest
            claimedModuleCount := r0.claimedModuleCount
            claimedConstantCount := r0.claimedConstantCount
            totalUnits := r0.totalUnits
            totalBatches := r0.totalBatches
          }

def verifyShardReceiptsJson (expectedProfile : Profile) (expectedK : Nat)
    (jsons : List Json) : Except String VerifiedShards := do
  let receipts ← jsons.mapM decodeReceiptJson
  verifyDecodedReceipts expectedProfile expectedK receipts

def verifyShardReceipts (expectedProfile : Profile) (expectedK : Nat)
    (rawReceipts : List String) : Except String VerifiedShards := do
  let jsons ← rawReceipts.mapM fun raw =>
    match Json.parse raw with
    | .error e => .error s!"invalid receipt JSON: {e}"
    | .ok j => .ok j
  verifyShardReceiptsJson expectedProfile expectedK jsons

def digest16 (digest : String) : String :=
  String.ofList (digest.toList.take 16)

def VerifiedShards.passLine (v : VerifiedShards) : String :=
  Verdict.shardedPassLine v.shardCount (digest16 v.envTableDigest)

def parseVerifyShardsArgs (version commit : String) (args : List String) :
    Except String (Profile × Nat × List String) :=
  if (version, commit) != Regula.Closed.pinnedLean then
    .error s!"this revision of Regula reads only Lean 4.36.0, and this is Lean {version} ({commit})"
  else
    match args with
    | profileStr :: kStr :: paths =>
      match Profile.ofSpelling? profileStr with
      | none => .error s!"{profileStr} is no profile"
      | some profile =>
        match parseExpectedShardCount kStr with
        | none => .error s!"expected shard count must be an integer between 1 and {maxShardCount}, got {kStr}"
        | some expectedK =>
          if paths.length != expectedK then
            .error s!"expected {expectedK} receipt paths, got {paths.length}"
          else if paths.any (·.isEmpty) then
            .error "receipt path must not be empty"
          else
            .ok (profile, expectedK, paths)
    | _ => .error "usage: verify_shards <profile> <expected-K> <receipt-file-1> [<receipt-file-2> ...]"

end Regula.ShardReceipt
