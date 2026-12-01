module

public import Lean.Data.Json
public import Regula.Input
public import Regula.ReplayPartition
public import Regula.Sha256
public import Regula.Verdict

public section

namespace Regula.ShardReceipt

open Lean (ConstantInfo DataValue DefinitionSafety Expr Json JsonNumber KVMap Level Name
  QuotKind RecursorRule ReducibilityHints Syntax)
open Regula.Closed (Profile Verdict)
open Regula.ReplayPartition (ReplayPlan nameLe shardSelects)

def schemaVersion : Nat := 1

def expectedRegulaVersion : String := "0.17.0"

def maxShardCount : Nat := 1024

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

def pushBool (st : Sha256.State) (b : Bool) : Sha256.State :=
  st.pushByte (if b then 1 else 0)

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

def pushInt (st : Sha256.State) : Int → Sha256.State
  | .ofNat n => pushNat (st.pushByte 0x00) n
  | .negSucc n => pushNat (st.pushByte 0x01) n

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

def pushLevel (st : Sha256.State) : Level → Sha256.State
  | .zero => st.pushByte 0x10
  | .succ u => pushLevel (st.pushByte 0x11) u
  | .max u v => pushLevel (pushLevel (st.pushByte 0x12) u) v
  | .imax u v => pushLevel (pushLevel (st.pushByte 0x13) u) v
  | .param n => pushName (st.pushByte 0x14) n
  | .mvar id => pushName (st.pushByte 0x15) id.name

def pushPreresolved (st : Sha256.State) : Syntax.Preresolved → Sha256.State
  | .namespace ns => pushName (st.pushByte 0x20) ns
  | .decl n fields => pushList pushString (pushName (st.pushByte 0x21) n) fields

mutual
  def pushSyntax (st : Sha256.State) : Syntax → Sha256.State
    | .missing => st.pushByte 0x22
    | .node _ kind args =>
      let st1 := pushU64BE (pushName (st.pushByte 0x23) kind) args.size.toUInt64
      pushSyntaxList st1 args.toList
    | .atom _ val => pushString (st.pushByte 0x24) val
    | .ident _ rawVal val pre =>
      pushList pushPreresolved (pushName (pushString (st.pushByte 0x25) rawVal.toString) val) pre

  def pushSyntaxList (st : Sha256.State) : List Syntax → Sha256.State
    | [] => st
    | s :: rest => pushSyntaxList (pushSyntax st s) rest
end

def canonicalKVEntries (m : KVMap) : List (Name × DataValue) :=
  let (_, rev) := m.entries.foldl (init := (({} : Std.HashSet Name), [])) fun (seen, acc) (k, v) =>
    if seen.contains k then (seen, acc) else (seen.insert k, (k, v) :: acc)
  rev.mergeSort fun a b => nameLe a.1 b.1

def pushDataValue (st : Sha256.State) : DataValue → Sha256.State
  | .ofString v => pushString (st.pushByte 0x30) v
  | .ofBool v => pushBool (st.pushByte 0x31) v
  | .ofName v => pushName (st.pushByte 0x32) v
  | .ofNat v => pushNat (st.pushByte 0x33) v
  | .ofInt v => pushInt (st.pushByte 0x34) v
  | .ofSyntax v => pushSyntax (st.pushByte 0x35) v

def pushKVMap (st : Sha256.State) (m : KVMap) : Sha256.State :=
  pushList (fun s (k, v) => pushDataValue (pushName s k) v) st (canonicalKVEntries m)

def hashExpr (memo : Std.HashMap Expr ByteArray) (e : Expr) : ByteArray × Std.HashMap Expr ByteArray :=
  match memo[e]? with
  | some d => (d, memo)
  | none =>
    let (d, memo') :=
      match e with
      | .bvar idx =>
        ((pushNat (Sha256.State.init.pushByte 0x00) idx).finish, memo)
      | .fvar id =>
        ((pushName (Sha256.State.init.pushByte 0x01) id.name).finish, memo)
      | .mvar id =>
        ((pushName (Sha256.State.init.pushByte 0x02) id.name).finish, memo)
      | .sort u =>
        ((pushLevel (Sha256.State.init.pushByte 0x03) u).finish, memo)
      | .const n us =>
        ((pushList pushLevel (pushName (Sha256.State.init.pushByte 0x04) n) us).finish, memo)
      | .app fn arg =>
        let (hFn, m1) := hashExpr memo fn
        let (hArg, m2) := hashExpr m1 arg
        ((((Sha256.State.init.pushByte 0x05).update hFn).update hArg).finish, m2)
      | .lam _ ty body _ =>
        let (hTy, m1) := hashExpr memo ty
        let (hBody, m2) := hashExpr m1 body
        ((((Sha256.State.init.pushByte 0x06).update hTy).update hBody).finish, m2)
      | .forallE _ ty body _ =>
        let (hTy, m1) := hashExpr memo ty
        let (hBody, m2) := hashExpr m1 body
        ((((Sha256.State.init.pushByte 0x07).update hTy).update hBody).finish, m2)
      | .letE _ ty val body nondep =>
        let (hTy, m1) := hashExpr memo ty
        let (hVal, m2) := hashExpr m1 val
        let (hBody, m3) := hashExpr m2 body
        (((((pushBool (Sha256.State.init.pushByte 0x08) nondep).update hTy).update hVal).update hBody).finish, m3)
      | .lit (.natVal n) =>
        ((pushNat (Sha256.State.init.pushByte 0x09) n).finish, memo)
      | .lit (.strVal s) =>
        ((pushString (Sha256.State.init.pushByte 0x0a) s).finish, memo)
      | .mdata md body =>
        let (hBody, m1) := hashExpr memo body
        (((pushKVMap (Sha256.State.init.pushByte 0x0b) md).update hBody).finish, m1)
      | .proj s idx struct =>
        let (hStruct, m1) := hashExpr memo struct
        (((pushNat (pushName (Sha256.State.init.pushByte 0x0c) s) idx).update hStruct).finish, m1)
    (d, memo'.insert e d)

def pushHints (st : Sha256.State) : ReducibilityHints → Sha256.State
  | .opaque => st.pushByte 0x00
  | .abbrev => st.pushByte 0x01
  | .regular h => pushU32BE (st.pushByte 0x02) h

def pushSafety (st : Sha256.State) : DefinitionSafety → Sha256.State
  | .unsafe => st.pushByte 0x00
  | .safe => st.pushByte 0x01
  | .partial => st.pushByte 0x02

def pushQuotKind (st : Sha256.State) : QuotKind → Sha256.State
  | .type => st.pushByte 0x00
  | .ctor => st.pushByte 0x01
  | .lift => st.pushByte 0x02
  | .ind => st.pushByte 0x03

def pushConstantVal (st : Sha256.State) (memo : Std.HashMap Expr ByteArray) (v : Lean.ConstantVal) :
    Sha256.State × Std.HashMap Expr ByteArray :=
  let (hType, memo1) := hashExpr memo v.type
  let st1 := (pushList pushName (pushName st v.name) v.levelParams).update hType
  (st1, memo1)

def pushRecursorRules (st : Sha256.State) (memo : Std.HashMap Expr ByteArray) (rules : List RecursorRule) :
    Sha256.State × Std.HashMap Expr ByteArray :=
  rules.foldl (init := (pushU64BE st rules.length.toUInt64, memo)) fun (s, m) r =>
    let (hRhs, m1) := hashExpr m r.rhs
    ((pushNat (pushName s r.ctor) r.nfields).update hRhs, m1)

def pushConstantInfo (st : Sha256.State) (memo : Std.HashMap Expr ByteArray) (ci : ConstantInfo) :
    Sha256.State × Std.HashMap Expr ByteArray :=
  match ci with
  | .axiomInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x40) memo v.toConstantVal
    (pushBool st1 v.isUnsafe, m1)
  | .defnInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x41) memo v.toConstantVal
    let (hVal, m2) := hashExpr m1 v.value
    let st2 := pushList pushName (pushSafety (pushHints (st1.update hVal) v.hints) v.safety) v.all
    (st2, m2)
  | .thmInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x42) memo v.toConstantVal
    let (hVal, m2) := hashExpr m1 v.value
    (pushList pushName (st1.update hVal) v.all, m2)
  | .opaqueInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x43) memo v.toConstantVal
    let (hVal, m2) := hashExpr m1 v.value
    (pushList pushName (pushBool (st1.update hVal) v.isUnsafe) v.all, m2)
  | .quotInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x44) memo v.toConstantVal
    (pushQuotKind st1 v.kind, m1)
  | .inductInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x45) memo v.toConstantVal
    let st2 := pushBool (pushBool (pushBool (pushNat (pushList pushName (pushList pushName
      (pushNat (pushNat st1 v.numParams) v.numIndices) v.all) v.ctors) v.numNested)
      v.isRec) v.isUnsafe) v.isReflexive
    (st2, m1)
  | .ctorInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x46) memo v.toConstantVal
    let st2 := pushBool (pushNat (pushNat (pushNat (pushName st1 v.induct) v.cidx) v.numParams) v.numFields) v.isUnsafe
    (st2, m1)
  | .recInfo v =>
    let (st1, m1) := pushConstantVal (st.pushByte 0x47) memo v.toConstantVal
    let st2 := pushNat (pushNat (pushNat (pushNat (pushList pushName st1 v.all)
      v.numParams) v.numIndices) v.numMotives) v.numMinors
    let (st3, m2) := pushRecursorRules st2 m1 v.rules
    (pushBool (pushBool st3 v.k) v.isUnsafe, m2)

def envTableDigest (constants : Std.HashMap Name ConstantInfo) : String :=
  let sorted := constants.toList.mergeSort fun a b => nameLe a.1 b.1
  let st0 := pushNat (Sha256.State.init.update "regula:env-table:v1\n".toUTF8) sorted.length
  let (stFin, _) := sorted.foldl (init := (st0, ({} : Std.HashMap Expr ByteArray))) fun (st, memo) (k, ci) =>
    let memo0 := if memo.size ≥ 262144 then {} else memo
    pushConstantInfo (pushName st k) memo0 ci
  Sha256.bytesToHex stFin.finish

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

def ShardReceipt.toJson (r : ShardReceipt) : Json :=
  Json.mkObj [
    ("schema_version", Json.num (JsonNumber.fromNat r.schemaVersion)),
    ("regula_version", Json.str r.regulaVersion),
    ("lean_version", Json.str r.leanVersion),
    ("lean_githash", Json.str r.leanGithash),
    ("route", Json.str r.route),
    ("profile", Json.str r.profile),
    ("subject_dir", Json.str r.subjectDir),
    ("claimed_module_count", Json.num (JsonNumber.fromNat r.claimedModuleCount)),
    ("claimed_constant_count", Json.num (JsonNumber.fromNat r.claimedConstantCount)),
    ("claimed_modules_digest", Json.str r.claimedModulesDigest),
    ("env_table_digest", Json.str r.envTableDigest),
    ("chunk_plan_digest", Json.str r.chunkPlanDigest),
    ("total_units", Json.num (JsonNumber.fromNat r.totalUnits)),
    ("total_batches", Json.num (JsonNumber.fromNat r.totalBatches)),
    ("shard_index", Json.num (JsonNumber.fromNat r.shardIndex)),
    ("shard_count", Json.num (JsonNumber.fromNat r.shardCount)),
    ("checked_batch_count", Json.num (JsonNumber.fromNat r.checkedBatchCount)),
    ("verdict", Json.str r.verdict)
  ]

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

def decodeReceiptText (raw : String) : Except String ShardReceipt :=
  match Json.parse raw with
  | .error e => .error s!"invalid receipt JSON: {e}"
  | .ok j => decodeReceiptJson j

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
