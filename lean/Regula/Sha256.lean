module

public section

namespace Regula.Sha256

def kTable : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

def readU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt bs off).toUInt32 <<< 24) |||
  ((byteAt bs (off + 1)).toUInt32 <<< 16) |||
  ((byteAt bs (off + 2)).toUInt32 <<< 8) |||
  (byteAt bs (off + 3)).toUInt32

def initWordsGo (bs : ByteArray) (off : Nat) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | k + 1, acc =>
    let i := acc.size
    initWordsGo bs off k (acc.push (readU32BE bs (off + i * 4)))

def extendWordsGo : Nat → Array UInt32 → Array UInt32
  | 0, w => w
  | k + 1, w =>
    let i := w.size
    let w15 := w.getD (i - 15) 0
    let w2 := w.getD (i - 2) 0
    let s0 := (rotr w15 7) ^^^ (rotr w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr w2 17) ^^^ (rotr w2 19) ^^^ (w2 >>> 10)
    let next := w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1
    extendWordsGo k (w.push next)

def buildSchedule (bs : ByteArray) (off : Nat) : Array UInt32 :=
  extendWordsGo 48 (initWordsGo bs off 16 (Array.mkEmpty 64))

structure HashWords where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving DecidableEq, Repr

def initWords : HashWords where
  h0 := 0x6a09e667
  h1 := 0xbb67ae85
  h2 := 0x3c6ef372
  h3 := 0xa54ff53a
  h4 := 0x510e527f
  h5 := 0x9b05688c
  h6 := 0x1f83d9ab
  h7 := 0x5be0cd19

def compressRounds (w : Array UInt32) : Nat → Nat → HashWords → HashWords
  | 0, _, s => s
  | k + 1, i, s =>
    let s1 := (rotr s.h4 6) ^^^ (rotr s.h4 11) ^^^ (rotr s.h4 25)
    let ch := (s.h4 &&& s.h5) ^^^ ((s.h4 ^^^ 0xffffffff) &&& s.h6)
    let temp1 := s.h7 + s1 + ch + kTable.getD i 0 + w.getD i 0
    let s0 := (rotr s.h0 2) ^^^ (rotr s.h0 13) ^^^ (rotr s.h0 22)
    let maj := (s.h0 &&& s.h1) ^^^ (s.h0 &&& s.h2) ^^^ (s.h1 &&& s.h2)
    let temp2 := s0 + maj
    let next : HashWords := {
      h0 := temp1 + temp2
      h1 := s.h0
      h2 := s.h1
      h3 := s.h2
      h4 := s.h3 + temp1
      h5 := s.h4
      h6 := s.h5
      h7 := s.h6
    }
    compressRounds w k (i + 1) next

def compressBlock (hw : HashWords) (bs : ByteArray) (off : Nat) : HashWords :=
  let w := buildSchedule bs off
  let r := compressRounds w 64 0 hw
  {
    h0 := hw.h0 + r.h0
    h1 := hw.h1 + r.h1
    h2 := hw.h2 + r.h2
    h3 := hw.h3 + r.h3
    h4 := hw.h4 + r.h4
    h5 := hw.h5 + r.h5
    h6 := hw.h6 + r.h6
    h7 := hw.h7 + r.h7
  }

structure State where
  words : HashWords
  buf : ByteArray
  totalLen : Nat

def State.init : State where
  words := initWords
  buf := ByteArray.emptyWithCapacity 64
  totalLen := 0

def State.pushByte (st : State) (b : UInt8) : State :=
  let buf' := st.buf.push b
  let len' := st.totalLen + 1
  if buf'.size == 64 then
    { words := compressBlock st.words buf' 0, buf := ByteArray.emptyWithCapacity 64, totalLen := len' }
  else
    { words := st.words, buf := buf', totalLen := len' }

def compressFullBlocks (bs : ByteArray) : Nat → Nat → HashWords → HashWords × Nat
  | 0, off, hw => (hw, off)
  | k + 1, off, hw =>
    compressFullBlocks bs k (off + 64) (compressBlock hw bs off)

def copySliceGo (bs : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | k + 1, off, acc =>
    copySliceGo bs k (off + 1) (acc.push (byteAt bs off))

def State.update (st : State) (bs : ByteArray) : State :=
  if bs.size == 0 then
    st
  else
    let totalLen' := st.totalLen + bs.size
    if st.buf.size == 0 then
      let fullCount := bs.size / 64
      let (hw', off) := compressFullBlocks bs fullCount 0 st.words
      let rem := bs.size - off
      let buf' := copySliceGo bs rem off (ByteArray.emptyWithCapacity 64)
      { words := hw', buf := buf', totalLen := totalLen' }
    else
      let need := 64 - st.buf.size
      if bs.size < need then
        let buf' := copySliceGo bs bs.size 0 st.buf
        { words := st.words, buf := buf', totalLen := totalLen' }
      else
        let firstBlock := copySliceGo bs need 0 st.buf
        let hw1 := compressBlock st.words firstBlock 0
        let restLen := bs.size - need
        let fullCount := restLen / 64
        let (hw2, off) := compressFullBlocks bs fullCount need hw1
        let rem := bs.size - off
        let buf' := copySliceGo bs rem off (ByteArray.emptyWithCapacity 64)
        { words := hw2, buf := buf', totalLen := totalLen' }

def pushZerosGo : Nat → State → State
  | 0, st => st
  | k + 1, st => pushZerosGo k (st.pushByte 0)

def pushU32BEBytes (bs : ByteArray) (v : UInt32) : ByteArray :=
  (((bs.push ((v >>> 24).toUInt8)).push ((v >>> 16).toUInt8)).push ((v >>> 8).toUInt8)).push v.toUInt8

def wordsToBytes (hw : HashWords) : ByteArray :=
  let b0 := pushU32BEBytes (ByteArray.emptyWithCapacity 32) hw.h0
  let b1 := pushU32BEBytes b0 hw.h1
  let b2 := pushU32BEBytes b1 hw.h2
  let b3 := pushU32BEBytes b2 hw.h3
  let b4 := pushU32BEBytes b3 hw.h4
  let b5 := pushU32BEBytes b4 hw.h5
  let b6 := pushU32BEBytes b5 hw.h6
  pushU32BEBytes b6 hw.h7

def State.finish (st : State) : ByteArray :=
  let bitLen : Nat := st.totalLen * 8
  let rem := (st.totalLen + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let st1 := st.pushByte 0x80
  let st2 := pushZerosGo padZeros st1
  let st3 := st2.pushByte ((bitLen >>> 56).toUInt8)
  let st4 := st3.pushByte ((bitLen >>> 48).toUInt8)
  let st5 := st4.pushByte ((bitLen >>> 40).toUInt8)
  let st6 := st5.pushByte ((bitLen >>> 32).toUInt8)
  let st7 := st6.pushByte ((bitLen >>> 24).toUInt8)
  let st8 := st7.pushByte ((bitLen >>> 16).toUInt8)
  let st9 := st8.pushByte ((bitLen >>> 8).toUInt8)
  let st10 := st9.pushByte (bitLen.toUInt8)
  wordsToBytes st10.words

def sha256 (msg : ByteArray) : ByteArray :=
  (State.init.update msg).finish

def hexDigit (n : UInt8) : Char :=
  if n < 10 then
    Char.ofNat ('0'.toNat + n.toNat)
  else
    Char.ofNat ('a'.toNat + (n.toNat - 10))

def bytesToHexGo (bs : ByteArray) : Nat → Nat → List Char → List Char
  | 0, _, acc => acc.reverse
  | k + 1, i, acc =>
    let b := byteAt bs i
    let hi := hexDigit (b >>> 4)
    let lo := hexDigit (b &&& 0x0f)
    bytesToHexGo bs k (i + 1) (lo :: hi :: acc)

def bytesToHex (bs : ByteArray) : String :=
  String.ofList (bytesToHexGo bs bs.size 0 [])

def sha256Hex (msg : ByteArray) : String :=
  bytesToHex (sha256 msg)

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isHex64 (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all isLowerHexChar

end Regula.Sha256
