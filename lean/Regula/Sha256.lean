module

public section

namespace Regula.Sha256

@[inline] def rotr (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def sigma0 (x : UInt32) : UInt32 :=
  (rotr x 7) ^^^ (rotr x 18) ^^^ (x >>> 3)

@[inline] def sigma1 (x : UInt32) : UInt32 :=
  (rotr x 17) ^^^ (rotr x 19) ^^^ (x >>> 10)

@[inline] def capSigma0 (x : UInt32) : UInt32 :=
  (rotr x 2) ^^^ (rotr x 13) ^^^ (rotr x 22)

@[inline] def capSigma1 (x : UInt32) : UInt32 :=
  (rotr x 6) ^^^ (rotr x 11) ^^^ (rotr x 25)

@[inline] def ch (e f g : UInt32) : UInt32 :=
  (e &&& f) ^^^ ((e ^^^ 0xffffffff) &&& g)

@[inline] def maj (a b c : UInt32) : UInt32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

@[inline] def wStep (w16 w15 w7 w2 : UInt32) : UInt32 :=
  w16 + sigma0 w15 + w7 + sigma1 w2

@[inline] def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

@[inline] def readU32BEFast (bs : ByteArray) (off : Nat) (h : off + 4 ≤ bs.size) : UInt32 :=
  (bs[off].toUInt32 <<< 24) |||
  (bs[off + 1].toUInt32 <<< 16) |||
  (bs[off + 2].toUInt32 <<< 8) |||
  bs[off + 3].toUInt32

@[inline] def readU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  if h : off + 4 ≤ bs.size then
    readU32BEFast bs off h
  else
    ((byteAt bs off).toUInt32 <<< 24) |||
    ((byteAt bs (off + 1)).toUInt32 <<< 16) |||
    ((byteAt bs (off + 2)).toUInt32 <<< 8) |||
    (byteAt bs (off + 3)).toUInt32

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

def compressWords (hw : HashWords)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : HashWords :=
  let a := hw.h0
  let b := hw.h1
  let c := hw.h2
  let d := hw.h3
  let e := hw.h4
  let f := hw.h5
  let g := hw.h6
  let h := hw.h7
  let t1 := h + capSigma1 e + ch e f g + 0x428a2f98 + w0
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let t1 := g + capSigma1 d + ch d e f + 0x71374491 + w1
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let t1 := f + capSigma1 c + ch c d e + 0xb5c0fbcf + w2
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let t1 := e + capSigma1 b + ch b c d + 0xe9b5dba5 + w3
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let t1 := d + capSigma1 a + ch a b c + 0x3956c25b + w4
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let t1 := c + capSigma1 h + ch h a b + 0x59f111f1 + w5
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let t1 := b + capSigma1 g + ch g h a + 0x923f82a4 + w6
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let t1 := a + capSigma1 f + ch f g h + 0xab1c5ed5 + w7
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let t1 := h + capSigma1 e + ch e f g + 0xd807aa98 + w8
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let t1 := g + capSigma1 d + ch d e f + 0x12835b01 + w9
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let t1 := f + capSigma1 c + ch c d e + 0x243185be + w10
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let t1 := e + capSigma1 b + ch b c d + 0x550c7dc3 + w11
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let t1 := d + capSigma1 a + ch a b c + 0x72be5d74 + w12
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let t1 := c + capSigma1 h + ch h a b + 0x80deb1fe + w13
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let t1 := b + capSigma1 g + ch g h a + 0x9bdc06a7 + w14
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let t1 := a + capSigma1 f + ch f g h + 0xc19bf174 + w15
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let w0 := wStep w0 w1 w9 w14
  let t1 := h + capSigma1 e + ch e f g + 0xe49b69c1 + w0
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let w1 := wStep w1 w2 w10 w15
  let t1 := g + capSigma1 d + ch d e f + 0xefbe4786 + w1
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let w2 := wStep w2 w3 w11 w0
  let t1 := f + capSigma1 c + ch c d e + 0x0fc19dc6 + w2
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let w3 := wStep w3 w4 w12 w1
  let t1 := e + capSigma1 b + ch b c d + 0x240ca1cc + w3
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let w4 := wStep w4 w5 w13 w2
  let t1 := d + capSigma1 a + ch a b c + 0x2de92c6f + w4
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let w5 := wStep w5 w6 w14 w3
  let t1 := c + capSigma1 h + ch h a b + 0x4a7484aa + w5
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let w6 := wStep w6 w7 w15 w4
  let t1 := b + capSigma1 g + ch g h a + 0x5cb0a9dc + w6
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let w7 := wStep w7 w8 w0 w5
  let t1 := a + capSigma1 f + ch f g h + 0x76f988da + w7
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let w8 := wStep w8 w9 w1 w6
  let t1 := h + capSigma1 e + ch e f g + 0x983e5152 + w8
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let w9 := wStep w9 w10 w2 w7
  let t1 := g + capSigma1 d + ch d e f + 0xa831c66d + w9
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let w10 := wStep w10 w11 w3 w8
  let t1 := f + capSigma1 c + ch c d e + 0xb00327c8 + w10
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let w11 := wStep w11 w12 w4 w9
  let t1 := e + capSigma1 b + ch b c d + 0xbf597fc7 + w11
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let w12 := wStep w12 w13 w5 w10
  let t1 := d + capSigma1 a + ch a b c + 0xc6e00bf3 + w12
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let w13 := wStep w13 w14 w6 w11
  let t1 := c + capSigma1 h + ch h a b + 0xd5a79147 + w13
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let w14 := wStep w14 w15 w7 w12
  let t1 := b + capSigma1 g + ch g h a + 0x06ca6351 + w14
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let w15 := wStep w15 w0 w8 w13
  let t1 := a + capSigma1 f + ch f g h + 0x14292967 + w15
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let w0 := wStep w0 w1 w9 w14
  let t1 := h + capSigma1 e + ch e f g + 0x27b70a85 + w0
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let w1 := wStep w1 w2 w10 w15
  let t1 := g + capSigma1 d + ch d e f + 0x2e1b2138 + w1
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let w2 := wStep w2 w3 w11 w0
  let t1 := f + capSigma1 c + ch c d e + 0x4d2c6dfc + w2
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let w3 := wStep w3 w4 w12 w1
  let t1 := e + capSigma1 b + ch b c d + 0x53380d13 + w3
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let w4 := wStep w4 w5 w13 w2
  let t1 := d + capSigma1 a + ch a b c + 0x650a7354 + w4
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let w5 := wStep w5 w6 w14 w3
  let t1 := c + capSigma1 h + ch h a b + 0x766a0abb + w5
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let w6 := wStep w6 w7 w15 w4
  let t1 := b + capSigma1 g + ch g h a + 0x81c2c92e + w6
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let w7 := wStep w7 w8 w0 w5
  let t1 := a + capSigma1 f + ch f g h + 0x92722c85 + w7
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let w8 := wStep w8 w9 w1 w6
  let t1 := h + capSigma1 e + ch e f g + 0xa2bfe8a1 + w8
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let w9 := wStep w9 w10 w2 w7
  let t1 := g + capSigma1 d + ch d e f + 0xa81a664b + w9
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let w10 := wStep w10 w11 w3 w8
  let t1 := f + capSigma1 c + ch c d e + 0xc24b8b70 + w10
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let w11 := wStep w11 w12 w4 w9
  let t1 := e + capSigma1 b + ch b c d + 0xc76c51a3 + w11
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let w12 := wStep w12 w13 w5 w10
  let t1 := d + capSigma1 a + ch a b c + 0xd192e819 + w12
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let w13 := wStep w13 w14 w6 w11
  let t1 := c + capSigma1 h + ch h a b + 0xd6990624 + w13
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let w14 := wStep w14 w15 w7 w12
  let t1 := b + capSigma1 g + ch g h a + 0xf40e3585 + w14
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let w15 := wStep w15 w0 w8 w13
  let t1 := a + capSigma1 f + ch f g h + 0x106aa070 + w15
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let w0 := wStep w0 w1 w9 w14
  let t1 := h + capSigma1 e + ch e f g + 0x19a4c116 + w0
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let w1 := wStep w1 w2 w10 w15
  let t1 := g + capSigma1 d + ch d e f + 0x1e376c08 + w1
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let w2 := wStep w2 w3 w11 w0
  let t1 := f + capSigma1 c + ch c d e + 0x2748774c + w2
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let w3 := wStep w3 w4 w12 w1
  let t1 := e + capSigma1 b + ch b c d + 0x34b0bcb5 + w3
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let w4 := wStep w4 w5 w13 w2
  let t1 := d + capSigma1 a + ch a b c + 0x391c0cb3 + w4
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let w5 := wStep w5 w6 w14 w3
  let t1 := c + capSigma1 h + ch h a b + 0x4ed8aa4a + w5
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let w6 := wStep w6 w7 w15 w4
  let t1 := b + capSigma1 g + ch g h a + 0x5b9cca4f + w6
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let w7 := wStep w7 w8 w0 w5
  let t1 := a + capSigma1 f + ch f g h + 0x682e6ff3 + w7
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  let w8 := wStep w8 w9 w1 w6
  let t1 := h + capSigma1 e + ch e f g + 0x748f82ee + w8
  let d := d + t1
  let h := t1 + capSigma0 a + maj a b c
  let w9 := wStep w9 w10 w2 w7
  let t1 := g + capSigma1 d + ch d e f + 0x78a5636f + w9
  let c := c + t1
  let g := t1 + capSigma0 h + maj h a b
  let w10 := wStep w10 w11 w3 w8
  let t1 := f + capSigma1 c + ch c d e + 0x84c87814 + w10
  let b := b + t1
  let f := t1 + capSigma0 g + maj g h a
  let w11 := wStep w11 w12 w4 w9
  let t1 := e + capSigma1 b + ch b c d + 0x8cc70208 + w11
  let a := a + t1
  let e := t1 + capSigma0 f + maj f g h
  let w12 := wStep w12 w13 w5 w10
  let t1 := d + capSigma1 a + ch a b c + 0x90befffa + w12
  let h := h + t1
  let d := t1 + capSigma0 e + maj e f g
  let w13 := wStep w13 w14 w6 w11
  let t1 := c + capSigma1 h + ch h a b + 0xa4506ceb + w13
  let g := g + t1
  let c := t1 + capSigma0 d + maj d e f
  let w14 := wStep w14 w15 w7 w12
  let t1 := b + capSigma1 g + ch g h a + 0xbef9a3f7 + w14
  let f := f + t1
  let b := t1 + capSigma0 c + maj c d e
  let w15 := wStep w15 w0 w8 w13
  let t1 := a + capSigma1 f + ch f g h + 0xc67178f2 + w15
  let e := e + t1
  let a := t1 + capSigma0 b + maj b c d
  {
    h0 := hw.h0 + a
    h1 := hw.h1 + b
    h2 := hw.h2 + c
    h3 := hw.h3 + d
    h4 := hw.h4 + e
    h5 := hw.h5 + f
    h6 := hw.h6 + g
    h7 := hw.h7 + h
  }

def compressBlock (hw : HashWords) (bs : ByteArray) (off : Nat) : HashWords :=
  if h : off + 64 ≤ bs.size then
    compressWords hw
      (readU32BEFast bs off (by omega))
      (readU32BEFast bs (off + 4) (by omega))
      (readU32BEFast bs (off + 8) (by omega))
      (readU32BEFast bs (off + 12) (by omega))
      (readU32BEFast bs (off + 16) (by omega))
      (readU32BEFast bs (off + 20) (by omega))
      (readU32BEFast bs (off + 24) (by omega))
      (readU32BEFast bs (off + 28) (by omega))
      (readU32BEFast bs (off + 32) (by omega))
      (readU32BEFast bs (off + 36) (by omega))
      (readU32BEFast bs (off + 40) (by omega))
      (readU32BEFast bs (off + 44) (by omega))
      (readU32BEFast bs (off + 48) (by omega))
      (readU32BEFast bs (off + 52) (by omega))
      (readU32BEFast bs (off + 56) (by omega))
      (readU32BEFast bs (off + 60) (by omega))
  else
    compressWords hw
      (readU32BE bs off)
      (readU32BE bs (off + 4))
      (readU32BE bs (off + 8))
      (readU32BE bs (off + 12))
      (readU32BE bs (off + 16))
      (readU32BE bs (off + 20))
      (readU32BE bs (off + 24))
      (readU32BE bs (off + 28))
      (readU32BE bs (off + 32))
      (readU32BE bs (off + 36))
      (readU32BE bs (off + 40))
      (readU32BE bs (off + 44))
      (readU32BE bs (off + 48))
      (readU32BE bs (off + 52))
      (readU32BE bs (off + 56))
      (readU32BE bs (off + 60))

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

def State.update (st : State) (bs : ByteArray) : State :=
  if bs.size == 0 then
    st
  else
    let totalLen' := st.totalLen + bs.size
    if st.buf.size == 0 then
      let fullCount := bs.size / 64
      let (hw', off) := compressFullBlocks bs fullCount 0 st.words
      let rem := bs.size - off
      let buf' := if rem == 0 then st.buf else bs.copySlice off (ByteArray.emptyWithCapacity 64) 0 rem false
      { words := hw', buf := buf', totalLen := totalLen' }
    else
      let need := 64 - st.buf.size
      if bs.size < need then
        let buf' := bs.copySlice 0 st.buf st.buf.size bs.size false
        { words := st.words, buf := buf', totalLen := totalLen' }
      else
        let firstBlock := bs.copySlice 0 st.buf st.buf.size need false
        let hw1 := compressBlock st.words firstBlock 0
        let restLen := bs.size - need
        let fullCount := restLen / 64
        let (hw2, off) := compressFullBlocks bs fullCount need hw1
        let rem := bs.size - off
        let buf' := if rem == 0 then ByteArray.emptyWithCapacity 64 else bs.copySlice off (ByteArray.emptyWithCapacity 64) 0 rem false
        { words := hw2, buf := buf', totalLen := totalLen' }

def pushZeroBytesGo : Nat → ByteArray → ByteArray
  | 0, acc => acc
  | k + 1, acc => pushZeroBytesGo k (acc.push 0)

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
  let pad0 := pushZeroBytesGo padZeros ((ByteArray.emptyWithCapacity (padZeros + 9)).push 0x80)
  let pad := (((((((pad0.push ((bitLen >>> 56).toUInt8)).push ((bitLen >>> 48).toUInt8)).push
    ((bitLen >>> 40).toUInt8)).push ((bitLen >>> 32).toUInt8)).push
    ((bitLen >>> 24).toUInt8)).push ((bitLen >>> 16).toUInt8)).push
    ((bitLen >>> 8).toUInt8)).push bitLen.toUInt8
  let stFin := st.update pad
  wordsToBytes stFin.words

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

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isHex64 (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all isLowerHexChar

end Regula.Sha256
