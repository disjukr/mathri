/-
`P(a, x)` and `Q(a, x)` in binary64 as functions of the doubles (docs/gammainc.md), with FMA (`b`) or without; `K` is the exponential's
kernel, `R` the rows of the polynomials. With `A = max(a, 1)` and `gt` for `A < x`, for `2^-460 ≤ a ≤ 2^498` and `0 < x ≤ 2^498` (`kerF`):

    E > 745                             0 and 1
    a ≥ 1, x ≤ 4a, x ≥ a/2 (a/4 from 16 on)   Temme's form: P for x ≤ a, Q for x > a
    x ≤ A                               P: the series; for a < 1, 1 + a·H (and Q directly where E < 1)
    x > A                               Q: the fraction; for a < 1, a·C/x

The other arguments go through `coldF`.
-/
module

public import Mathri.Special.GammaInc.Large
public import Mathri.Special.GammaInc.SmallBox
public import Mathri.Special.GammaInc.ExpSAll
public import Mathri.Special.GammaInc.ExpRed

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The rows: the series (5 for `a < 1`), the fraction (4 and 5 for `a < 1`, `x ≤ 4` and above), Temme's sum. -/
structure Rows where
  F : ℕ → FProg
  C : ℕ → FProg
  S : ℕ → TemProg

def one : Binary64 := d64 4607182418800017408

/-- The row of `a` and `x`: 0 to 4 for `a` in `[1, 2)`, `[2, 4)`, `[4, 8)`, `[8, 16)` and from 16 on, 5 and 6 for `a < 1`. -/
def rowR (a x : Binary64) : BitVec 32 :=
  let e := ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) >>> 52).setWidth 32 - 1023#32
  if a < one then (if d64 4616189618054758400 < x then 6#32 else 5#32) else if e.toNat < (4#32).toNat then e else 4#32

/-- The exponent `E`, with its low part. -/
def eF (b : Bool) (a A ia x xN : Binary64) (off : BitVec 64) : Binary64 × Binary64 :=
  let q := xN * ia
  let s := ePair b A ia x (redX q xN) (cvt64F (redK q - off)) (redI q).toNat
  let e := eMul b A s.1 s.2
  let f := eSm b a x (if one < x then x else d64 0) s.1 s.2
  (if a < one then f.1 else e.1, if a < one then f.2 else e.2)

/-- Whether `x` is near `a`. -/
def midF (a A x : Binary64) : Bool :=
  let m := x * (if A < d64 4625196817309499392 then d64 4611686018427387904 else d64 4616189618054758400)
  let m := if a < one then d64 13830554455654793216 else m
  let y := if m < A then d64 9110782046170513408 else x
  !decide (d64 4616189618054758400 * A < y)

/-- Temme's form, `r` the row. -/
def temF (b : Bool) (R : Rows) (r : ℕ) (gt : Bool) (A ia sa x E El : Binary64) : Binary64 × Binary64 :=
  let S := (R.S r).S b A ia x
  let g := gPair b A ia sa
  let z := rAll b E El
  temSum b (if gt then one else d64 13830554455654793216) z.1 z.2 S.1 S.2 g.1 g.2

/-- The series: `a·H` for `a < 1`. -/
def serF (b : Bool) (R : Rows) (r : ℕ) (a A ia sa x : Binary64) : Binary64 × Binary64 :=
  let S := (R.F r).S b A (if a < one then a else ia) x
  let g := gPair b A ia sa
  pMul b S.1 S.2 (if a < one then a else g.1) (if a < one then d64 0 else g.2)

/-- The fraction. -/
def fracF (b : Bool) (R : Rows) (r : ℕ) (a A ia sa x : Binary64) : Binary64 × Binary64 :=
  let S := (R.C r).S b A (if a < one then a else ia) x
  let ix := one / x
  let n := if a < one then a else sa
  let h := n * ix
  let l := resid b h x n
  let l' := l + rootM b A ia sa
  pMul b S.1 S.2 h ((if a < one then l else l') * ix)

/-- `P` (`c = false`) or `Q` for `2^-460 ≤ a ≤ 2^498` and `0 < x ≤ 2^498`, with `xN = x·2^off`, `xN ≥ 2^-500`. -/
def kerF (b : Bool) (K : Ker64) (R : Rows) (c : Bool) (a x xN : Binary64) (off : BitVec 64) : Binary64 :=
  let A := if a < one then one else a
  let ia := one / A
  let E := eF b a A ia x xN off
  let gt := decide (A < x)
  if d64 4649764305120526336 < E.1 then (if gt = c then d64 0 else one)
  else
    let r := (rowR a x).toNat
    let sa := ExecFloat.Binary.sqrt A
    if midF a A x then
      let p := temF b R r gt A ia sa x E.1 E.2
      let v := tailE b K E.1 E.2 p.1 p.2
      if gt = c then v else comp v
    else if gt then
      let p := fracF b R r a A ia sa x
      let v := tailE b K E.1 E.2 p.1 p.2
      if gt = c then v else comp v
    else
      let m := serF b R r a A ia sa x
      let q := onePair m.1 m.2
      let v := tailE b K E.1 E.2 (if a < one then q.1 else m.1) (if a < one then q.2 else m.2)
      if a < one then
        (if c then (if E.1 < one then qH b K E.1 E.2 m.1 m.2 else comp v) else v)
      else if gt = c then v else comp v

/-- The word, `0` for `-0`: above that of `+∞` for NaN, a negative number and `-∞`. -/
def magW (u : BitVec 64) : BitVec 64 := if u = 0x8000000000000000#64 then 0#64 else u

def w2m460 : BitVec 64 := 0x2330000000000000#64
def w2p498 : BitVec 64 := 0x5f10000000000000#64
def wInf : BitVec 64 := 0x7ff0000000000000#64

/-- The arguments outside `[2^-460, 2^498]`. -/
def coldF (b : Bool) (K : Ker64) (R : Rows) (c : Bool) (a x : Binary64) : Binary64 :=
  let u := magW (bits64 a)
  let v := magW (bits64 x)
  if (if wInf.toNat < u.toNat then true else if wInf.toNat < v.toNat then true
      else if u = v then (if u = 0#64 then true else decide (u = wInf)) else false) = true then d64 0x7ff8000000000000
  else if u = 0#64 then (if c then d64 0 else one)
  else if (if w2p498.toNat < u.toNat then true else decide (w2p498.toNat < v.toNat)) = true then
    (if u = v then d64 4602678819172646912 else if decide (v.toNat < u.toNat) = c then one else d64 0)
  else if v = 0#64 then (if c then one else d64 0)
  else
    let t := decide (v.toNat < w2m460.toNat)
    if (if t then decide ((0x4008000000000000#64).toNat ≤ u.toNat) else false) = true then (if c then one else d64 0)
    else
      let xN := if t then x * d64 0x6570000000000000 else x
      let off := if t then 600#64 else 0#64
      if u.toNat < w2m460.toNat then
        (let p := decide (u.toNat < (0x0fd0000000000000#64).toNat)
        if c then kerF b K R c (a * if p then d64 0x66b0000000000000 else d64 0x5350000000000000) x xN off * (if p then d64 0x1930000000000000 else d64 0x2c90000000000000)
          else one)
      else kerF b K R c a x xN off

/-- Both words in the range. -/
def okW (u v : BitVec 64) : Bool :=
  if (u - w2m460).toNat < (0x3be0000000000001#64).toNat then decide ((v - w2m460).toNat < (0x3be0000000000001#64).toNat) else false

/-- `P` (`c = false`) or `Q`. -/
def pqF (b : Bool) (K : Ker64) (R : Rows) (c : Bool) (a x : Binary64) : Binary64 :=
  if okW (bits64 a) (bits64 x) = true then kerF b K R c a x x 0#64 else coldF b K R c a x

end Mathri.Special.GammaInc.F64
