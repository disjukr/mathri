/-
The small form of the binary32 inverses of the regularized incomplete beta function, for a first parameter `a < 2`, in binary64: with
`I = I_x(a, b)` and `p` the given probability (`v`, `w` stand for `p` and `1 - p`),

    (log p - log I)/a = K - log x - log(1 + g)/a,     K = log(p (1+r))/a - m,

`1 + r = Π_{i<8} (1 + a/(b+i))` and `c = b + 8` for `b < 8`, `r = 0` and `c = b` from there on, `m` the logarithm of
`Γ(a+c)/(Γ(c) Γ(1+a))` over `a`, and `g` the series of `Mathri.Special.BetaincReg.Small` with 25 terms, summed as a tree. The names of the C are
`bi_p7`, `bi_k`, `bi_mr`, `bi_tree`, `bi_smr`, `bi_smq`, `bi_exp`; `ma f` is `mathri_fma` or, without FMA, two operations.
-/
module

public import Mathri.Special.BetaincReg.F32.SmM
public import Mathri.Special.BetaincReg.F32.LogArg
public import Mathri.Special.GammaIncInv.LGData

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open Mathri.Special.BetaincReg.F32
open Mathri.Special.GammaIncInv (lgW0 lgW1)

/-- `p` and `s` with `Π_{1≤i≤7} (1 + a/(b+i)) = (p + a s)/p`. -/
def p7F (A B : Binary64) : Binary64 × Binary64 :=
  let B1 := B + cN 1
  let B2 := B + cN 2
  let B3 := B + cN 3
  let B4 := B + cN 4
  let B5 := B + cN 5
  let B6 := B + cN 6
  let B7 := B + cN 7
  let P23 := B2 * B3
  let S23 := A + (B2 + B3)
  let P45 := B4 * B5
  let S45 := A + (B4 + B5)
  let P67 := B6 * B7
  let S67 := A + (B6 + B7)
  let PA := B1 * P23
  let SA := P23 + S23 * (A + B1)
  let PB := P45 * P67
  let SB := S45 * (P67 + A * S67) + P45 * S67
  (PA * PB, SA * (PB + A * SB) + PA * SB)

/-- `log(Γ(1+a))/a`, `a < 2`. -/
def lgaF (A : Binary64) : Binary64 :=
  if A < cN 1 then estF (sqs (cN 2 * A - cN 1) 4) (cs64 lgW0) else estF (sqs (cN 2 * A - cN 3) 4) (cs64 lgW1)

/-- `m`, `C ≥ 8`. -/
def mrF (A C : Binary64) : Binary64 :=
  let V := cN 1 / C
  let U := cN 1 / (A + C)
  let LA := laF (A * V)
  lg0F C + (((LA - cN 1) + ((A - c64 wHalf) * LA * V + csF U V)) - lgaF A)

/-- `2^-5`. -/
def w32nd : Nat := 0x3fa0000000000000

/-- `v a - w b` from the exact one of `v`, `w`. -/
def nnF (A B V W : Binary64) : Binary64 :=
  if (if V < W then V else W) < c64 w32nd then (if V < W then (V * A - B) + V * B else (A - W * B) - W * A)
  else V * A - W * B

/-- `r6` of the C: `Π_{1≤i≤7} (1 + a/(b+i)) - 1`, or 0. -/
def r6F (A B : Binary64) : Binary64 := if B < cN 8 then A * (p7F A B).2 / (p7F A B).1 else cN 0

/-- `v (1 + r) - 1`. -/
def hKF (A B V W : Binary64) : Binary64 :=
  let E := if B < cN 8 then nnF A B V W * (cN 1 / B) else -W
  E + (r6F A B + E * r6F A B)

/-- `K`. -/
def kF (A B V W : Binary64) : Binary64 :=
  let H := hKF A B V W
  let G := decide (ExecFloat.Binary.abs H < c64 wHalf)
  let T1 := if B < cN 8 then cN 1 + A * (cN 1 / B) else cN 1
  logF G H (V * T1 * (cN 1 + r6F A B)) / A - mrF A (if B < cN 8 then B + cN 8 else B)

/-- A node of the tree: the product of the terms, their sum, and the common denominator. -/
abbrev Nd := Binary64 × Binary64 × Binary64

/-- `1/1, 1/2, …, 1/25`. -/
def wInv : List Nat :=
  [0x3ff0000000000000, 0x3fe0000000000000, 0x3fd5555555555555, 0x3fd0000000000000, 0x3fc999999999999a, 0x3fc5555555555555,
   0x3fc2492492492492, 0x3fc0000000000000, 0x3fbc71c71c71c71c, 0x3fb999999999999a, 0x3fb745d1745d1746, 0x3fb5555555555555,
   0x3fb3b13b13b13b14, 0x3fb2492492492492, 0x3fb1111111111111, 0x3fb0000000000000, 0x3fae1e1e1e1e1e1e, 0x3fac71c71c71c71c,
   0x3faaf286bca1af28, 0x3fa999999999999a, 0x3fa8618618618618, 0x3fa745d1745d1746, 0x3fa642c8590b2164, 0x3fa5555555555555,
   0x3fa47ae147ae147b]

/-- The `k`-th term, `p_k = (k - b) (x/k)` over `a + k`. -/
def lfF (A B X : Binary64) (k : ℕ) : Nd :=
  let P := (cN k - B) * (X * c64 (wInv.getD (k - 1) 0))
  let D := A + cN k
  (P * D, P, D)

/-- Two neighbours. -/
def jnF (f : Bool) (S T : Nd) : Nd := (S.1 * T.1, ma f S.1 T.2.1 (S.2.1 * T.2.2), S.2.2 * T.2.2)

/-- Neighbours by twos. -/
def j2F (f : Bool) (A B X : Binary64) (k : ℕ) : Nd := jnF f (lfF A B X k) (lfF A B X (k + 1))
def j4F (f : Bool) (A B X : Binary64) (k : ℕ) : Nd := jnF f (j2F f A B X k) (j2F f A B X (k + 2))
def j8F (f : Bool) (A B X : Binary64) (k : ℕ) : Nd := jnF f (j4F f A B X k) (j4F f A B X (k + 4))

/-- `g`. -/
def treeF (f : Bool) (A B X : Binary64) : Binary64 :=
  let T := jnF f (jnF f (j8F f A B X 1) (j8F f A B X 9)) (jnF f (j8F f A B X 17) (lfF A B X 25))
  A * (T.2.1 / T.2.2)

/-- `(log p - log I)/a`, with `K1 = 1 + GG`. -/
def smrF (A X K GG K1 : Binary64) : Binary64 := (K - lg0F X) - lgF K1 (GG - (K1 - cN 1)) / A

/-- `log 2` inverted, and the polynomial of `e^r`. -/
def wIL2 : Nat := 0x3ff71547652b82fe
def wSh : Nat := 0x4338000000000000
def wEx : List Nat :=
  [0x3ff000000028aef3, 0x3ff0000009b28d8b, 0x3fdfffffa4a83cd6, 0x3fc55540b6139d15, 0x3fa5558e160f3b98, 0x3f8126cace52ffdb, 0x3f56a87abacf5d34]

/-- `e^x` to about `2^-26`. -/
def expsF (T : Binary64) : Binary64 :=
  let S := T * c64 wIL2 + c64 wSh
  let R := T - (S - c64 wSh) * c64 wLn2
  let R2 := R * R
  let c := fun i => c64 (wEx.getD i 0)
  let P := (c 0 + c 1 * R) + R2 * ((c 2 + c 3 * R) + R2 * ((c 4 + c 5 * R) + R2 * c 6))
  P * ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits S) + 1023#64) <<< 52).toNat

/-- `a I` over the derivative of `I` in `log(x/(1-x))`. -/
def smqF (B X Y K1 : Binary64) : Binary64 :=
  K1 * expsF (-B * lgF Y (if c64 wHalf < X then cN 0 else (cN 1 - Y) - X))

end Mathri.Special.BetaincInv.F32
