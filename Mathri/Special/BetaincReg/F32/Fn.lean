/-
`betainc_regf(a, b, x)`, the regularized incomplete beta function `I_x(a, b)`, in binary64 with one rounding to binary32
(docs/betainc_reg.md). With `y = 1 - x`, `r = a + b` and `d = r·x - a`:

    a, b ≥ 8,  3·|d| ≤ b·x + a·y    the uniform form (`F32.MidE`, `F32.Mid`): the smaller of `I` and `1 - I`, about, is
                                    e^-E·(erfcx(√E)/2 ± S(c, m, w)·√(c/(2π)))
    else, by the side of `d` or (one of them below 8) of `z·(a + b + 2) - (min + 1)`, `V = I_x(a, b)` or `V = 1 - I_y(b, a)`:
      the parameter taken for `a` below 1 on the second side
                                    `1 - I = 1 - T·(1 + g)` by a series (`F32.SmR`)
      else                          `x^a·y^b/B(a, b)` times a continued fraction of 14 steps (`F32.Pref`, `F32.Loop`)

One text serves the programs with FMA (`f = true`) and without. The programs of `exp` and `expm1` are called.
-/
module

public import Mathri.Special.BetaincReg.F32.Mid
public import Mathri.Special.BetaincReg.F32.SmR
public import Mathri.Special.BetaincReg.F32.Lam
public import Mathri.Log.F64.PnRed
public import Mathri.IR.Three

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log (wAdd9)
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data

/-! ## The model -/

def wm1 : Nat := 0xbff0000000000000
def wmH : Nat := 0xbfe0000000000000
/-- `3 + 2^-20`. -/
def w3 : Nat := 0x4008000080000000

def ge8 (Z : Binary64) : Bool := if Z < cN 8 then false else true
def ge0 (Z : Binary64) : Bool := if Z < cN 0 then false else true

/-- Positive for the second side, where one of `a` and `b`, `M` the smaller, is below 8. -/
def sideF (A B X Y R M : Binary64) : Binary64 :=
  let R2 := R + cN 2
  let Z := if A < B then X else Y
  let T := if M < cN 1 then Z * (if R2 < cN 6 then cN 6 else R2) - cN 3 else Z * R2 - (M + cN 1)
  if A < B then T else -T

/-- `a + b ≥ 8`. -/
def crF (A B R : Binary64) : Bool := decide (cN 8 < if (if A < B then B else A) < cN 8 then R else cN 9)

/-- `d/a ≥ -1/2`, with `a` large. -/
def gfl (Q : Binary64) (c : Bool) : Bool := if Q < c64 wmH then false else c

/-- By the fraction. -/
def farF (K : Ker) (f : Bool) (A B X Y D R : Binary64) (s : Bool) : Binary32 :=
  let cA := ge8 A
  let cB := ge8 B
  let cR := crF A B R
  let g := gfl (D * (cN 1 / A)) cA
  outV s (expF g cA cB cR A B R X Y D) (vF K f g cA cB cR A B R X Y D)

/-- By the uniform form. -/
def midF (K : Ker) (f : Bool) (A B D S0 : Binary64) : Binary32 :=
  outM (ge0 D) (miE A B D) (miV K (ge0 D) (miR f A B D S0) (miE A B D))

/-- The kernel, on finite `a, b > 0` and `0 < x < 1`. -/
def kerF (K : Ker) (f : Bool) (A B X : Binary64) : Binary32 :=
  let Y := cN 1 - X
  let D := lamF A B X
  let S0 := s0F A B X
  let M := if A < B then A else B
  if (if M < cN 8 then c64 wm1 else S0) < c64 w3 * (if D < cN 0 then -D else D) then
    let R := A + B
    let s := decide (cN 0 < if M < cN 8 then sideF A B X Y R M else D)
    let A1 := if s then B else A
    let B1 := if s then A else B
    let X1 := if s then Y else X
    if (if s then A1 else cN 1) < cN 1 then rndF (smF K A1 B1 X1)
    else farF K f A1 B1 X1 (if s then X else Y) (if s then -D else D) R s
  else midF K f A B D S0

/-! ## The arguments outside `a, b > 0`, `0 < x < 1`, on their words -/

/-- NaN or outside `[0, 1]`. -/
def badX (u : BitVec 32) : Bool :=
  if decide (u = 0x80000000#32) then false else decide ((0x3f800000#32).toNat < u.toNat)
def oneW (u : BitVec 32) : Bool := decide (u = 0x3f800000#32)

def coldF (ua ub ux : BitVec 32) : Binary32 :=
  if badW ua then nan32 else if badW ub then nan32 else if badX ux then nan32
  else if zeroW ua && zeroW ub then nan32
  else if infW ua && infW ub then nan32
  else if zeroW ux then F32.zero32
  else if oneW ux then one32
  else if zeroW ua then one32
  else if infW ub then one32
  else F32.zero32

/-- `a` and `b` finite and positive, `0 < x < 1`. -/
def goodW (ua ub ux : BitVec 32) : Bool :=
  if (ua - 1#32).toNat < (0x7f7fffff#32).toNat then
    (if (ub - 1#32).toNat < (0x7f7fffff#32).toNat then decide ((ux - 1#32).toNat < (0x3f7fffff#32).toNat) else false)
  else false

def fnF (K : Ker) (f : Bool) (a b x : Binary32) : Binary32 :=
  if goodW (F32.wordOf a) (F32.wordOf b) (F32.wordOf x) then kerF K f (extF a) (extF b) (extF x)
  else coldF (F32.wordOf a) (F32.wordOf b) (F32.wordOf x)

/-! ## The program -/

/-- The names of the C functions called. -/
structure Names where
  ex : String
  em : String
  lam : String
  lg0 : String
  lg : String
  rg : String
  g : String
  e : String
  s : String
  lo : String
  gs : String
  sm : String
  mid : String
  far : String
  ker : String

/-! Calls. The short parts are `hot`: the inverse uses them too, so that they are functions of files of their own, and calls would cost `betainc_regf`
up to a fifth of its throughput. -/

def call1 (nm : String) (b : Exp [.f64] .f64) {Γ : List Ty} (Z : Exp Γ .f64) (k : Inline := .dontCare) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["z"]) nm k b (.tcons Z .tnil)
def call2n (nm : String) (ps : List String) (b : Exp [.f64, .f64] .f64) {Γ : List Ty} (A X : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ps) nm .hot b (.tcons A (.tcons X .tnil))
def call3 (nm : String) (ps : List String) (b : Exp [.f64, .f64, .f64] .f64) {Γ : List Ty} (A B X : Exp Γ .f64) (k : Inline := .dontCare) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ps) nm k b (.tcons A (.tcons B (.tcons X .tnil)))

def ge8I {Γ : List Ty} (Z : Exp Γ .f64) : Exp Γ .bool := .ite (.lt64 Z (.f64 (wN 8))) (.bconst false) (.bconst true)
def ge0I {Γ : List Ty} (Z : Exp Γ .f64) : Exp Γ .bool := .ite (.lt64 Z (.f64 (wN 0))) (.bconst false) (.bconst true)
def crI {Γ : List Ty} (A B R : Exp Γ .f64) : Exp Γ .bool :=
  .lt64 (.f64 (wN 8)) (.ite (.lt64 (.ite (.lt64 A B) B A) (.f64 (wN 8))) R (.f64 (wN 9)))
def gflI {Γ : List Ty} (Q : Exp Γ .f64) (c : Exp Γ .bool) : Exp Γ .bool := .ite (.lt64 Q (.f64 wmH)) (.bconst false) c
/-- 0 or 1. -/
def endI {Γ : List Ty} (s : Exp Γ .bool) : Exp Γ .f32 := .ite s (.f32 0x3f800000) (.f32 0)

/-- `lamF`, a function of `a`, `b` and `x`. -/
def lamBody : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "x (a+b) - a: the products are exact, the rounding error of their sum is added at the end.") <|
  .let_ "p" (.mul64 (v# 0) (v# 1)) <|
  .let_ "q" (.mul64 (v# 1) (v# 3)) <|
  .let_ "h" (.add64 (v# 1) (v# 0)) <|
  .let_ "u" (.sub64 (v# 0) (v# 2)) <|
  .add64 (.sub64 (v# 1) (v# 6)) (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))

/-- `lg0F`. -/
def lg0Body : Exp [.f64] .f64 :=
  .note (.rem "log(h): h = 2^k m, log(m) = 2s (1 + s^2/3 + s^4/5 + ...), s = (m-1)/(m+1).") <|
  .let_ "w" (.bits64 (v# 0)) <|
  .let_ "k" (.shr (.iadd (v# 0) (.word wAdd9)) 52) <|
  .let_ "m" (.ofBits64 (.iadd (.isub (v# 1) (.shl (v# 0) 52)) (.word 0x4000000000000000#64))) <|
  .let_ "s" (.div64 (.sub64 (v# 0) (.f64 (wN 1))) (.add64 (v# 0) (.f64 (wN 1)))) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "p" (estIR [(.succ (.succ (.succ .zero))), (.succ (.succ .zero)), (.succ .zero), .zero] (f64s wB)) <|
  .let_ "e" (.sub64 (.ofBits64 (.iadd (v# 7) (.word 0x4330000000000000#64))) (.f64 0x4330000000000400)) <|
  .add64 (.mul64 (v# 0) (.f64 wLn2)) (.mul64 (.add64 (v# 6) (v# 6)) (.add64 (.f64 (wN 1)) (.mul64 (v# 5) (v# 1))))

def lg0C (n : Names) {Γ : List Ty} (H : Exp Γ .f64) : Exp Γ .f64 := call1 n.lg0 lg0Body H .hot

/-- `lgF`, a function of `h` and `l`. -/
def lgBody (n : Names) : Exp [.f64, .f64] .f64 := .add64 (lg0C n (v# 1)) (.div64 (v# 0) (v# 1))

/-- `rgF`. -/
def rgBody : Exp [.f64] .f64 :=
  .note (.rem "1/Gamma(1+z), 0 <= z <= 8: a polynomial for each unit interval, in t = 2 (z - floor(z)) - 1.") <|
  .let_ "w" (.bits64 (.add64 (v# 0) (.f64 (wN 16)))) <|
  .let_ "i" (.imul (.trunc (.and (.shr (v# 0) 48) (.word 15#64))) (.word 12#32)) <|
  .let_ "d" (.sub64 (v# 2) (.sub64 (.ofBits64 (.shl (.shr (v# 1) 48) 48)) (.f64 (wN 16)))) <|
  .let_ "t" (.sub64 (.add64 (v# 0) (v# 0)) (.f64 (wN 1))) <|
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  estIR [(.succ (.succ (.succ .zero))), (.succ (.succ .zero)), (.succ .zero), .zero] ((List.range 12).map fun j : ℕ => .ofBits64 (.table "betainc_rgamma" rgTab (.iadd (v# 5) (.word (BitVec.ofNat 32 j)))))

/-- `hF`. -/
def hBody : Exp [.f64] .f64 :=
  .note (.rem "exp(-(log(Gamma(1/u)) - Stirling's formula without its series)) = 1 - u/12 + ...") <|
  .let_ "u2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  estIR [(.succ (.succ .zero)), (.succ .zero), .zero] (f64s wH)

/-- `eSF`, a function of `a` and `d`. -/
def eBody : Exp [.f64, .f64] .f64 :=
  .note (.rem "d - a log(1+d/a) = w (d - 2a w^2 (1/3 + w^2/5 + ...)), w = d/(2a+d).") <|
  .let_ "a2" (.add64 (v# 1) (v# 1)) <|
  .let_ "w" (.div64 (v# 1) (.add64 (v# 0) (v# 1))) <|
  .let_ "w2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w22" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w24" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w28" (.mul64 (v# 0) (v# 0)) <|
  .let_ "p" (estIR [(.succ (.succ (.succ .zero))), (.succ (.succ .zero)), (.succ .zero), .zero] (f64s wA)) <|
  .mul64 (v# 5) (.sub64 (v# 7) (.mul64 (.mul64 (v# 6) (v# 4)) (v# 0)))

/-- `sF`, a function of `c`, `m` and `w`. -/
def sBody (f : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "The correction S(c, m, w) = S0(m, w) + c S1(m, w) + ... + c^5 S5(m, w).") <|
  .let_ "m2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "m4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "m8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w2" (.mul64 (v# 3) (v# 3)) <|
  .let_ "w4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "s0" (sP0.ir f [(v# 7), (v# 5), (v# 4), (v# 3), (v# 6), (v# 2), (v# 1), (v# 0)]) <|
  .let_ "s1" (sP1.ir f [(v# 8), (v# 6), (v# 5), (v# 4), (v# 7), (v# 3), (v# 2), (v# 1)]) <|
  .let_ "s2" (sP2.ir f [(v# 9), (v# 7), (v# 6), (v# 5), (v# 8), (v# 4), (v# 3), (v# 2)]) <|
  .let_ "s3" (sP3.ir f [(v# 10), (v# 8), (v# 7), (v# 6), (v# 9), (v# 5), (v# 4), (v# 3)]) <|
  .let_ "s4" (sP4.ir f [(v# 11), (v# 9), (v# 8), (v# 7), (v# 10), (v# 6), (v# 5), (v# 4)]) <|
  .let_ "s5" (sP5.ir f [(v# 12), (v# 10), (v# 9), (v# 8), (v# 11), (v# 7), (v# 6), (v# 5)]) <|
  .let_ "c2" (.mul64 (v# 14) (v# 14)) <|
  maIR f (.mul64 (v# 0) (v# 0)) (maIR f (v# 15) (v# 1) (v# 2)) (maIR f (v# 0) (maIR f (v# 15) (v# 3) (v# 4)) (maIR f (v# 15) (v# 5) (v# 6)))

def icIR {Γ : List Ty} (A : Exp Γ .f64) (n : ℕ) : Exp Γ .f64 := .div64 (.f64 (wN 1)) (.add64 A (.f64 (wN (2 * n + 1))))
def nbIR {Γ : List Ty} (B X : Exp Γ .f64) (n : ℕ) : Exp Γ .f64 := .mul64 (.mul64 (.f64 (wN n)) (.sub64 B (.f64 (wN n)))) X
def alIR {Γ : List Ty} (A R X N I : Exp Γ .f64) (n : ℕ) : Exp Γ .f64 :=
  .mul64 (.mul64 (.mul64 (.mul64 (.mul64 (.add64 A (.f64 (wN (n - 1)))) (.add64 R (.f64 (wN (n - 1))))) N) X) I) I
def beIR (f : Bool) {Γ : List Ty} (A Y L N I J : Exp Γ .f64) (n : ℕ) : Exp Γ .f64 :=
  maIR f N I (maIR f (.mul64 (.add64 A (.f64 (wN n))) J)
    (.add64 (.add64 L (.f64 (wN 1))) (.mul64 (.f64 (wN n)) (.add64 (.f64 (wN 1)) Y))) (.f64 (wN n)))

/-- `loG`. -/
def loIR (f : Bool) : (m n : ℕ) → {Γ : List Ty} → (A B R X Y L I P' P Q' Q : Var Γ .f64) → Exp Γ .f64
  | 0, _, _, _, _, _, _, _, _, _, _, P, _, Q => .div64 (.var P) (.var Q)
  | m + 1, n, _, A, B, R, X, Y, L, I, P', P, Q', Q =>
    .let_ "j" (icIR (.var A) n) <|
    .let_ "nx" (nbIR (.var B.succ) (.var X.succ) n) <|
    .let_ "s" (alIR (.var A.succ.succ) (.var R.succ.succ) (.var X.succ.succ) (v# 0) (.var I.succ.succ) n) <|
    .let_ "t" (beIR f (.var A.succ.succ.succ) (.var Y.succ.succ.succ) (.var L.succ.succ.succ) (v# 1) (.var I.succ.succ.succ) (v# 2) n) <|
    .let_ "p" (maIR f (v# 0) (.var P.succ.succ.succ.succ) (.mul64 (v# 1) (.var P'.succ.succ.succ.succ))) <|
    .let_ "q" (maIR f (v# 1) (.var Q.succ.succ.succ.succ.succ) (.mul64 (v# 2) (.var Q'.succ.succ.succ.succ.succ))) <|
    loIR f m (n + 1) A.succ.succ.succ.succ.succ.succ B.succ.succ.succ.succ.succ.succ R.succ.succ.succ.succ.succ.succ
      X.succ.succ.succ.succ.succ.succ Y.succ.succ.succ.succ.succ.succ L.succ.succ.succ.succ.succ.succ
      (.succ (.succ (.succ (.succ (.succ .zero))))) P.succ.succ.succ.succ.succ.succ (.succ .zero) Q.succ.succ.succ.succ.succ.succ .zero

/-- `loF`, a function of `a`, `b`, `r`, `x`, `y` and `l = -d`. -/
def loBody (f : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "The continued fraction of Didonato and Morris, x^a y^b/(B(a,b) a I) = b1 + a2/(b2 + a3/(b3 + ...)), as p/q, by the") <|
  .note (.rem "recurrence of its convergents.") <|
  .let_ "i" (.div64 (.f64 (wN 1)) (.add64 (v# 5) (.f64 (wN 1)))) <|
  .let_ "q" (.mul64 (.mul64 (v# 6) (v# 0)) (.add64 (v# 1) (.f64 (wN 1)))) <|
  .let_ "j" (icIR (v# 7) 1) <|
  .let_ "nx" (nbIR (v# 7) (v# 5) 1) <|
  .let_ "s" (alIR (v# 9) (v# 7) (v# 6) (v# 0) (v# 3) 1) <|
  .let_ "t" (beIR f (v# 10) (v# 6) (v# 5) (v# 1) (v# 4) (v# 2) 1) <|
  .let_ "o" (.f64 (wN 1)) <|
  .let_ "qn" (maIR f (v# 1) (v# 5) (v# 2)) <|
  loIR f 12 2 (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) .zero

def loC (n : Names) (f : Bool) {Γ : List Ty} (A B R X Y L : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "r", "x", "y", "l"]) n.lo .dontCare (loBody f)
    (.tcons A (.tcons B (.tcons R (.tcons X (.tcons Y (.tcons L .tnil))))))

/-- `gsG`. -/
def gsIR : (k : ℕ) → {Γ : List Ty} → (A B X N D : Var Γ .f64) → Exp Γ .f64
  | 0, _, _, _, _, N, D => .div64 (.var N) (.var D)
  | k + 1, _, A, B, X, N, D =>
    .let_ "t" (.add64 (.var A) (.f64 (wN (k + 1)))) <|
    .let_ "p" (.mul64 (.mul64 (.sub64 (.f64 (wN (k + 1))) (.var B.succ)) (.var X.succ)) (.add64 (.var D.succ) (.mul64 (.var N.succ) (v# 0)))) <|
    .let_ "q" (.mul64 (.var D.succ.succ) (.mul64 (.f64 (wN (k + 1))) (v# 1))) <|
    gsIR k A.succ.succ.succ B.succ.succ.succ X.succ.succ.succ (.succ .zero) .zero

/-- `gsF`, a function of `a`, `b` and `x`. -/
def gsBody : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "g = a sum_{k>=1} (1-b)(2-b)...(k-b) x^k/(k! (a+k)) = a p/q, from the last term on.") <|
  .let_ "p" (.f64 (wN 0)) <|
  .let_ "q" (.f64 (wN 1)) <|
  .mul64 (v# 4) (gsIR 25 (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)

/-- `smF`, a function of `a`, `b` and `x`. -/
def smBody (n : Names) (K : Ker) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "a < 1: 1 - I_x(a, b) = 1 - T (1 + g), T = x^a Gamma(a+b)/(Gamma(b) Gamma(1+a)) = exp(a m)/(1 + r), with") <|
  .note (.rem "1 + r = (1 + a/b) (1 + a/(b+1)) ... (1 + a/(b+7)) and c = b + 8 for b < 8, r = 0 and c = b from there on, and") <|
  .note (.rem "m = log(x c) + (the rest of Stirling's formulas of Gamma(a+c) and Gamma(c))/a - log(Gamma(1+a))/a.") <|
  .let_ "r0" (.div64 (v# 2) (v# 1)) <|
  .let_ "h1" (.div64 (v# 3) (.add64 (v# 2) (.f64 (wN 1)))) <|
  .let_ "r1" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "h2" (.div64 (v# 5) (.add64 (v# 4) (.f64 (wN 2)))) <|
  .let_ "r2" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "h3" (.div64 (v# 7) (.add64 (v# 6) (.f64 (wN 3)))) <|
  .let_ "r3" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "h4" (.div64 (v# 9) (.add64 (v# 8) (.f64 (wN 4)))) <|
  .let_ "r4" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "h5" (.div64 (v# 11) (.add64 (v# 10) (.f64 (wN 5)))) <|
  .let_ "r5" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "h6" (.div64 (v# 13) (.add64 (v# 12) (.f64 (wN 6)))) <|
  .let_ "r6" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "h7" (.div64 (v# 15) (.add64 (v# 14) (.f64 (wN 7)))) <|
  .let_ "r7" (.add64 (.mul64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "c" (.ite (.lt64 (v# 16) (.f64 (wN 8))) (.add64 (v# 16) (.f64 (wN 8))) (v# 16)) <|
  .let_ "r" (.ite (.lt64 (v# 17) (.f64 (wN 8))) (v# 1) (.f64 (wN 0))) <|
  .let_ "v" (.div64 (.f64 (wN 1)) (v# 1)) <|
  .let_ "u" (.div64 (.f64 (wN 1)) (.add64 (v# 20) (v# 2))) <|
  .note (.rem "la = log(1+h)/h, h = a/c.") <|
  .let_ "h" (.mul64 (v# 21) (v# 1)) <|
  .let_ "n" (.div64 (.f64 (wN 1)) (.add64 (.f64 (wN 2)) (v# 0))) <|
  .let_ "s" (.mul64 (v# 1) (v# 0)) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "la" (.mul64 (.add64 (v# 5) (v# 5)) (.add64 (.f64 (wN 1)) (.mul64 (v# 3) (estIR [(.succ (.succ (.succ .zero))), (.succ (.succ .zero)), (.succ .zero), .zero] (f64s wB))))) <|
  .note (.rem "cs: the difference of the series, over a.") <|
  .let_ "u2" (.mul64 (v# 8) (v# 8)) <|
  .let_ "d2" (.add64 (v# 0) (.mul64 (v# 10) (.add64 (v# 9) (v# 10)))) <|
  .let_ "d4" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 11) (.add64 (.mul64 (v# 1) (v# 10)) (.mul64 (v# 11) (v# 0))))) <|
  .let_ "d6" (.add64 (.mul64 (.mul64 (v# 2) (v# 2)) (v# 2)) (.mul64 (v# 12) (.add64 (.mul64 (.mul64 (v# 2) (v# 2)) (v# 11)) (.mul64 (v# 12) (v# 0))))) <|
  .let_ "cs" (.mul64 (.mul64 (v# 12) (v# 13)) (.sub64 (.add64 (.sub64 (.mul64 (v# 0) (.f64 w1680)) (.mul64 (v# 1) (.f64 w1260))) (.mul64 (v# 2) (.f64 w360))) (.f64 w12))) <|
  .let_ "a2" (.mul64 (v# 34) (v# 34)) <|
  .let_ "a4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "a8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "lg" (estIR [(.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))))))))))))), (.succ (.succ .zero)), (.succ .zero), .zero] (f64s wL)) <|
  .let_ "m" (.add64 (lg0C n (.mul64 (v# 36) (v# 20))) (.sub64 (.add64 (.sub64 (v# 9) (.f64 (wN 1))) (.add64 (.mul64 (.mul64 (.sub64 (v# 38) (.f64 wHalf)) (v# 9)) (v# 18)) (v# 4))) (v# 0))) <|
  .let_ "t" (.div64 (.sub64 (v# 20) (callD n.em K.em (.mul64 (v# 39) (v# 0)))) (.add64 (.f64 (wN 1)) (v# 20))) <|
  .sub64 (v# 0) (.mul64 (.sub64 (.f64 (wN 1)) (v# 0)) (call3 n.gs ["a", "b", "x"] gsBody (v# 40) (v# 39) (v# 38)))

/-- `midF`, a function of `a`, `b`, `d` and `s`. -/
def midIR (n : Names) (f : Bool) (K : Ker) : Exp [.f64, .f64, .f64, .f64] .f32 :=
  .note (.rem "a, b >= 8 near the mean: with E = -log((x r/a)^a (y r/b)^b), r = a+b, c = 1/a + 1/b, m = (b-a)/r, w = d/(b x + a y), the") <|
  .note (.rem "smaller of I and 1 - I, about, is e^-E (erfcx(sqrt(E))/2 +- S(c, m, w) sqrt(c/(2 pi))).") <|
  .let_ "e" (.add64 (call2n n.e ["a", "d"] eBody (v# 3) (v# 1)) (call2n n.e ["a", "d"] eBody (v# 2) (.neg64 (v# 1)))) <|
  .let_ "up" (ge0I (v# 2)) <|
  .ite (.expect (.lt64 (.f64 w110) (v# 1)) false)
    (endI (v# 0))
    (.let_ "c" (.add64 (.div64 (.f64 (wN 1)) (v# 5)) (.div64 (.f64 (wN 1)) (v# 4))) <|
     .let_ "v" (.mul64 (call3 n.s ["c", "m", "w"] (sBody f) (v# 0) (.div64 (.sub64 (v# 5) (v# 6)) (.add64 (v# 6) (v# 5))) (.div64 (v# 4) (v# 3))) (.mul64 (.sqrt64 (v# 0)) (.f64 wS2P))) <|
     .let_ "z" (.sqrt64 (v# 3)) <|
     .let_ "ec" (ecBody) <|
     .let_ "nv" (.neg64 (v# 2)) <|
     .let_ "t" (.mul64 (callD n.ex K.ex (.neg64 (v# 6))) (.add64 (.mul64 (.f64 wHalf) (v# 1)) (.ite (v# 5) (v# 0) (v# 3)))) <|
     .let_ "o" (.sub64 (.f64 (wN 1)) (v# 0)) <|
     .rnd (.ite (v# 7) (v# 0) (v# 1)))

def midC (n : Names) (f : Bool) (K : Ker) {Γ : List Ty} (A B D S : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["a", "b", "d", "s"]) n.mid .dontCare (midIR n f K)
    (.tcons A (.tcons B (.tcons D (.tcons S .tnil))))

/-- `farF`, a function of `a`, `b`, `x`, `y`, `d`, `r` and the side. -/
def farIR (n : Names) (f : Bool) (K : Ker) : Exp [.bool, .f64, .f64, .f64, .f64, .f64, .f64] .f32 :=
  .note (.rem "I = x^a y^b/B(a, b) p/q. x^a y^b/B(a, b) = sqrt(A B/R) G(a) G(b)/G(r) e^E, r = a+b, by selects: for z >= 8 G(z) = 1 - 1/(12z) + ...") <|
  .note (.rem "from Stirling's formula and A, B = z/(2 pi), 1/R = 2 pi/r; for z < 8 G(z) = z/Gamma(1+z), and 1 for A, B, R.") <|
  .note (.rem "E = a log(x r/a) + b log(y r/b), with the factors 1/a, 1/b and r only for the large ones and -a, -b for the others once r is large.") <|
  .let_ "ca" (ge8I (v# 6)) <|
  .let_ "cb" (ge8I (v# 6)) <|
  .let_ "cr" (crI (v# 8) (v# 7) (v# 3)) <|
  .let_ "ia" (.div64 (.f64 (wN 1)) (v# 9)) <|
  .let_ "ib" (.div64 (.f64 (wN 1)) (v# 9)) <|
  .let_ "q" (.mul64 (v# 7) (v# 1)) <|
  .let_ "q2" (.mul64 (.neg64 (v# 8)) (v# 1)) <|
  .let_ "g" (gflI (v# 1) (v# 6)) <|
  .let_ "f1" (.add64 (.f64 (wN 1)) (v# 2)) <|
  .let_ "f2" (.add64 (.f64 (wN 1)) (v# 2)) <|
  .let_ "c1" (.sub64 (v# 4) (.sub64 (v# 1) (.f64 (wN 1)))) <|
  .let_ "c2" (.sub64 (v# 4) (.sub64 (v# 1) (.f64 (wN 1)))) <|
  .let_ "r1" (.ite (v# 9) (v# 13) (.f64 (wN 1))) <|
  .let_ "p1" (.mul64 (.mul64 (v# 17) (v# 0)) (.ite (v# 12) (v# 9) (.f64 (wN 1)))) <|
  .let_ "p2" (.mul64 (v# 17) (v# 1)) <|
  .let_ "l1" (call2n n.lg ["h", "l"] (lgBody n) (.ite (v# 7) (v# 6) (v# 1)) (.ite (v# 7) (v# 4) (.f64 (wN 0)))) <|
  .let_ "l2" (call2n n.lg ["h", "l"] (lgBody n) (.ite (v# 14) (v# 6) (v# 1)) (.ite (v# 14) (v# 4) (.f64 (wN 0)))) <|
  .let_ "na" (.neg64 (v# 23)) <|
  .let_ "nb" (.neg64 (v# 23)) <|
  .let_ "e0" (.add64 (.ite (v# 18) (.f64 (wN 0)) (v# 1)) (.ite (v# 17) (.f64 (wN 0)) (v# 0))) <|
  .let_ "e" (.add64 (.add64 (.mul64 (v# 26) (v# 4)) (.mul64 (v# 25) (v# 3))) (.ite (v# 17) (v# 0) (.f64 (wN 0)))) <|
  .ite (.expect (.lt64 (v# 0) (.f64 wEm)) false)
    (endI (v# 21))
    (.let_ "ir" (.div64 (.f64 (wN 1)) (v# 22)) <|
     .let_ "ga" (call1 n.g hBody (.ite (v# 21) (v# 18) (.f64 (wN 0))) .hot) <|
     .let_ "gb" (call1 n.g hBody (.ite (v# 21) (v# 18) (.f64 (wN 0))) .hot) <|
     .let_ "gr" (call1 n.g hBody (.ite (v# 21) (v# 2) (.f64 (wN 0))) .hot) <|
     .let_ "ta" (.mul64 (call1 n.rg rgBody (.ite (v# 24) (.f64 (wN 0)) (v# 31))) (v# 31)) <|
     .let_ "tb" (.mul64 (call1 n.rg rgBody (.ite (v# 24) (.f64 (wN 0)) (v# 31))) (v# 31)) <|
     .let_ "tr" (.mul64 (call1 n.rg rgBody (.ite (v# 24) (.f64 (wN 0)) (v# 28))) (v# 28)) <|
     .let_ "na1" (.ite (v# 27) (v# 5) (v# 2)) <|
     .let_ "nb1" (.ite (v# 27) (v# 5) (v# 2)) <|
     .let_ "nr1" (.ite (v# 27) (v# 5) (v# 2)) <|
     .let_ "g1" (.div64 (.mul64 (v# 2) (v# 1)) (v# 0)) <|
     .let_ "ua" (.mul64 (v# 38) (.f64 wI2pi)) <|
     .let_ "ub" (.mul64 (v# 38) (.f64 wI2pi)) <|
     .let_ "ur" (.mul64 (v# 12) (.f64 w2pi)) <|
     .let_ "rt" (.sqrt64 (.mul64 (.mul64 (.ite (v# 34) (v# 2) (.f64 (wN 1))) (.ite (v# 33) (v# 1) (.f64 (wN 1)))) (.ite (v# 32) (v# 0) (.f64 (wN 1))))) <|
     .let_ "fr" (loC n f (v# 42) (v# 41) (v# 37) (v# 40) (v# 39) (.neg64 (v# 38))) <|
     .let_ "v" (.mul64 (.mul64 (.mul64 (v# 1) (v# 5)) (callD n.ex K.ex (v# 16))) (v# 0)) <|
     .let_ "o" (.sub64 (.f64 (wN 1)) (v# 0)) <|
     .rnd (.ite (v# 39) (v# 0) (v# 1)))

def farC (n : Names) (f : Bool) (K : Ker) {Γ : List Ty} (A B X Y D R : Exp Γ .f64) (s : Exp Γ .bool) : Exp Γ .f32 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .bool]) (params := ["a", "b", "x", "y", "d", "r", "right"]) n.far .dontCare (farIR n f K)
    (.tcons A (.tcons B (.tcons X (.tcons Y (.tcons D (.tcons R (.tcons s .tnil)))))))

/-- `kerF`, on `[x, b, a]`. -/
def kerIR (n : Names) (f : Bool) (K : Ker) : Exp [.f64, .f64, .f64] .f32 :=
  .note (.rem "d = (a+b) x - a, y = 1 - x, s = b x + a y.") <|
  .let_ "y" (.sub64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "d" (call3 n.lam ["a", "b", "x"] lamBody (v# 3) (v# 2) (v# 1) .hot) <|
  .let_ "s" (.add64 (.mul64 (v# 2) (v# 3)) (.sub64 (v# 4) (.mul64 (v# 2) (v# 4)))) <|
  .let_ "nd" (.neg64 (v# 1)) <|
  .let_ "ad" (.ite (.lt64 (v# 2) (.f64 (wN 0))) (v# 0) (v# 2)) <|
  .let_ "mn" (.ite (.lt64 (v# 7) (v# 6)) (v# 7) (v# 6)) <|
  .ite (.lt64 (.ite (.lt64 (v# 0) (.f64 (wN 8))) (.f64 wm1) (v# 3)) (.mul64 (.f64 w3) (v# 1)))
    (.note (.rem "The side: 1 - I_y(b, a) for t > 0. For z = x or y, with the smaller of a and b, m, t is about z (a+b+2) - (m+1),") <|
     .note (.rem "z max(a+b+2, 6) - 3 for m < 1, and d for m >= 8.") <|
     .let_ "r" (.add64 (v# 8) (v# 7)) <|
     .let_ "r2" (.add64 (v# 0) (.f64 (wN 2))) <|
     .let_ "z" (.ite (.lt64 (v# 10) (v# 9)) (v# 8) (v# 7)) <|
     .let_ "t0" (.sub64 (.mul64 (v# 0) (.ite (.lt64 (v# 1) (.f64 (wN 6))) (.f64 (wN 6)) (v# 1))) (.f64 (wN 3))) <|
     .let_ "t1" (.sub64 (.mul64 (v# 1) (v# 2)) (.add64 (v# 4) (.f64 (wN 1)))) <|
     .let_ "t2" (.ite (.lt64 (v# 5) (.f64 (wN 1))) (v# 1) (v# 0)) <|
     .let_ "nt" (.neg64 (v# 0)) <|
     .let_ "t3" (.ite (.lt64 (v# 15) (v# 14)) (v# 1) (v# 0)) <|
     .let_ "sw" (.lt64 (.f64 (wN 0)) (.ite (.lt64 (v# 8) (.f64 (wN 8))) (v# 0) (v# 12))) <|
     .let_ "a1" (.ite (v# 0) (v# 16) (v# 17)) <|
     .let_ "b1" (.ite (v# 1) (v# 18) (v# 17)) <|
     .let_ "x1" (.ite (v# 2) (v# 16) (v# 17)) <|
     .let_ "y1" (.ite (v# 3) (v# 18) (v# 17)) <|
     .let_ "d1" (.ite (v# 4) (v# 15) (v# 17)) <|
     .ite (.expect (.lt64 (.ite (v# 5) (v# 4) (.f64 (wN 1))) (.f64 (wN 1))) false)
       (.rnd (call3 n.sm ["a", "b", "x"] (smBody n K) (v# 4) (v# 3) (v# 2)))
       (farC n f K (v# 4) (v# 3) (v# 2) (v# 1) (v# 0) (v# 13) (v# 5)))
    (midC n f K (v# 8) (v# 7) (v# 4) (v# 3))

def badXI {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool :=
  .ite (.eq (.var u) (.word (0x80000000#32))) (.bconst false) (.ult (.word (0x3f800000#32)) (.var u))
def bothI {Γ : List Ty} (p q : Exp Γ .bool) : Exp Γ .bool := .ite p q (.bconst false)

/-- `coldF`, on `[ux, ub, ua]`. -/
def coldIR : Exp [.u32, .u32, .u32] .f32 :=
  .note (.rem "Outside a, b > 0 and 0 < x < 1. NaN for NaN, a < 0, b < 0, x < 0 and x > 1, and where a and b are both 0 or") <|
  .note (.rem "both +inf; else 0 at x = 0, 1 at x = 1, and in between 1 for a = 0 and b = +inf, 0 for b = 0 and a = +inf.") <|
  .ite (badIR (.succ (.succ .zero))) nanIR <| .ite (badIR (.succ .zero)) nanIR <| .ite (badXI .zero) nanIR <|
  .ite (bothI (zeroIR (.succ (.succ .zero))) (zeroIR (.succ .zero))) nanIR <|
  .ite (bothI (infIR (.succ (.succ .zero))) (infIR (.succ .zero))) nanIR <|
  .ite (zeroIR .zero) (.f32 0) <|
  .ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0x3f800000) <|
  .ite (zeroIR (.succ (.succ .zero))) (.f32 0x3f800000) <|
  .ite (infIR (.succ .zero)) (.f32 0x3f800000) (.f32 0)

/-- The program: `a` is the first argument. -/
def fn (name cold : String) (n : Names) (K : Ker) (f : Bool) : Fn3 :=
  ⟨name, .let_ "ua" (.bits (v# 2)) <| .let_ "ub" (.bits (v# 2)) <| .let_ "ux" (.bits (v# 2)) <|
    .ite (.ite (.ult (.isub (v# 2) (.word 1#32)) (.word 0x7f7fffff#32))
        (.ite (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32)) (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) (.bconst false)) (.bconst false))
      (.let_ "A" (.ext (v# 5)) <| .let_ "B" (.ext (v# 5)) <| .let_ "X" (.ext (v# 5)) <|
        .call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "x"]) n.ker .dontCare (kerIR n f K) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
      (.call (ps := [.u32, .u32, .u32]) (params := ["ua", "ub", "ux"]) cold .cold coldIR (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))⟩

end Mathri.Special.BetaincReg.F32
