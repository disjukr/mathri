/-
`gamma_p_invf` and `gamma_q_invf` in binary64 with one rounding to binary32 (docs/gamma_p_inv.md), without an evaluation of `P` or `Q`: on every
part of the domain `x` is a rational function of two variables. `P` and `Q = 1 - P` are both given, one of them exactly.

    P ≥ 1/2, a ≥ 1                  x = a·R(z/√a, 1/a),       Q = 1 - Φ(z)
    P < 1/2, a ≥ 16                 x = a·R(z/√a, 1/a)⁴,      P = Φ(z), z < 0
    a < 1, Q < Γ(a, a+1)/Γ(a)       x = R(y, a),              y = -log Γ(a, x) = -log(Q/a) - log Γ(a+1)
    else                            x = b·R(b/(a+1), a),      b = (P·Γ(a+1))^(1/a)

The coefficients are in one table (`Data.tab`), a row of 64 words for each `R`. The programs of `exp` and `log` are called; there is no FMA.
-/
module

public import Mathri.Special.GammaInc.Estrin
public import Mathri.Special.GammaInc.Loops
public import Mathri.Special.GammaIncInv.Spec
public import Mathri.Special.GammaIncInv.F32.Data
public import Mathri.Special.F64.CallD
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.GammaIncInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Data Mathri.Special.GammaInc

/-- The programs called. -/
structure Ker where
  ex : Fn1D
  lg : Fn1D

abbrev c64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w
abbrev cs64 (ws : List Nat) : List Binary64 := ws.map c64

/-- Where the second row of the tail begins: 61/8. -/
def wCut : Nat := 0x401e800000000000
/-- -200. -/
def wLow : Nat := 0xc069000000000000

/-- The places of the coefficients in a row. -/
def nIx : List (List ℕ) := [[4, 5, 6, 7, 8], [9, 10, 11, 12, 13], [14, 15, 16, 17, 18], [19, 20, 21, 22, 23], [24, 25, 26, 27, 28], [29, 30, 31, 32],
  [33, 34, 35], [36, 37, 38]]
def d0Ix : List ℕ := [39, 40, 41]
def dIx : List (List ℕ) := [[42, 43, 44, 45], [46, 47, 48, 49], [50, 51, 52, 53], [54, 55, 56], [57, 58]]

/-! ## The model -/

/-- The table's entry `r + k`. -/
def tbF (r : BitVec 32) (k : ℕ) : Binary64 := c64 (tab.getD ((r + BitVec.ofNat 32 k).toNat % tab.length) 0).toNat

/-- The rational of the row `r`. -/
def ratF (S W : Binary64) (r : BitVec 32) : Binary64 :=
  let X := S * tbF r 0 + tbF r 1
  let V := W * tbF r 2 + tbF r 3
  estF (sqs X 3) (nIx.map fun l => estF (sqs V 3) (l.map (tbF r))) /
    estF (sqs X 3) (estF (sqs V 3) (cN 1 :: d0Ix.map (tbF r)) :: dIx.map fun l => estF (sqs V 3) (l.map (tbF r)))

/-- `|z|/√a`, `m` the smaller of `P` and `Q`. -/
def etaF (K : Ker) (A M : Binary64) : Binary64 :=
  let R := ExecFloat.Binary.sqrt (Neg.neg (K.lg.run M))
  estF (sqs R 3) (cs64 wZn) / (estF (sqs R 3) (cs64 wZd) * ExecFloat.Binary.sqrt A)

/-- The uniform form. -/
def bigF (K : Ker) (A P Q : Binary64) : Binary64 :=
  if P < Q then
    let R := ratF (Neg.neg (etaF K A P)) (cN 1 / A) 384#32
    A * (R * R * (R * R))
  else A * ratF (etaF K A Q) (cN 1 / A) (if A < cN 2 then 448#32 else 512#32)

/-- The row of `a < 16`. -/
def rowF (A : Binary64) : BitVec 32 :=
  let s := fun n => if A < cN n then 0#32 else 64#32
  s 1 + s 2 + (s 4 + s 8) + s 12

/-- `log Γ(a+1)/a`. -/
def lgaF (A : Binary64) : Binary64 :=
  estF (sqs (A * tbF (rowF A) 2 + tbF (rowF A) 3) 4) ((List.range 12).map (tbF (rowF A >>> 2 + 704#32)))

/-- Whether `a < 1` and `Q` is below about `Q(a, a+1)`. -/
def tailF (A Q : Binary64) : Bool := if A < cN 1 then decide (Q < A * ((c64 wPhi2 * A + c64 wPhi1) * A + c64 wPhi0)) else false

/-- The far tail of `a < 1`. -/
def farF (K : Ker) (A Q : Binary64) : Binary64 :=
  let Y := Neg.neg (K.lg.run (Q * (cN 1 / A)) + A * lgaF A)
  ratF Y A (if c64 wCut < Y then 640#32 else 576#32)

/-- `log (P·Γ(a+1))/a`. -/
def lbF (K : Ker) (A P Q : Binary64) : Binary64 := ((cN 1 - P - Q) / P + K.lg.run P) * (cN 1 / A) + lgaF A

/-- The power form. -/
def lowF (K : Ker) (A P Q : Binary64) : Binary64 :=
  let S := lbF K A P Q
  let B := K.ex.run (if S < c64 wLow then c64 wLow else S)
  B * ratF (B / (A + cN 1)) A (rowF A)

/-- The kernel, for finite `a > 0` and `P + Q = 1`. -/
def kerF (K : Ker) (A P Q : Binary64) : Binary64 :=
  if A < (if P < Q then cN 16 else cN 1) then (if tailF A Q then farF K A Q else lowF K A P Q) else bigF K A P Q

/-! ## The ends, on the words -/

def nan32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7fc00000

/-- Finite and positive. -/
def posW (u : BitVec 32) : Bool := decide ((u - 1#32).toNat < (0x7f7fffff#32).toNat)

def coldF (c : Bool) (ua up : BitVec 32) : Binary32 :=
  if posW ua then (if decide (up &&& 0x7fffffff#32 = 0#32) then at0 c else if decide (up = 0x3f800000#32) then at1 c else nan32) else nan32

/-- `a` finite and positive, `0 < p < 1`. -/
def goodW (ua up : BitVec 32) : Bool := if posW ua then decide ((up - 1#32).toNat < (0x3f7fffff#32).toNat) else false

/-- On the arguments in the domain. -/
def inF (K : Ker) (c : Bool) (a p : Binary32) : Binary32 :=
  rndF (kerF K (extF a) (if c then cN 1 - extF p else extF p) (if c then extF p else cN 1 - extF p))

def fnF (K : Ker) (c : Bool) (a p : Binary32) : Binary32 :=
  if goodW (F32.wordOf a) (F32.wordOf p) then inF K c a p
  else coldF c (F32.wordOf a) (F32.wordOf p)

/-! ## The program -/

/-- `tbF` at the variable `r`. -/
def tbIR {Γ : List Ty} (r : Var Γ .u32) (k : ℕ) : Exp Γ .f64 := .ofBits64 (.table "" tab (.iadd (.var r) (.word (BitVec.ofNat 32 k))))

def f64s {Γ : List Ty} (ws : List Nat) : List (Exp Γ .f64) := ws.map .f64

/-- The names of the C functions called. -/
structure Names where
  ex : String
  lg : String
  rat : String
  big : String
  small : String

/-- `ratF`, on `[r, w, s]`. -/
def ratBody : Exp [.u32, .f64, .f64] .f64 :=
  .note (.rem "The rational N(x, v)/D(x, v) of the row r of the table: its arguments x = c0 s + c1 and v = c2 w + c3, then 35") <|
  .note (.rem "coefficients of N, by powers of v within powers of x, and 20 of D, whose constant coefficient is 1.") <|
  .let_ "x" (.add64 (.mul64 (v# 2) (tbIR .zero 0)) (tbIR .zero 1)) <|
  .let_ "v" (.add64 (.mul64 (v# 2) (tbIR (.succ (.zero)) 2)) (tbIR (.succ (.zero)) 3)) <|
  .let_ "x2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "x4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "v2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "v4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "n" (estIR [(.succ (.succ (.succ (.succ (.succ (.zero)))))), (.succ (.succ (.succ (.zero)))), (.succ (.succ (.zero)))] (nIx.map fun l => estIR [(.succ (.succ (.succ (.succ (.zero))))), (.succ (.zero)), .zero] (l.map (tbIR (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) <|
  .let_ "d" (estIR [(.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))), (.succ (.succ (.succ (.succ (.zero))))), (.succ (.succ (.succ (.zero))))] (estIR [(.succ (.succ (.succ (.succ (.succ (.zero)))))), (.succ (.succ (.zero))), (.succ (.zero))] (.f64 (wN 1) :: d0Ix.map (tbIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) :: dIx.map fun l => estIR [(.succ (.succ (.succ (.succ (.succ (.zero)))))), (.succ (.succ (.zero))), (.succ (.zero))] (l.map (tbIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  .div64 (v# 1) (v# 0)

def ratCall (name : String) {Γ : List Ty} (S W : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .u32]) (params := ["s", "w", "r"]) name .dontCare ratBody (.tcons S (.tcons W (.tcons r .tnil)))

/-- `bigF`, on `[Q, P, a]`. -/
def bigIR (n : Names) (K : Ker) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "The normal quantile z of the smaller of P and Q, a rational function of r = sqrt(-log(m)); e = z/sqrt(a); and x = a R(e, 1/a), R^4 where P < Q.") <|
  .let_ "m" (.ite (.lt64 (v# 1) (v# 0)) (v# 1) (v# 0)) <|
  .let_ "r" (.sqrt64 (.neg64 (callD n.lg K.lg (v# 0)))) <|
  .let_ "r2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "r4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "zn" (estIR [(.succ (.succ (.zero))), (.succ (.zero)), .zero] (f64s wZn)) <|
  .let_ "zd" (estIR [(.succ (.succ (.succ (.zero)))), (.succ (.succ (.zero))), (.succ (.zero))] (f64s wZd)) <|
  .let_ "e0" (.div64 (v# 1) (.mul64 (v# 0) (.sqrt64 (v# 8)))) <|
  .let_ "e1" (.neg64 (v# 0)) <|
  .let_ "e" (.ite (.lt64 (v# 9) (v# 8)) (v# 0) (v# 1)) <|
  .let_ "u" (.div64 (.f64 (wN 1)) (v# 11)) <|
  .let_ "i0" (.ite (.lt64 (v# 12) (.f64 (wN 2))) (.word 448#32) (.word 512#32)) <|
  .let_ "i" (.ite (.lt64 (v# 12) (v# 11)) (.word 384#32) (v# 0)) <|
  .let_ "q" (ratCall n.rat (v# 3) (v# 2) (v# 0)) <|
  .let_ "q2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "q4" (.mul64 (v# 0) (v# 0)) <|
  .mul64 (v# 17) (.ite (.lt64 (v# 16) (v# 15)) (v# 0) (v# 2))

/-- `farF` or `lowF`, on `[Q, P, a]`. -/
def smallIR (n : Names) (K : Ker) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "L = log(Gamma(a+1))/a, a polynomial on each of [0,1], [1,2], [2,4], [4,8], [8,12] and [12,16]; row k also has the scaling of a.") <|
  .let_ "k1" (.ite (.lt64 (v# 2) (.f64 (wN 1))) (.word 0#32) (.word 64#32)) <|
  .let_ "k2" (.ite (.lt64 (v# 3) (.f64 (wN 2))) (.word 0#32) (.word 64#32)) <|
  .let_ "k3" (.ite (.lt64 (v# 4) (.f64 (wN 4))) (.word 0#32) (.word 64#32)) <|
  .let_ "k4" (.ite (.lt64 (v# 5) (.f64 (wN 8))) (.word 0#32) (.word 64#32)) <|
  .let_ "k5" (.ite (.lt64 (v# 6) (.f64 (wN 12))) (.word 0#32) (.word 64#32)) <|
  .let_ "k" (.iadd (.iadd (.iadd (v# 4) (v# 3)) (.iadd (v# 2) (v# 1))) (v# 0)) <|
  .let_ "l" (.iadd (.shr (v# 0) 2) (.word 704#32)) <|
  .let_ "v" (.add64 (.mul64 (v# 9) (tbIR (.succ (.zero)) 2)) (tbIR (.succ (.zero)) 3)) <|
  .let_ "v2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "v4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "v8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "L" (estIR [(.succ (.succ (.succ (.zero)))), (.succ (.succ (.zero))), (.succ (.zero)), .zero] ((List.range 12).map (tbIR (.succ (.succ (.succ (.succ (.zero)))))))) <|
  .let_ "u" (.div64 (.f64 (wN 1)) (v# 14)) <|
  .note (.rem "The far tail of a < 1, Q < Gamma(a, a+1)/Gamma(a): x is a function of y = -log(Gamma(a, x)) and a.") <|
  .let_ "t" (.ite (.lt64 (v# 15) (.f64 (wN 1))) (.lt64 (v# 13) (.mul64 (v# 15) (.add64 (.mul64 (.add64 (.mul64 (.f64 wPhi2) (v# 15)) (.f64 wPhi1)) (v# 15)) (.f64 wPhi0)))) (.bconst false)) <|
  .let_ "m" (.ite (v# 0) (.mul64 (v# 14) (v# 1)) (v# 15)) <|
  .let_ "g" (callD n.lg K.lg (v# 0)) <|
  .ite (v# 2)
    (.let_ "y" (.neg64 (.add64 (v# 0) (.mul64 (v# 18) (v# 4)))) <|
     ratCall n.rat (v# 0) (v# 19) (.ite (.lt64 (.f64 wCut) (v# 0)) (.word 640#32) (.word 576#32)))
    (.note (.rem "Else x = b R(b/(a+1), a), b = (P Gamma(a+1))^(1/a); log(P) with what P lacks of 1 - Q.") <|
     .let_ "s" (.add64 (.mul64 (.add64 (.div64 (.sub64 (.sub64 (.f64 (wN 1)) (v# 17)) (v# 16)) (v# 17)) (v# 0)) (v# 3)) (v# 4)) <|
     .let_ "b" (callD n.ex K.ex (.ite (.lt64 (v# 0) (.f64 wLow)) (.f64 wLow) (v# 0))) <|
     .mul64 (v# 0) (ratCall n.rat (.div64 (v# 0) (.add64 (v# 20) (.f64 (wN 1)))) (v# 20) (v# 12)))

def call3 (name : String) (b : Exp [.f64, .f64, .f64] .f64) {Γ : List Ty} (A P Q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["a", "P", "Q"]) name .dontCare b (.tcons A (.tcons P (.tcons Q .tnil)))


def nanIR {Γ : List Ty} : Exp Γ .f32 := .f32 0x7fc00000
def posIR {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool := .ult (.isub (.var u) (.word 1#32)) (.word 0x7f7fffff#32)
/-- `at0`. -/
def e0 (c : Bool) {Γ : List Ty} : Exp Γ .f32 := .f32 (if c then 0x7f800000 else 0)

/-- `coldF`, on `[up, ua]`. -/
def coldIR (c : Bool) : Exp [.u32, .u32] .f32 :=
  .note (.rem "The ends 0 and 1 of p; NaN outside the domain.") <|
  .ite (posIR (.succ .zero))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (e0 c) (.ite (.eq (v# 0) (.word 0x3f800000#32)) (e0 (!c)) nanIR)) nanIR

/-- `inF`, on `[up, ua, p, a]`. -/
def inIR (n : Names) (K : Ker) (c : Bool) : Exp [.u32, .u32, .f32, .f32] .f32 :=
  .let_ "A" (.ext (v# 3)) <| .let_ "y" (.ext (v# 3)) <| .let_ "yc" (.sub64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "P" (if c then v# 0 else v# 1) <| .let_ "Q" (if c then v# 2 else v# 1) <|
  .rnd (.ite (.lt64 (v# 4) (.ite (.lt64 (v# 1) (v# 0)) (.f64 (wN 16)) (.f64 (wN 1))))
    (call3 n.small (smallIR n K) (v# 4) (v# 1) (v# 0)) (call3 n.big (bigIR n K) (v# 4) (v# 1) (v# 0)))

/-- The program: `a` is the first argument. -/
def fn (name cold : String) (n : Names) (K : Ker) (c : Bool) : Fn2 :=
  ⟨name, .let_ "ua" (.bits (v# 1)) <| .let_ "up" (.bits (v# 1)) <|
    .ite (.ite (posIR (.succ .zero)) (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) (.bconst false))
      (inIR n K c)
      (.call (ps := [.u32, .u32]) (params := ["ua", "up"]) cold .cold (coldIR c) (.tcons (v# 1) (.tcons (v# 0) .tnil)))⟩

end Mathri.Special.GammaIncInv.F32
