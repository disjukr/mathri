/-
`gamma_pf` and `gamma_qf` in binary64 with one rounding to binary32 (docs/gammainc.md). With `D = x^a·e^-x/Γ(a+1)`,
the smaller or the easier of `P` and `Q = 1 - P` is computed, and the other from it (`outF`):

    a ≥ 8,  1/2 ≤ x/a ≤ 2     Temme's form: with E = x - a - a·log(x/a), Q (x ≥ a) or P (x < a) is
                              e^-E·(erfcx(√E)/2 ± S/√(2πa)), S a polynomial in 1/a and w = (x-a)/(x+a)
    Q, a < 1,  x < 4          Q = 1 - x^a/Γ(a+1)·(1 + g), g = a·Σ_{k≥1} (-x)^k/(k!(a+k))
    x < max(4, a)             P = D·(1 + x/(a+1) + x²/((a+1)(a+2)) + …)
    x ≥ max(4, a)             Q = a·D·(1/(x+1-a - …)), a continued fraction

    D = e^-E·H/(√(2πz)·G(z)):   a ≥ 8:  z = a,       E = x - a - a·log(x/a),                     H = 1
                                a < 8:  z = a + 16,  E = z·log z - 16 + (x - a - a·log x),       H = (a+1)…(a+16)
    E > 150                   0 and 1

The regions other than these are chosen without a branch. The programs of `exp`, `expm1` and `log` are called; there is no FMA.
-/
module

public import Mathri.Special.GammaInc.Halves
public import Mathri.Special.GammaInc.Estrin
public import Mathri.Special.GammaInc.Spec
public import Mathri.Special.GammaInc.F32.Coef
public import Mathri.Special.GammaInc.F32.Ecx
public import Mathri.Special.GammaInc.F32.Data
public import Mathri.Special.F64.CallD
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.GammaInc.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Data

/-- The programs called. -/
structure Ker where
  ex : Fn1D
  em : Fn1D
  lg : Fn1D

/-- `2π`. -/
def w2pi : Nat := 0x401921fb54442d18
def wHalf : Nat := 0x3fe0000000000000
def w150 : Nat := 0x4062c00000000000

abbrev c64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w
abbrev cs64 (ws : List Nat) : List Binary64 := ws.map c64

/-- `P` (`c = false`) or `Q` from the value `S` of `Q` (`q = true`) or `P`. -/
def outF (c q : Bool) (S : Binary64) : Binary64 := if c = q then S else cN 1 - S
def outIR (c q : Bool) {Γ : List Ty} (S : Exp Γ .f64) : Exp Γ .f64 := if c = q then S else .sub64 (.f64 (wN 1)) S

/-! ## The model -/

/-- `Σ_{k≥1} y^k/(k!(a+k))` cut, as `N/D`: from the last term on, `N/D` becomes `(y/k)·(1/(a+k) + N/D)`. -/
def gG (A Y : Binary64) : ℕ → Binary64 → Binary64 → Binary64
  | 0, N, D => N / D
  | k + 1, N, D => gG A Y k (Y * (D + N * (A + cN (k + 1)))) (D * (cN (k + 1) * (A + cN (k + 1))))

/-- `g = a·Σ_{k=1}^{25} (-x)^k/(k!(a+k))`. -/
def gF (A X : Binary64) : Binary64 := A * gG A (-X) 25 (cN 0) (cN 1)

/-- `Q` for `a < 1` and `x < 4`: `-(t + (1 + t)·g)`, `t = x^a/Γ(a+1) - 1 = expm1(a·(log x - L(a)))`. -/
def smallF (K : Ker) (A X : Binary64) : Binary64 :=
  let T := K.em.run (A * (K.lg.run X - estF (sqs A 4) (cs64 wL)))
  let G := gF A X
  Neg.neg (T + (G + T * G))

/-- `1/√(2πa)`. -/
def rtF (A : Binary64) : Binary64 := cN 1 / ExecFloat.Binary.sqrt (c64 w2pi * A)

/-- `S(1/a, w) = Σ_k a^-k·S_k(w)`. -/
def sF (A W : Binary64) : Binary64 :=
  let U := cN 1 / A
  let Ws := sqs W 5
  estF (sqs U 3) [estF Ws (cs64 w0), estF Ws (cs64 w1), estF Ws (cs64 w2), estF Ws (cs64 w3), estF Ws (cs64 w4), estF Ws (cs64 w5),
    estF Ws (cs64 w6)]

/-- `x - a - a·log(x/a)` around `x = a`: `w·(d - 2a·w²·(1/3 + w²/5 + …))`, `d = x - a`, `w = d/(x+a)`. -/
def eF (A D W : Binary64) : Binary64 :=
  let W2 := W * W
  W * (D - (A + A) * W2 * estF (sqs W2 4) (cs64 wA))

/-- Temme's form of `Q` (`q = true`) or `P`. -/
def temF (K : Ker) (q : Bool) (A W E : Binary64) : Binary64 :=
  let R := sF A W * rtF A
  K.ex.run (-E) * (c64 wHalf * ecF (ExecFloat.Binary.sqrt E) + if q then R else -R)

/-- `D` for `a ≥ 8`. -/
def dF (K : Ker) (A E : Binary64) : Binary64 := K.ex.run (-E) * rtF A * estF (sqs (cN 1 / A) 3) (cs64 wG)

/-- `a ≥ 8`, `a/2 ≤ x ≤ 2a`; `D = x - a`. -/
def midF (K : Ker) (c : Bool) (A X D : Binary64) : Binary32 :=
  let W := D / (X + A)
  let E := eF A D W
  if c64 w150 < E then (if D < cN 0 then atP0 c else atP1 c)
  else rndF (if D < cN 0 then outF c false (temF K false A W E) else outF c true (temF K true A W E))

/-- `(a+1)…(a+16)`. -/
def prF (A : Binary64) : Binary64 :=
  let P := A * A + cN 17 * A
  let k := fun i => P + c64 (wP.getD i 0)
  k 0 * k 1 * (k 2 * k 3) * (k 4 * k 5 * (k 6 * k 7))

/-- `x - a - a·log(x/a)` for `a ≥ 8`; for `a < 8`, `z·log z - 16 + (x - a - a·log x)`, `z = a + 16`. -/
def feF (K : Ker) (A X D : Binary64) : Binary64 :=
  let L := D - A * K.lg.run (if A < cN 8 then X else X / A)
  if A < cN 8 then (A + cN 16) * K.lg.run (A + cN 16) - cN 16 + L else L

/-- `D`. -/
def dsF (K : Ker) (A E : Binary64) : Binary64 := if A < cN 8 then dF K (A + cN 16) E * prF A else dF K A E

/-- Away from `x = a`. -/
def farF (K : Ker) (c : Bool) (A X D : Binary64) : Binary32 :=
  let E := feF K A X D
  if c64 w150 < E then (if D < cN 0 then atP0 c else atP1 c)
  else if X < (if A < cN 4 then cN 4 else A) then rndF (outF c false (dsF K A E * serH A X))
  else rndF (outF c true (dsF K A E * A * cfF 10 A X))

/-- `2·min(a, x)`, but 0 for `a < 8`: it is below `max(a, x)` away from `x = a`. -/
def nearF (A X : Binary64) : Binary64 :=
  if A < cN 8 then cN 0 else (if X < A then X else A) + (if X < A then X else A)

/-- `a < 1` and `x < 4`. -/
def isSmall (A X : Binary64) : Bool := decide ((if A < cN 1 then X else cN 4) < cN 4)

/-- The kernel, on finite positive `a` and `x`. -/
def kerF (K : Ker) (c : Bool) (A X : Binary64) : Binary32 :=
  if nearF A X < (if X < A then A else X) then
    if (if c then isSmall A X else false) then rndF (smallF K A X) else farF K c A X (X - A)
  else midF K c A X (X - A)

/-! ## The arguments that are not finite and positive, on their words -/

/-- NaN, negative or `-∞`. -/
def badW (u : BitVec 32) : Bool :=
  if decide (u = 0x80000000#32) then false else decide ((0x7f800000#32).toNat < u.toNat)
def zeroW (u : BitVec 32) : Bool := decide (u &&& 0x7fffffff#32 = 0#32)
def infW (u : BitVec 32) : Bool := decide (u = 0x7f800000#32)
def nan32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7fc00000

def coldF (c : Bool) (ua ux : BitVec 32) : Binary32 :=
  if badW ua then nan32
  else if badW ux then nan32
  else if zeroW ua then (if zeroW ux then nan32 else atP1 c)
  else if infW ux then (if infW ua then nan32 else atP1 c)
  else atP0 c

/-- Both finite and positive. -/
def goodW (ua ux : BitVec 32) : Bool :=
  if (ua - 1#32).toNat < (0x7f7fffff#32).toNat then decide ((ux - 1#32).toNat < (0x7f7fffff#32).toNat) else false

def fnF (K : Ker) (c : Bool) (a x : Binary32) : Binary32 :=
  if goodW (F32.wordOf a) (F32.wordOf x) then kerF K c (extF a) (extF x) else coldF c (F32.wordOf a) (F32.wordOf x)

/-! ## The program -/

def gIR : (k : ℕ) → {Γ : List Ty} → (A Y N D : Var Γ .f64) → Exp Γ .f64
  | 0, _, _, _, N, D => .div64 (.var N) (.var D)
  | k + 1, _, A, Y, N, D =>
    .let_ "t" (.add64 (.var A) (.f64 (wN (k + 1)))) <|
    .let_ "p" (.mul64 (.var Y.succ) (.add64 (.var D.succ) (.mul64 (.var N.succ) (v# 0)))) <|
    .let_ "q" (.mul64 (.var D.succ.succ) (.mul64 (.f64 (wN (k + 1))) (v# 1))) <|
    gIR k A.succ.succ.succ Y.succ.succ.succ (.succ .zero) .zero

theorem gIR_eval (pool : Nat → Binary32) : ∀ (k : ℕ) {Γ : List Ty} (A Y N D : Var Γ .f64) (ρ : Env Γ),
    (gIR k A Y N D).evalP pool ρ = gG (ρ.get A) (ρ.get Y) k (ρ.get N) (ρ.get D)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _ => gIR_eval pool k _ _ _ _ _

/-- `gF`, a function of `a` and `x`. -/
def gBody : Body2 :=
  .note (.rem "g = a sum_{k>=1} (-x)^k/(k! (a+k)) = a p/q: from the last term on, p/q becomes (-x/k)(1/(a+k) + p/q).") <|
  .let_ "y" (.neg64 (v# 0)) <|
  .let_ "p" (.f64 (wN 0)) <|
  .let_ "q" (.f64 (wN 1)) <|
  .mul64 (v# 4) (gIR 25 (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ .zero)) (.succ .zero) .zero)

def f64s {Γ : List Ty} (ws : List Nat) : List (Exp Γ .f64) := ws.map .f64

/-- The names of the C functions called. -/
structure Names where
  ex : String
  em : String
  lg : String
  ser : String
  cf : String
  g : String
  small : String
  s : String
  ker : String

/-- `smallF`, a function of `a` and `x`. -/
def smallBody (n : Names) (K : Ker) : Body2 :=
  .note (.rem "a < 1, x < 4: Q = 1 - x^a/Gamma(a+1) (1 + g) = -(t + (1 + t) g), t = expm1(a (log(x) - L)),") <|
  .note (.rem "L = log(Gamma(a+1))/a, a polynomial.") <|
  .let_ "a2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "a4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "a8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "L" (estIR [.succ (.succ (.succ (.succ .zero))), .succ (.succ .zero), .succ .zero, .zero] (f64s wL)) <|
  .let_ "t" (callD n.em K.em (.mul64 (v# 5) (.sub64 (callD n.lg K.lg (v# 4)) (v# 0)))) <|
  .let_ "g" (call2 n.g gBody (v# 6) (v# 5)) <|
  .neg64 (.add64 (v# 1) (.add64 (v# 0) (.mul64 (v# 1) (v# 0))))

/-- `rtF` on the variable `a`. -/
def rtIR {Γ : List Ty} (A : Var Γ .f64) : Exp Γ .f64 := .div64 (.f64 (wN 1)) (.sqrt64 (.mul64 (.f64 w2pi) (.var A)))

/-- `sF`, a function of `a` and `w`. -/
def sBody : Body2 :=
  .note (.rem "Temme's S(a, w) = S0(w) + S1(w)/a + ... + S6(w)/a^6.") <|
  .let_ "w2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w16" (.mul64 (v# 0) (v# 0)) <|
  .let_ "s0" (estIR [.succ (.succ (.succ (.succ .zero))), .succ (.succ (.succ .zero)), .succ (.succ .zero), .succ .zero, .zero] (f64s w0)) <|
  .let_ "s1" (estIR [.succ (.succ (.succ (.succ (.succ .zero)))), .succ (.succ (.succ (.succ .zero))), .succ (.succ (.succ .zero)), .succ (.succ .zero), .succ .zero] (f64s w1)) <|
  .let_ "s2" (estIR [.succ (.succ (.succ (.succ (.succ (.succ .zero))))), .succ (.succ (.succ (.succ (.succ .zero)))), .succ (.succ (.succ (.succ .zero))), .succ (.succ (.succ .zero)), .succ (.succ .zero)] (f64s w2)) <|
  .let_ "s3" (estIR [.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))), .succ (.succ (.succ (.succ (.succ (.succ .zero))))), .succ (.succ (.succ (.succ (.succ .zero)))), .succ (.succ (.succ (.succ .zero))), .succ (.succ (.succ .zero))] (f64s w3)) <|
  .let_ "s4" (estIR [.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))), .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))), .succ (.succ (.succ (.succ (.succ (.succ .zero))))), .succ (.succ (.succ (.succ (.succ .zero)))), .succ (.succ (.succ (.succ .zero)))] (f64s w4)) <|
  .let_ "s5" (estIR [.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))), .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))), .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))), .succ (.succ (.succ (.succ (.succ (.succ .zero))))), .succ (.succ (.succ (.succ (.succ .zero))))] (f64s w5)) <|
  .let_ "s6" (estIR [.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))), .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))), .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))), .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))), .succ (.succ (.succ (.succ (.succ (.succ .zero)))))] (f64s w6)) <|
  .let_ "u" (.div64 (.f64 (wN 1)) (v# 12)) <|
  .let_ "u2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  estIR [.succ (.succ .zero), .succ .zero, .zero] [v# 9, v# 8, v# 7, v# 6, v# 5, v# 4, v# 3]

/-- `P` is `0` or `1`: on `[E, W, d, …]`, by the sign of `d`. -/
def endIR (c : Bool) {Γ : List Ty} (D : Var Γ .f64) : Exp Γ .f32 :=
  .ite (.lt64 (.var D) (.f64 (wN 0))) (p0 c) (p0 (!c))
where p0 (c : Bool) {Γ : List Ty} : Exp Γ .f32 := .f32 (if c then 0x3f800000 else 0)

/-- `midF`, on `[d, x, a]`. -/
def midIR (n : Names) (K : Ker) (c : Bool) : Exp [.f64, .f64, .f64] .f32 :=
  .note (.rem "1/2 <= x/a <= 2, Temme's form. w = (x-a)/(x+a), E = x - a - a log(x/a) = w (d - 2a w^2 (1/3 + w^2/5 + ...)),") <|
  .note (.rem "and the smaller of P and Q is e^-E (erfcx(sqrt(E))/2 +- S(a, w)/sqrt(2 pi a)).") <|
  .let_ "w" (.div64 (v# 0) (.add64 (v# 1) (v# 2))) <|
  .let_ "w2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w16" (.mul64 (v# 0) (v# 0)) <|
  .let_ "E" (.mul64 (v# 4) (.sub64 (v# 5) (.mul64 (.mul64 (.add64 (v# 7) (v# 7)) (v# 3))
    (estIR [.succ (.succ (.succ .zero)), .succ (.succ .zero), .succ .zero, .zero] (f64s wA))))) <|
  .ite (.lt64 (.f64 w150) (v# 0)) (endIR c (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.let_ "r" (.mul64 (call2 n.s sBody (v# 8) (v# 5)) (rtIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) <|
     .let_ "z" (.sqrt64 (v# 1)) <|
     .let_ "ec" ecBody <|
     .let_ "s" (.mul64 (callD n.ex K.ex (.neg64 (v# 3))) (.add64 (.mul64 (.f64 wHalf) (v# 0)) (.ite (.lt64 (v# 9) (.f64 (wN 0))) (.neg64 (v# 2)) (v# 2)))) <|
     .let_ "t" (.sub64 (.f64 (wN 1)) (v# 0)) <|
     .rnd (.ite (.lt64 (v# 11) (.f64 (wN 0))) (if c then v# 0 else v# 1) (if c then v# 1 else v# 0)))

/-- `prF` on the variable `p = a² + 17a`. -/
def prIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  let k : ℕ → Exp (.f64 :: Γ) .f64 := fun i => .add64 (v# 0) (.f64 (wP.getD i 0))
  .mul64 (.mul64 (.mul64 (k 0) (k 1)) (.mul64 (k 2) (k 3))) (.mul64 (.mul64 (k 4) (k 5)) (.mul64 (k 6) (k 7)))

/-- `farF`, on `[d, x, a]`. -/
def farIR (n : Names) (K : Ker) (c : Bool) : Exp [.f64, .f64, .f64] .f32 :=
  .note (.rem "D = x^a e^-x/Gamma(a+1) = e^-E h/(sqrt(2 pi z) G(z)), 1/G = 1 - 1/(12z) + ... For a >= 8: z = a,") <|
  .note (.rem "E = x - a - a log(x/a), h = 1. For a < 8: z = a+16, E = z log(z) - 16 + (x - a - a log(x)), h = (a+1)...(a+16).") <|
  .let_ "zs" (.add64 (v# 2) (.f64 (wN 16))) <|
  .let_ "z" (.ite (.lt64 (v# 3) (.f64 (wN 8))) (v# 0) (v# 3)) <|
  .let_ "xa" (.div64 (v# 3) (v# 4)) <|
  .let_ "l" (.ite (.lt64 (v# 5) (.f64 (wN 8))) (v# 4) (v# 0)) <|
  .let_ "El" (.sub64 (v# 4) (.mul64 (v# 6) (callD n.lg K.lg (v# 0)))) <|
  .let_ "Es" (.add64 (.sub64 (.mul64 (v# 3) (callD n.lg K.lg (v# 3))) (.f64 (wN 16))) (v# 0)) <|
  .let_ "E" (.ite (.lt64 (v# 8) (.f64 (wN 8))) (v# 0) (v# 1)) <|
  .ite (.lt64 (.f64 w150) (v# 0)) (endIR c (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.let_ "u" (.div64 (.f64 (wN 1)) (v# 5)) <|
     .let_ "u2" (.mul64 (v# 0) (v# 0)) <|
     .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
     .let_ "Dl" (.mul64 (.mul64 (callD n.ex K.ex (.neg64 (v# 3))) (rtIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
       (estIR [.succ (.succ .zero), .succ .zero, .zero] (f64s wG))) <|
     .let_ "p" (.add64 (.mul64 (v# 13) (v# 13)) (.mul64 (.f64 (wN 17)) (v# 13))) <|
     .let_ "h" prIR <|
     .let_ "Ds" (.mul64 (v# 2) (v# 0)) <|
     .let_ "D" (.ite (.lt64 (v# 16) (.f64 (wN 8))) (v# 0) (v# 3)) <|
     .ite (.lt64 (v# 16) (.ite (.lt64 (v# 17) (.f64 (wN 4))) (.f64 (wN 4)) (v# 17)))
       (.note (.rem "P = D (1 + x/(a+1) + ...).") <| .rnd (outIR c false (.mul64 (v# 0) (call2 n.ser serHBody (v# 17) (v# 16)))))
       (.note (.rem "Q = D a (1/(x+1-a - ...)).") <| .rnd (outIR c true (.mul64 (.mul64 (v# 0) (v# 17)) (call2 n.cf (cfBody 10) (v# 17) (v# 16))))))

/-- Whether `farF` is taken, on `[d, x, a]`. -/
def farTest : Exp [.f64, .f64, .f64] .bool :=
  .note (.rem "Not a >= 8 and 1/2 <= x/a <= 2.") <|
  .let_ "lo" (.ite (.lt64 (v# 1) (v# 2)) (v# 1) (v# 2)) <|
  .let_ "hi" (.ite (.lt64 (v# 2) (v# 3)) (v# 3) (v# 2)) <|
  .let_ "lo2" (.add64 (v# 1) (v# 1)) <|
  .lt64 (.ite (.lt64 (v# 5) (.f64 (wN 8))) (.f64 (wN 0)) (v# 0)) (v# 1)

/-- The kernel, on `[x, a]`. -/
def kerIR (n : Names) (K : Ker) (c : Bool) : Exp [.f64, .f64] .f32 :=
  .let_ "d" (.sub64 (v# 0) (v# 1)) <|
  .ite farTest
    (match c with
      | true => .ite (.lt64 (.ite (.lt64 (v# 2) (.f64 (wN 1))) (v# 1) (.f64 (wN 4))) (.f64 (wN 4)))
          (.rnd (call2 n.small (smallBody n K) (v# 2) (v# 1))) (farIR n K true)
      | false => farIR n K false)
    (midIR n K c)

def badIR {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool :=
  .ite (.eq (.var u) (.word (0x80000000#32))) (.bconst false) (.ult (.word (0x7f800000#32)) (.var u))
def zeroIR {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool := .eq (.and (.var u) (.word 0x7fffffff#32)) (.word 0#32)
def infIR {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool := .eq (.var u) (.word 0x7f800000#32)
def nanIR {Γ : List Ty} : Exp Γ .f32 := .f32 0x7fc00000

/-- `coldF`, on `[ux, ua]`. -/
def coldIR (c : Bool) : Exp [.u32, .u32] .f32 :=
  .note (.rem "Zero, +inf, a negative argument or NaN. No limit exists at (0, 0) and (inf, inf).") <|
  .ite (badIR (.succ .zero)) nanIR <| .ite (badIR .zero) nanIR <|
  .ite (zeroIR (.succ .zero)) (.ite (zeroIR .zero) nanIR (endIR.p0 (!c))) <|
  .ite (infIR .zero) (.ite (infIR (.succ .zero)) nanIR (endIR.p0 (!c))) (endIR.p0 c)

/-- The program: `a` is the first argument. -/
def fn (name cold : String) (n : Names) (K : Ker) (c : Bool) : Fn2 :=
  ⟨name, .let_ "ua" (.bits (v# 1)) <| .let_ "ux" (.bits (v# 1)) <|
    .ite (.ite (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32)) (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) (.bconst false))
      (.let_ "A" (.ext (v# 3)) <| .let_ "X" (.ext (v# 3)) <|
        .call (ps := [.f64, .f64]) (params := ["a", "x"]) n.ker .dontCare (kerIR n K c) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
      (.call (ps := [.u32, .u32]) (params := ["ua", "ux"]) cold .cold (coldIR c) (.tcons (v# 1) (.tcons (v# 0) .tnil)))⟩

end Mathri.Special.GammaInc.F32
