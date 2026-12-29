/-
The binary64 `riemann_zeta` as a MathriIR program, in round-to-nearest, with FMA (`b`) or without. `c` is the even
integer nearest `x` and `h = x - c`, exact, `|h| ≤ 1`:

    2^-60 ≤ |x|, -269 < x < 55       c < 0: h·R(h)·e^(λh - 4)·S    the row of c, S a power of two
                                     c ≥ 0: P(h) + 1/(x - 1)       +∞ at x = 1 (divide-by-zero)
    otherwise, out of line:
      |x| < 2^-60                    -1/2
      55 ≤ x, +∞                     1
      x ≤ -269                       ±∞ (overflow) by the sign of ζ(x), 0 at the even integers
      -∞, NaN                        NaN                           invalid
-/
module

public import Mathri.Special.RiemannZeta.F64.Ops
public import Mathri.Special.F64.ExpPair
public import Mathri.Special.F64.PairSum
public import Mathri.Special.F64.ScaleBack
public import Mathri.Erf.F64.Row.Fn
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

/-- `1.5·2^53`, `2^-60`, `55`, `269`, `2^53`, `2^52`, the infinity, `-1`, `1`, `1/2`, `-1/2`. -/
def wM : ℕ := 0x4348000000000000
def wLo : BitVec 64 := 0x3c30000000000000#64
def wTop : BitVec 64 := 0x404b800000000000#64
def wBot : BitVec 64 := 0x4070d00000000000#64
def w53 : BitVec 64 := 0x4340000000000000#64
def w52 : ℕ := 0x4330000000000000
def wInf : BitVec 64 := 0x7ff0000000000000#64
def wN1 : ℕ := 0xbff0000000000000
def w1 : ℕ := 0x3ff0000000000000
def wH : ℕ := 0x3fe0000000000000
def wNH : ℕ := 0xbfe0000000000000

/-! ## The model -/

/-- The words of the row at `r`. -/
def row (T : List (BitVec 64)) (r : BitVec 32) (n : ℕ) : List ℕ := (List.range n).map (rwAt T r)

/-- `c < 0`, `k = c/2`. -/
def negF (b : Bool) (K : Ker64) (T : List (BitVec 64)) (k : BitVec 32) (h : Binary64) : Binary64 :=
  let W := row T (k * 26#32 + 3484#32) 26
  let s := nK b (W.drop 2) h
  let e := eK b (d64 (W.getD 1 0)) h
  let E := exPair K (d64 w1) e.1 e.2
  let v := mK b h s.1 s.2 E.1 E.2
  sback (v.1 + v.2) (d64 (W.getD 0 0))

/-- `1/(w + we)` as a pair: `q = RN(1/w)` and `q·(1 - q·(w + we))`. -/
def invP (b : Bool) (w we : Binary64) : Binary64 × Binary64 :=
  let q := d64 w1 / w
  let p := q * w
  (q, q * ((d64 w1 - p) - mulE b q w p - q * we))

/-- `c ≥ 0`. -/
def posF (b : Bool) (T : List (BitVec 64)) (k : BitVec 32) (h x : Binary64) : Binary64 :=
  let s := pK b (row T (k * 17#32 + 3484#32) 17) h
  let w := t2s x (d64 wN1)
  let q := invP b w.1 w.2
  pairSum s.1 s.2 q.1 q.2

/-- The low word of `x + 1.5·2^53`: `c/2`. -/
def kF (x : Binary64) : BitVec 32 := (bits64 (x + d64 wM)).setWidth 32

/-- `x - c`. -/
def hF (x : Binary64) : Binary64 := x - ((x + d64 wM) - d64 wM)

/-- `2^-60 ≤ |x|`, `-269 < x < 55`. -/
def mainF (b : Bool) (K : Ker64) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (kF x).toNat < (0x80000000#32).toNat then
    if bits64 x = 0x3ff0000000000000#64 then d64 wInf.toNat else posF b T (kF x) (hF x) x
  else negF b K T (kF x) (hF x)

/-- `x ≤ -269`. -/
def farF (x : Binary64) : Binary64 :=
  if (absW x).toNat < w53.toNat then
    let y := x * d64 wH
    let t := y - d64 w52
    let h := y - (t + d64 w52)
    if absW h = 0#64 then d64 (0#64).toNat
    else d64 (((bits64 h ^^^ (bits64 t <<< 63)) &&& 0x8000000000000000#64) ||| wInf).toNat
  else d64 (0#64).toNat

/-- The other `x`. -/
def slowF (x : Binary64) : Binary64 :=
  if (absW x).toNat < wLo.toNat then d64 wNH
  else if (bits64 x).toNat < (0x7ff0000000000001#64).toNat then d64 w1
  else if (bits64 x - 0x8000000000000000#64).toNat < wInf.toNat then farF x
  else d64 wNaN64

/-- The model. -/
def zetaF (b : Bool) (K : Ker64) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - wLo).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wTop - wLo else wBot - wLo).toNat then
    mainF b K T x
  else slowF x

/-! ## The program -/

/-- The `i`-th latest value of a kernel and the latest one. -/
def tupIR {Γ : List Ty} (ops : List SL.Op) (n i : ℕ) : Exp (SL.Ctx Γ n) (.tup [.f64, .f64]) :=
  SL.compile ops n (.tcons (SL.varIR (SL.after ops n) i) (.tcons (SL.varIR (SL.after ops n) 0) .tnil))

theorem tupIR_eval {Γ : List Ty} (ops : List SL.Op) (n i : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (tupIR ops n i).evalP rwPool ρ =
      ((SL.run ops (SL.vals n ρ)).getD i (SL.word 0), (SL.run ops (SL.vals n ρ)).getD 0 (SL.word 0), ()) := by
  unfold tupIR
  rw [SL.compile_eval]
  simp only [Exp.evalP, SL.varIR_run]

section
variable {Γ : List Ty}

/-- `nK`, on `[h, r, …]`. -/
def nKIR (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "R(h) = R0 + R1*h + ... + R21*h^21 = s + l: R0 and R2 are pairs, the last 17 terms \
          Estrin's scheme, the leading products and sums with their errors.") <|
  .let_ "R0" (rwIR T (v# 1) 2) <|
  .let_ "R0l" (rwIR T (v# 2) 3) <|
  .let_ "R1" (rwIR T (v# 3) 4) <|
  .let_ "R2" (rwIR T (v# 4) 5) <|
  .let_ "R2l" (rwIR T (v# 5) 6) <|
  .let_ "R3" (rwIR T (v# 6) 7) <|
  .let_ "R4" (rwIR T (v# 7) 8) <|
  .let_ "R5" (rwIR T (v# 8) 9) <|
  .let_ "R6" (rwIR T (v# 9) 10) <|
  .let_ "R7" (rwIR T (v# 10) 11) <|
  .let_ "R8" (rwIR T (v# 11) 12) <|
  .let_ "R9" (rwIR T (v# 12) 13) <|
  .let_ "R10" (rwIR T (v# 13) 14) <|
  .let_ "R11" (rwIR T (v# 14) 15) <|
  .let_ "R12" (rwIR T (v# 15) 16) <|
  .let_ "R13" (rwIR T (v# 16) 17) <|
  .let_ "R14" (rwIR T (v# 17) 18) <|
  .let_ "R15" (rwIR T (v# 18) 19) <|
  .let_ "R16" (rwIR T (v# 19) 20) <|
  .let_ "R17" (rwIR T (v# 20) 21) <|
  .let_ "R18" (rwIR T (v# 21) 22) <|
  .let_ "R19" (rwIR T (v# 22) 23) <|
  .let_ "R20" (rwIR T (v# 23) 24) <|
  .let_ "R21" (rwIR T (v# 24) 25) <|
  .let_ "z" (v# 24) <|
  tupIR (Γ := .f64 :: .u32 :: Γ) (nOps b) 25 (nS b)

/-- `eK`, on `[h, r, …]`. -/
def eKIR (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "dh + dl = la*h - 4.") <|
  .let_ "la" (rwIR T (v# 1) 1) <| .let_ "z" (v# 1) <| tupIR (Γ := .f64 :: .u32 :: Γ) (eOps b) 2 2

/-- `mK`, on `[El, E, l, s, h, …]`. -/
def mKIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "h*(s + l)*(E + El) = v + w.") <| tupIR (Γ := Γ) (mOps b) 5 (mV b)

/-- `pK`, on `[h, r, …]`. -/
def pKIR (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "P(h) = P0 + P1*h + ... + P14*h^14 = s + l: P0 and P1 are pairs.") <|
  .let_ "P0" (rwIR T (v# 1) 0) <|
  .let_ "P0l" (rwIR T (v# 2) 1) <|
  .let_ "P1" (rwIR T (v# 3) 2) <|
  .let_ "P1l" (rwIR T (v# 4) 3) <|
  .let_ "P2" (rwIR T (v# 5) 4) <|
  .let_ "P3" (rwIR T (v# 6) 5) <|
  .let_ "P4" (rwIR T (v# 7) 6) <|
  .let_ "P5" (rwIR T (v# 8) 7) <|
  .let_ "P6" (rwIR T (v# 9) 8) <|
  .let_ "P7" (rwIR T (v# 10) 9) <|
  .let_ "P8" (rwIR T (v# 11) 10) <|
  .let_ "P9" (rwIR T (v# 12) 11) <|
  .let_ "P10" (rwIR T (v# 13) 12) <|
  .let_ "P11" (rwIR T (v# 14) 13) <|
  .let_ "P12" (rwIR T (v# 15) 14) <|
  .let_ "P13" (rwIR T (v# 16) 15) <|
  .let_ "P14" (rwIR T (v# 17) 16) <|
  .let_ "z" (v# 17) <|
  tupIR (Γ := .f64 :: .u32 :: Γ) (pOps b) 18 (pS b)

/-- `sback` with both products and a selection: the sign of `ζ` changes from a cell to the next, so that a branch on it
is mispredicted half of the time. -/
def sbackSelIR {Γ : List Ty} (R C : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["R", "back"]) (.tcons R (.tcons C .tnil)) <|
  .let_ "rn" (.neg64 (.mul64 (.neg64 (v# 1)) (v# 0))) <|
  .let_ "rp" (.mul64 (v# 2) (v# 1)) <|
  .ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0)

attribute [local irreducible] ExecFloat.Binary.ofNatBits in
theorem sbackSelIR_eval {Γ : List Ty} (R C : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (sbackSelIR R C).evalP pool ρ = sback (R.evalP pool ρ) (C.evalP pool ρ) := by
  simp only [sbackSelIR, sback, Exp.evalP, Env.get, Env.pushT, List.reverseAux, d64, decide_eq_true_eq]

/-- `negF`, on `[h, k, …]`. -/
def negIR (b : Bool) (KI : Ker64IR) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "c < 0: zeta(x) = h*R(h)*exp(la*h - 4)*S; the row has S, la, and the coefficients of R.") <|
  .let_ "r" (.iadd (.imul (v# 1) (.word 26#32)) (.word 3484#32)) <|
  .let_ "h1" (v# 1) <|
  .unpack (names := ["s", "l"]) (nKIR b T) <|
  -- [l, s, h1, r, h, k, …]
  .unpack (names := ["dh", "dl"]) (.let_ "r1" (v# 3) <| .let_ "h2" (v# 3) <| eKIR b T) <|
  .unpack (names := ["E", "El"]) (exPairIR KI w1) <|
  -- [El, E, dl, dh, l, s, h1, r, …]
  .unpack (names := ["v", "w"])
    (.let_ "h3" (v# 6) <| .let_ "s1" (v# 6) <| .let_ "l1" (v# 6) <| .let_ "E1" (v# 4) <| .let_ "El1" (v# 4) <|
      mKIR b) <|
  -- [w, v, El, E, dl, dh, l, s, h1, r, …]
  .note (.rem "One rounding, then the scale, which may overflow.") <|
  sbackSelIR (.add64 (v# 1) (v# 0)) (rwIR T (v# 9) 0)

/-- `invP`, on `[we, w, …]`. -/
def invIR (b : Bool) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "1/(w + we) = q + q2, q2 = q*(1 - q*(w + we)).") <|
  .let_ "q" (.div64 (.f64 w1) (v# 1)) <|
  .let_ "p" (.mul64 (v# 0) (v# 2)) <|
  .let_ "e" (.sub64 (.sub64 (.sub64 (.f64 w1) (v# 0)) (mulEIR b (v# 1) (v# 3) (v# 0))) (.mul64 (v# 1) (v# 2))) <|
  .tcons (v# 2) (.tcons (.mul64 (v# 2) (v# 0)) .tnil)

/-- `t2s x (-1)`, on `[x, …]`. -/
def wIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "w + we = x - 1 exactly.") <|
  .let_ "w" (.add64 (v# 0) (.f64 wN1)) <|
  .let_ "B" (.sub64 (v# 0) (v# 1)) <|
  .tcons (v# 1) (.tcons (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 0))) (.sub64 (.f64 wN1) (v# 0))) .tnil)

/-- `posF`, on `[h, k, x, …]`. -/
def posIR (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "c >= 0: zeta(x) = P(h) + 1/(x - 1); the row has the coefficients of P.") <|
  .let_ "r" (.iadd (.imul (v# 1) (.word 17#32)) (.word 3484#32)) <|
  .let_ "h1" (v# 1) <|
  .unpack (names := ["s", "l"]) (pKIR b T) <|
  -- [l, s, h1, r, h, k, x, …]
  .unpack (names := ["w", "we"]) (.let_ "x1" (v# 6) wIR) <|
  .unpack (names := ["q", "q2"]) (invIR b) <|
  -- [q2, q, we, w, l, s, …]
  pairSumIR (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ (.succ (.succ (.succ .zero)))) (.succ .zero) .zero

end

/-- `mainF`, on `[ax, ux, x]`. -/
def mainIR (b : Bool) (KI : Ker64IR) (T : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "c, the even integer nearest x, k = c/2 and h = x - c, exact.") <|
  .let_ "t" (.add64 (v# 2) (.f64 wM)) <|
  .let_ "k" (.trunc (.bits64 (v# 0))) <|
  .let_ "h" (.sub64 (v# 4) (.sub64 (v# 1) (.f64 wM))) <|
  -- [h, k, t, ax, ux, x]
  .ite (.ult (v# 1) (.word 0x80000000#32))
    (.ite (.expect (.eq (v# 4) (.word 0x3ff0000000000000#64)) false)
      (.flag .divByZero (.f64 0) (.ofBits64 (.word wInf)))
      (.let_ "x1" (v# 5) <| .let_ "k1" (v# 2) <| .let_ "h0" (v# 2) <| posIR b T))
    (negIR b KI T)

/-- `farF`, on `[ax, ux, x]`. -/
def farIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "x <= -269: the sign of sin(pi*x/2); h = x/2 less the nearest integer, whose parity is that of t.") <|
  .ite (.ult (v# 0) (.word w53))
    (.let_ "y" (.mul64 (v# 2) (.f64 wH)) <|
     .let_ "t" (.sub64 (v# 0) (.f64 w52)) <|
     .let_ "h" (.sub64 (v# 1) (.add64 (v# 0) (.f64 w52))) <|
     .ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.ofBits64 (.word 0#64)) <|
     .flag .overflow (v# 5) <|
     .ofBits64 (.or (.and (.xor (.bits64 (v# 0)) (.shl (.bits64 (v# 1)) 63)) (.word 0x8000000000000000#64)) (.word wInf)))
    (.ofBits64 (.word 0#64))

/-- The program on the other `x`. -/
def slowFn : Fn1D := ⟨"riemann_zeta_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word wLo)) (.f64 wNH) <|
  .note (.rem "55 <= x: 1.") <|
  .ite (.ult (v# 1) (.word 0x7ff0000000000001#64)) (.f64 w1) <|
  .ite (.ult (.isub (v# 1) (.word 0x8000000000000000#64)) (.word wInf)) farIR <|
  .note (.rem "-inf and NaN.") <|
  .flag .invalid (v# 2) (.f64 wNaN64)⟩

/-- The program. -/
def zetaFn (b : Bool) (KI : Ker64IR) (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "2^-60 <= |x|, -269 < x < 55.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wLo))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word (wTop - wLo)) (.word (wBot - wLo)))) true)
    (mainIR b KI T) <|
  .note (.rem "\nTiny and large x, infinities, NaN.") (slowFn.cold "riemann_zeta_slow" (v# 2))⟩

/-! ## The program is the model -/

set_option maxRecDepth 4000 in
theorem nKIR_eval {Γ : List Ty} (b : Bool) (T : List (BitVec 64)) (h : Binary64) (r : BitVec 32) (ρ : Env Γ) :
    (nKIR b T).evalP rwPool (.cons h (.cons r ρ)) =
      ((nK b ((row T r 26).drop 2) h).1, (nK b ((row T r 26).drop 2) h).2, ()) := by
  simp only [nKIR, rwIR, Exp.evalP, Env.get]
  exact tupIR_eval (nOps b) 25 (nS b) _

set_option maxRecDepth 4000 in
theorem pKIR_eval {Γ : List Ty} (b : Bool) (T : List (BitVec 64)) (h : Binary64) (r : BitVec 32) (ρ : Env Γ) :
    (pKIR b T).evalP rwPool (.cons h (.cons r ρ)) = ((pK b (row T r 17) h).1, (pK b (row T r 17) h).2, ()) := by
  simp only [pKIR, rwIR, Exp.evalP, Env.get]
  exact tupIR_eval (pOps b) 18 (pS b) _

theorem eKIR_eval {Γ : List Ty} (b : Bool) (T : List (BitVec 64)) (h : Binary64) (r : BitVec 32) (ρ : Env Γ) :
    (eKIR b T).evalP rwPool (.cons h (.cons r ρ)) =
      ((eK b (d64 (rwAt T r 1)) h).1, (eK b (d64 (rwAt T r 1)) h).2, ()) := by
  simp only [eKIR, rwIR, Exp.evalP, Env.get]
  exact tupIR_eval (eOps b) 2 2 _

theorem mKIR_eval {Γ : List Ty} (b : Bool) (h s l E El : Binary64) (ρ : Env Γ) :
    (mKIR b).evalP rwPool (.cons El (.cons E (.cons l (.cons s (.cons h ρ))))) =
      ((mK b h s l E El).1, (mK b h s l E El).2, ()) :=
  tupIR_eval (mOps b) 5 (mV b) _

variable {KI : Ker64IR} {K : Ker64}

theorem negIR_eval {Γ : List Ty} (hK : Ker64IR.Eval KI K) (b : Bool) (T : List (BitVec 64)) (h : Binary64)
    (k : BitVec 32) (ρ : Env Γ) : (negIR b KI T).evalP rwPool (.cons h (.cons k ρ)) = negF b K T k h := by
  unfold negIR
  rw [note_eval, let_eval, let_eval, unpack_eval]
  erw [nKIR_eval]
  rw [unpack_eval, let_eval, let_eval]
  erw [eKIR_eval]
  refine (unpack_eval _ _ _).trans ?_
  erw [exPairIR_eval hK]
  rw [unpack_eval, let_eval, let_eval, let_eval, let_eval, let_eval]
  erw [mKIR_eval]
  rw [note_eval, sbackSelIR_eval]
  rfl

theorem posIR_eval {Γ : List Ty} (b : Bool) (T : List (BitVec 64)) (h x : Binary64)
    (k : BitVec 32) (ρ : Env Γ) : (posIR b T).evalP rwPool (.cons h (.cons k (.cons x ρ))) = posF b T k h x := by
  unfold posIR
  rw [note_eval, let_eval, let_eval, unpack_eval]
  erw [pKIR_eval]
  refine (unpack_eval _ _ _).trans ((unpack_eval _ _ _).trans ((pairSumIR_eval _ _ _ _ _ _).trans ?_))
  simp only [invIR, wIR, Exp.evalP, mulEIR_eval, Env.get, Env.pushT, List.reverseAux]
  rfl

theorem slowFn_run (x : Binary64) : slowFn.run x = slowF x := by
  unfold slowFn Fn1D.run Exp.eval slowF farF
  simp only [farIR, Exp.evalP, Env.get, decide_eq_true_eq]

theorem zetaFn_run (hK : Ker64IR.Eval KI K) (b : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (zetaFn b KI T name).run x = zetaF b K T x := by
  unfold zetaFn zetaF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval, note_eval]
  refine ite_eval ?_ ?_ (slowFn_run x)
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  · unfold mainIR mainF
    rw [note_eval, let_eval, let_eval, let_eval]
    refine ite_eval rfl (ite_eval rfl rfl ?_) (negIR_eval hK b T _ _ _)
    rw [let_eval, let_eval, let_eval]
    exact posIR_eval b T _ _ _ _

end Mathri.Special.RiemannZeta.F64
