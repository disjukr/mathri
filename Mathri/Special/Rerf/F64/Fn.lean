/-
The faithful binary64 `rerf`, `1/erf x`, on the rows of `erf_cr`'s first stage (docs/rerf.md):

    2^-30 ≤ |x| < 95.5/16:  s + l near erf |x|;  e = RN(s + l),  d = s + l - e,  q = RN(1/e),
                            r = (1 - q·e) - q·d;  q + q·r
    |x| ≥ 95.5/16:          1
    |x| < 2^-30:            (√π/2)/|x|, by way of |x|·2^64

each with the sign of `x`. `f` says whether the program uses FMA.
-/
module

public import Mathri.Erf.F64.Row.Head
public import Mathri.F64.MulAdd
public import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Special.Rerf.F64

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats

/-- The words of `1`, `2^64` and `RN(√π/2)`. -/
def w1 : ℕ := 0x3ff0000000000000
def wS : ℕ := 0x43f0000000000000
def wC : ℕ := 0x3fec5bf891b4ef6b

/-- `1/(s + l)`. -/
def rcK (f : Bool) (s l : Binary64) : Binary64 :=
  let e := s + l
  let d := (s - e) + l
  let q := f64w w1 / e
  let r := (if f then ExecFloat.Binary.fma (-q) e (f64w w1)
    else (f64w w1 - q * e) - dkP q e (q * e)) - q * d
  ma f q r q

/-- Where the rows end, on `|x|` and its word. -/
def rcTail (ax : BitVec 64) : Binary64 :=
  let large := (ax - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo
  let y := f64w wC / ((if large then f64w w1 else f64w ax.toNat) * f64w wS) * f64w wS
  if large then f64w w1 else y

/-- The model. -/
def rerfF (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    a64Sgn (rcK f (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x
  else a64Sgn (rcTail (absW x)) x

/-- `1/(s + l)` with the sign of `x`, on `[l, s, z, z, r, r, S, a, ax, ux, x]`. -/
def bodyIR (f : Bool) : Exp [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "\nerf |x| ~ s + l = e + d. q = 1/e, r = 1 - q*(s + l), and 1/erf |x| ~ q + q*r, with the \
      sign of x.") <|
  .let_ "e" (.add64 (v# 1) (v# 0)) <|
  .let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  .let_ "q" (.div64 (.f64 w1) (v# 1)) <|
  -- [q, d, e, l, s, …, ax, ux, x]
  if f then
    .let_ "r" (.sub64 (.fma64 (.neg64 (v# 0)) (v# 2) (.f64 w1)) (.mul64 (v# 0) (v# 1))) <|
    .let_ "y" (maIR true (v# 1) (v# 0) (v# 1)) <|
    rowSgnIR .zero (v# 14)
  else
    .let_ "p" (.mul64 (v# 0) (v# 2)) <|
    .let_ "r" (.sub64 (.sub64 (.sub64 (.f64 w1) (v# 0)) (dkPCall (v# 1) (v# 3) (v# 0)))
      (.mul64 (v# 1) (v# 2))) <|
    .let_ "y" (maIR false (v# 2) (v# 0) (v# 2)) <|
    rowSgnIR .zero (v# 15)

/-- The rest, on `[ax, ux, x]`. -/
def tailIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem
      "|x| >= 95.5/16: 1. |x| < 2^-30 and NaN: (sqrt(pi)/2)/|x|, through |x|*2^64, which is not \
          subnormal; |x| is 1 in the quotient where that is not the result. Both with the sign of x.") <|
  .let_ "large" (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 erLo)))
    (.word (BitVec.ofNat 64 (0x7ff0000000000001 - erLo)))) <|
  .let_ "a" (.ite (v# 0) (.f64 w1) (.ofBits64 (v# 1))) <|
  .let_ "y" (.mul64 (.div64 (.f64 wC) (.mul64 (v# 0) (.f64 wS))) (.f64 wS)) <|
  -- [y, a, large, ax, ux, x]
  .let_ "z" (.ite (v# 2) (.f64 w1) (v# 0)) <|
  rowSgnIR .zero (v# 5)

/-- The program. -/
def rerfFn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, erfHeadIR f T (bodyIR f) tailIR⟩

private theorem bodyIR_eval (f : Bool) (T : List (BitVec 64)) (x : Binary64) :
    (bodyIR f).evalP rwPool (erfHeadEnv f T x) =
      a64Sgn (rcK f (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x := by
  unfold bodyIR
  rw [note_eval, let_eval, let_eval, let_eval]
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [let_eval, let_eval, let_eval, rowSgnIR_eval (x := x) _ rfl]
    simp only [Exp.evalP, Env.get, dkPCall_eval, maIR]
    rfl
  · simp only [↓reduceIte]
    rw [let_eval, let_eval, rowSgnIR_eval (x := x) _ rfl]
    rfl

private theorem tailIR_eval (x : Binary64) :
    tailIR.evalP rwPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = a64Sgn (rcTail (absW x)) x := by
  unfold tailIR
  rw [note_eval, let_eval, let_eval, let_eval, let_eval, rowSgnIR_eval (x := x) _ rfl]
  refine congrArg (a64Sgn · x) ?_
  unfold rcTail
  refine (ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo) rfl rfl
    (congrArg (fun t => f64w wC / (t * f64w wS) * f64w wS)
      (ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo) rfl rfl rfl)))

theorem rerfFn_run (f : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (rerfFn f T name).run x = rerfF f T x :=
  erfHeadIR_eval f T (bodyIR_eval f T x) (tailIR_eval x)

end Mathri.Special.Rerf.F64
