/-
`trigamma` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without:

    1 ≤ x < 16           the row of x: ψ₁(c + z), z = x - c exact
    2^-30 ≤ x < 1        ψ₁(1 + x) by the row of 1 + x, z = x - (c - 1), plus 1/x² as a pair
    16 ≤ x < 2^60        the asymptotic series
    otherwise, out of line:
      2^-512 < x < 2^-30 1/x², x scaled into [1/2, 1)
      0 < x ≤ 2^-512     +∞                                         overflow
      ±0                 +∞                                         divide-by-zero
      2^60 ≤ x           1/x, +0 at +∞
      x < 0, NaN         NaN                                        invalid
-/
module

public import Mathri.Special.Digamma.F64.Fn
public import Mathri.Special.Trigamma.F64.Big

@[expose] public section

namespace Mathri.Special.Trigamma.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Digamma.F64 (oneP dK dW rowRIR nm)

/-- The words of `2^-30`, `2^60` and `2^-512`. -/
def wT0 : BitVec 64 := 0x3e10000000000000#64
def wT1 : BitVec 64 := 0x43b0000000000000#64
def wO : BitVec 64 := 0x1ff0000000000000#64

/-! ## The model -/

/-- `ψ₁(1 + x) + 1/x²`. -/
def smlF (b : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  pairSum (invSq b x).1 (invSq b x).2 (oneP b T x).1 (oneP b T x).2

/-- `x` scaled into `[1/2, 1)`, and the scale of the result. -/
def scF (x : Binary64) : Binary64 := x * f64w ((2045#64 - bits64 x >>> 52) <<< 52).toNat
def scC (x : Binary64) : Binary64 := f64w ((3067#64 - (bits64 x >>> 52) <<< 1) <<< 52).toNat

/-- `1/x²` for `2^-512 < x < 2^-30`. -/
def tinyF (b : Bool) (x : Binary64) : Binary64 := ((invSq b (scF x)).1 + (invSq b (scF x)).2) * scC x

/-- The other `x`. -/
def slowF (b : Bool) (x : Binary64) : Binary64 :=
  if absW x = 0#64 then d64 0x7ff0000000000000
  else if (0x7ff0000000000000#64).toNat < (bits64 x).toNat then d64 wNaN64
  else if (bits64 x).toNat < wT0.toNat then if wO.toNat < (bits64 x).toNat then tinyF b x else d64 0x7ff0000000000000
  else if bits64 x = 0x7ff0000000000000#64 then d64 0
  else d64 w1P / x

/-- The model. -/
def tgF (b : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (bits64 x - 0x3ff0000000000000#64).toNat < (0x0040000000000000#64).toNat then
    (dK b T x (x - dW T x 12)).1 + (dK b T x (x - dW T x 12)).2
  else if (bits64 x - wT0).toNat < (wT1 - wT0).toNat then
    if (bits64 x).toNat < (0x3ff0000000000000#64).toNat then smlF b T x else bigF b x
  else slowF b x

/-! ## The program -/

/-- The kernel on the row at `r`, on `[r, z]`. -/
def rowBody (b : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "psi1(c + z) for the row at r, c its center.") <|
  .let_ "rp" (v# 0) <| .let_ "z1" (v# 2) <| .let_ "zs" (v# 0) <| rowKerIR b T

/-- The other `x`, on `[x]`. -/
def slowFn (b : Bool) : Fn1D := ⟨nm b "trigamma_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.flag .divByZero (v# 1) (.f64 0x7ff0000000000000)) <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.ult (v# 0) (.word wT0))
    (.note (.rem "x < 2^-30: 1/x^2, which overflows up to 2^-512. y is x scaled into [1/2, 1).") <|
     .ite (.ult (.word wO) (v# 0))
      (.let_ "y" (.mul64 (v# 1) (.ofBits64 (.shl (.isub (.word 2045#64) (.shr (v# 0) 52)) 52))) <|
       .let_ "C" (.ofBits64 (.shl (.isub (.word 3067#64) (.shl (.shr (v# 1) 52) 1)) 52)) <|
       .unpack (names := ["h", "l"]) (invSqIR b (.succ .zero)) <|
       .mul64 (.add64 (v# 1) (v# 0)) (v# 2)) <|
      .flag .overflow (v# 1) (.f64 0x7ff0000000000000)) <|
  .note (.rem "\nx >= 2^60: 1/x; +0 at +inf.") <|
  .ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.f64 0) (.div64 (.f64 w1P) (v# 1))⟩

section
variable {Γ : List Ty}

/-- The call of the kernel. -/
def rowCall (b : Bool) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["z", "r"]) (nm b "trigamma_row") .hot (rowBody b T) (.tcons z (.tcons r .tnil))

theorem rowCall_eval (b : Bool) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCall b T z r).evalP rwPool ρ =
      ((rowKerF b (rowW T (r.evalP rwPool ρ) (r.evalP rwPool ρ)) (z.evalP rwPool ρ) (z.evalP rwPool ρ)).1,
        (rowKerF b (rowW T (r.evalP rwPool ρ) (r.evalP rwPool ρ)) (z.evalP rwPool ρ) (z.evalP rwPool ρ)).2, ()) :=
  rowKerIR_eval b T _ _ _ _ _
end

/-- `smlF`, on `[ux, x]`. -/
def smlIR (b : Bool) (T : List (BitVec 64)) : Exp [.u64, .f64] .f64 :=
  .note (.rem "x < 1: psi1(1 + x) + 1/x^2, x = c - 1 + z.") <|
  .let_ "y" (.add64 (.f64 Mathri.Special.Digamma.F64.wOne) (v# 1)) <|
  .let_ "r" (rowRIR (.bits64 (v# 0))) <|
  .unpack (names := ["s", "l"]) (rowCall b T (.sub64 (v# 3) (rwIR T (v# 0) 13)) (v# 0)) <|
  -- [l, s, r, y, ux, x]
  .unpack (names := ["h", "hl"]) (invSqIR b (.succ (.succ (.succ (.succ (.succ .zero)))))) <|
  -- [hl, h, l, s, …]
  pairSumIR (.succ .zero) .zero (.succ (.succ (.succ .zero))) (.succ (.succ .zero))

/-- The program. -/
def tgFn (b : Bool) (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "1 <= x < 16: a table of centers c, 16 to a binade; psi1(c + z), z = x - c exact.") <|
  .ite (.ult (.isub (v# 0) (.word 0x3ff0000000000000#64)) (.word 0x0040000000000000#64))
    (.let_ "r" (rowRIR (v# 0)) <|
     .unpack (names := ["s", "l"]) (rowCall b T (.sub64 (v# 2) (rwIR T (v# 0) 12)) (v# 0)) <|
     .add64 (v# 1) (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wT0)) (.word (wT1 - wT0))) true)
    (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (smlIR b T) (bigIR b (.succ .zero))) <|
  .note (.rem "\nTiny, huge and negative x, infinities, NaN.") ((slowFn b).cold (nm b "trigamma_slow") (v# 1))⟩

attribute [local irreducible] invSq in
theorem slowFn_run (b : Bool) (x : Binary64) : (slowFn b).run x = slowF b x := by
  unfold slowFn Fn1D.run Exp.eval slowF tinyF scF scC
  rw [show d64 wNaN64 = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat from rfl]
  simp only [Exp.evalP, Env.get, invSqIR_eval, Env.pushT, List.reverseAux, decide_eq_true_eq]

theorem smlIR_eval (b : Bool) (T : List (BitVec 64)) (u : BitVec 64) (x : Binary64) :
    (smlIR b T).evalP rwPool (.cons u (.cons x .nil)) = smlF b T x := by
  unfold smlIR
  rw [note_eval, let_eval, let_eval, unpack_eval, rowCall_eval, unpack_eval]
  erw [invSqIR_eval b]
  exact pairSumIR_eval _ _ _ _ _ _

theorem tgFn_run (b : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) : (tgFn b T name).run x = tgF b T x := by
  unfold tgFn tgF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, unpack_eval, rowCall_eval]; rfl
  · refine ite_eval ?_ ?_ (slowFn_run b x)
    · simp only [Exp.evalP, Env.get]
    · exact ite_eval rfl (smlIR_eval b T _ x) (bigIR_eval b _ _)

end Mathri.Special.Trigamma.F64
