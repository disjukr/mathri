/-
The kernel of `log1pmx` for `2^-64 ≤ |x| < 1/16`, in round-to-nearest, with FMA (`b`) or without:

    xh = x with its low 27 bits cleared, xl = x - xh
    -x²/2 = p + g·(x + xh),  p = -xh²/2 exactly,  g = -xl/2
    result = p + (x³·q(x) + g·(x + xh))        q of degree 12, the Taylor series of (log(1 + x) - x + x²/2)/x³

The parenthesis is below `x²/30`, and its roundings (`Mathri.IR.SL`) below `0.16·2^-53·x²`, so that the last
sum rounds a value within `2^-54` relatively of the result (`near_spec`).
-/
module

public import Mathri.Special.Log1pmx.F64.Data
public import Mathri.Special.Log1pmx.Spec
public import Mathri.F64.MulAdd
public import Mathri.F64.Split
import Mathri.Special.Log1pmx.Real
import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Log1pmx.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `-1/2`. -/
def wNH : Nat := 0xbfe0000000000000

/-- `q(x)`, by Estrin's scheme; `x2 = x²`. -/
def nearQ (b : Bool) (x x2 : Binary64) : Binary64 :=
  let x4 := x2 * x2
  ma b (x4 * x4)
    (ma b x4 (d64 Data.c12) (ma b x2 (ma b (d64 Data.c11) x (d64 Data.c10)) (ma b (d64 Data.c9) x (d64 Data.c8))))
    (ma b x4 (ma b x2 (ma b (d64 Data.c7) x (d64 Data.c6)) (ma b (d64 Data.c5) x (d64 Data.c4)))
      (ma b x2 (ma b (d64 Data.c3) x (d64 Data.c2)) (ma b (d64 Data.c1) x (d64 Data.c0))))

/-- `x³·q(x) + g·(x + xh)`. -/
def nearS (b : Bool) (x xh xl : Binary64) : Binary64 :=
  let x2 := x * x
  ma b (x2 * x) (nearQ b x x2) ((x + xh) * (d64 wNH * xl))

/-- The kernel. -/
def nearF (b : Bool) (x : Binary64) : Binary64 :=
  let xh := hi x 27
  d64 wNH * xh * xh + nearS b x xh (x - xh)

/-- The kernel in the context `[a, w, x]`, `w` the word of `x`. -/
def nearIR (b : Bool) : Exp [.u64, .u64, .f64] .f64 :=
  -- [xh, a, w, x]
  .note (.rem "|x| < 1/16: -x^2/2 = p + g*(x + xh), with xh the high half of x and p = -xh^2/2 exact.")
  <| .let_ "xh" (.ofBits64 (.shl (.shr (v# 1) 27) 27))
  -- [p, xh, a, w, x]
  (.let_ "p" (.mul64 (.mul64 (.f64 wNH) (v# 0)) (v# 0))
  -- [g, p, xh, a, w, x]
  (.let_ "g" (.mul64 (.f64 wNH) (.sub64 (v# 4) (v# 1)))
  -- [x2, g, p, xh, a, w, x]
  (.note (.rem "q ~= (log(1 + x) - x + x^2/2)/x^3, its Taylor series to degree 12.")
  <| .let_ "x2" (.mul64 (v# 5) (v# 5))
  -- [x4, x2, g, p, xh, a, w, x]
  (.let_ "x4" (.mul64 (v# 0) (v# 0))
  -- [q0, x4, x2, g, p, xh, a, w, x]
  (.let_ "q0" (maIR b (v# 0)
      (maIR b (v# 1) (maIR b (.f64 Data.c7) (v# 7) (.f64 Data.c6)) (maIR b (.f64 Data.c5) (v# 7) (.f64 Data.c4)))
      (maIR b (v# 1) (maIR b (.f64 Data.c3) (v# 7) (.f64 Data.c2)) (maIR b (.f64 Data.c1) (v# 7) (.f64 Data.c0))))
  -- [q1, q0, x4, x2, g, p, xh, a, w, x]
  (.let_ "q1" (maIR b (v# 1) (.f64 Data.c12)
      (maIR b (v# 2) (maIR b (.f64 Data.c11) (v# 8) (.f64 Data.c10)) (maIR b (.f64 Data.c9) (v# 8) (.f64 Data.c8))))
  -- [q, q1, q0, x4, x2, g, p, xh, a, w, x]
  (.let_ "q" (maIR b (.mul64 (v# 2) (v# 2)) (v# 0) (v# 1))
    (.add64 (v# 6) (maIR b (.mul64 (v# 4) (v# 10)) (v# 0)
      (.mul64 (.add64 (v# 10) (v# 7)) (v# 5)))))))))))

theorem nearIR_eval (b : Bool) (pool : Nat → Binary32) (a : BitVec 64) (x : Binary64) :
    (nearIR b).evalP pool (.cons a (.cons (bits64 x) (.cons x .nil))) = nearF b x := by
  cases b <;> rfl

/-! ## The roundings -/

/-- The real that `nearS` stands for. -/
noncomputable def nearI (x xh xl : ℝ) : ℝ :=
  x * x * x * (x * x * (x * x) * (x * x * (x * x)) *
      (x * x * (x * x) * val (d64 Data.c12) + (x * x * (val (d64 Data.c11) * x + val (d64 Data.c10)) +
        (val (d64 Data.c9) * x + val (d64 Data.c8)))) +
      (x * x * (x * x) * (x * x * (val (d64 Data.c7) * x + val (d64 Data.c6)) +
        (val (d64 Data.c5) * x + val (d64 Data.c4))) +
      (x * x * (val (d64 Data.c3) * x + val (d64 Data.c2)) + (val (d64 Data.c1) * x + val (d64 Data.c0))))) +
    (x + xh) * (val (d64 wNH) * xl)

private def ops (b : Bool) : List SL.Op := if b then Data.opsF else Data.opsN

private theorem run_eq (b : Bool) (x xh xl : Binary64) :
    (SL.run (ops b) [xl, xh, x]).getD 0 (SL.word 0) = nearS b x xh xl := by
  cases b <;> rfl

private theorem irun_eq (b : Bool) (x xh xl : Binary64) (X Xh Xl : ℝ) :
    (SL.irun (ops b) [xl, xh, x] [Xl, Xh, X]).getD 0 0 = nearI X Xh Xl := by
  cases b <;> rfl

/-- `ρ = |x|` in `[2^-64, 1/16]`. -/
private def cfg : SL.Cfg := ⟨2 ^ 252, 64⟩

private def avs : List SL.AV := [⟨2 ^ 231, 0, 0, 1, 1074⟩, ⟨2 ^ 256, 0, 0, 1, 1074⟩, ⟨2 ^ 256, 0, 0, 1, 1074⟩]

/-- `0.16·2^-53`. -/
private def errN : Nat := 16 * 2 ^ 203 / 100

private theorem chk_ok (b : Bool) : SL.chk cfg (ops b) avs 0 2 (2 ^ 251) 0 errN = true := by
  cases b <;> decide +kernel

/-- **The low part**: within `0.16·2^-53·x²`. -/
theorem nearS_spec (b : Bool) {x xh xl : Binary64} (fx : Fin64 x) (fh : Fin64 xh) (fl : Fin64 xl)
    (h1 : 1 / 2 ^ 64 ≤ |val x|) (h2 : |val x| ≤ 1 / 16) (hh : |val xh| ≤ |val x|)
    (hl : |val xl| ≤ 1 / 2 ^ 25 * |val x|) :
    Fin64 (nearS b x xh xl) ∧ |nearI (val x) (val xh) (val xl)| ≤ 1 / 32 * val x ^ 2 ∧
      |val (nearS b x xh xl) - nearI (val x) (val xh) (val xl)| ≤ 16 / 100 / 2 ^ 53 * val x ^ 2 := by
  have h0 := abs_nonneg (val x)
  have ok : cfg.Ok |val x| := by
    refine ⟨h0, h2.trans (by norm_num), ?_, .inr ?_⟩
    · rw [SL.S_eq]; unfold cfg
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine this.trans ?_; push_cast; norm_num
    · unfold cfg
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 64)
      refine le_trans ?_ this; norm_num
  have g : SL.Goods |val x| avs [xl, xh, x] [val xl, val xh, val x] := by
    refine ⟨SL.good_exact fl ?_ ?_ h0 (by norm_num), SL.good_exact fh ?_ ?_ h0 (by norm_num),
      SL.good_exact fx ?_ ?_ h0 (by norm_num), trivial⟩
    · push_cast; rw [pow_one]; refine hl.trans (le_of_eq ?_); norm_num
    · simp
    · push_cast; rw [pow_one]; refine hh.trans (le_of_eq ?_); norm_num
    · simp
    · push_cast; rw [pow_one]; refine le_of_eq ?_; norm_num
    · simp
  obtain ⟨f, m, -, e⟩ := SL.chk_spec ok g (chk_ok b)
  rw [run_eq, irun_eq, sq_abs] at *
  have hx2 := sq_nonneg (val x)
  refine ⟨f, m.trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num) hx2),
    e.trans (mul_le_mul_of_nonneg_right ?_ hx2)⟩
  unfold errN; norm_num

end Mathri.Special.Log1pmx.F64
