/-
Single operations of `zeta(s, q)` for magnitudes up to `2^900`: `x·y + z` by an FMA or by two roundings (`ma_rn`), the
residual `x·y - c` for a `c` next to the product (`resid`) and the error of a product of wide range (`prod`).
-/
module

public import Mathri.F64.MulAdd
public import Mathri.Pow.F64.Ops
public import Mathri.F64.TwoSum
import Mathri.Special.F64.TwoProdWide
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`x·y + z`** in at most two roundings. -/
theorem ma_rn (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) {M : ℝ}
    (h1 : |val x * val y| ≤ M) (h2 : |val z| ≤ M) (hM : M ≤ 2 ^ 990) :
    Fin64 (F64.ma b x y z) ∧ |val (F64.ma b x y z) - (val x * val y + val z)| ≤
      1 / 2 ^ 53 * (|val x * val y + val z| + 101 / 100 * |val x * val y|) + 1 / 2 ^ 998 := by
  have M0 := (abs_nonneg _).trans h2
  have s := (abs_add_le (val x * val y) (val z)).trans (add_le_add h1 h2)
  have B : (2 : ℝ) ^ 990 * 4 + 1 ≤ 2 ^ 1000 := by norm_num
  have ne : (1 : ℝ) / 2 ^ 1000 * 4 = 1 / 2 ^ 998 := by norm_num
  have e0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have a0 := abs_nonneg (val x * val y)
  generalize (2 : ℝ) ^ 990 = B1 at *
  cases b
  · have f1 : Fin64 (x * y) := mul_fin fx fy ((show _ ≤ (2 : ℝ) ^ 1000 by linarith only [h1, hM, B, M0]).trans big900)
    have r1 := rerr (val x * val y)
    rw [← mul_val f1] at r1
    have s1 := abs_le_of_sub r1
    have s2 := abs_add_le (val (x * y)) (val z)
    have f : Fin64 (x * y + z) := add_fin f1 fz ((show _ ≤ (2 : ℝ) ^ 1000 by
      linarith only [s1, s2, h1, h2, hM, B, M0, e1]).trans big900)
    have r2 := rerr (val (x * y) + val z)
    rw [← add_val f] at r2
    have t := abs_sub_le (val (x * y + z)) (val (x * y) + val z) (val x * val y + val z)
    rw [show val (x * y) + val z - (val x * val y + val z) = val (x * y) - val x * val y by ring] at t
    have t2 := abs_sub_abs_le_abs_sub (val (x * y) + val z) (val x * val y + val z)
    rw [show val (x * y) + val z - (val x * val y + val z) = val (x * y) - val x * val y by ring] at t2
    refine ⟨f, ?_⟩
    change |val (x * y + z) - _| ≤ _
    rw [← ne]
    linarith only [t, t2, r1, r2, a0, e0]
  · have f : Fin64 (ExecFloat.Binary.fma x y z) := fma_fin fx fy fz ((show _ ≤ (2 : ℝ) ^ 1000 by
      linarith only [s, hM, B, M0]).trans big900)
    have r := rerr (val x * val y + val z)
    rw [← fma_val f] at r
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    rw [← ne]
    linarith only [r, a0, e0]

/-- **A residual**, rounded once. -/
theorem resid (nf : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c)
    (x0 : 1 / 2 ^ 400 ≤ |val x|) (x1 : |val x| ≤ 2 ^ 400) (y0 : 1 / 2 ^ 400 ≤ |val y|) (y1 : |val y| ≤ 2 ^ 400)
    (h : |val x * val y - val c| ≤ 1 / 2 ^ 49 * |val x * val y|) :
    Fin64 (pdTP nf x y c) ∧ |val (pdTP nf x y c) - (val x * val y - val c)| ≤
      1 / 2 ^ 53 * |val x * val y - val c| + 1 / 2 ^ 1000 := by
  cases nf
  · have m : |val x * val y| ≤ 2 ^ 400 * 2 ^ 400 := by
      rw [abs_mul]; exact mul_le_mul x1 y1 (abs_nonneg _) (by norm_num)
    have e : val x * val y + val (-c) = val x * val y - val c := by rw [val_neg fc]; ring
    have f : Fin64 (ExecFloat.Binary.fma x y (-c)) := fma_fin fx fy (neg_fin fc) (by
      rw [e]; exact (h.trans (mul_le_mul_of_nonneg_left m (by positivity))).trans (le_trans (by norm_num) big900))
    have r := rerr (val x * val y + val (-c))
    rw [← fma_val f, e] at r
    exact ⟨f, r⟩
  · have z : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 400 := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have w : (2 : ℝ) ^ 400 ≤ 2 ^ (500 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, v⟩ := dkP_resid fx fy fc (z.trans x0) (x1.trans w) (z.trans y0) (y1.trans w) h
    refine ⟨f, ?_⟩
    change |val (dkP x y c) - _| ≤ _
    rw [v]; exact rerr _

/-- **The error of a product**: exact, for factors in `[2^-900, 2^900]` or a factor `0`. -/
theorem prod (nf : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy0 : (2 : ℝ) ^ (-12 : ℤ) ≤ |val y|)
    (hy1 : |val y| < 2 ^ (65 : ℤ)) (hx : val x = 0 ∨ ((2 : ℝ) ^ (-882 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (900 : ℤ)))
    (hp : |val x * val y| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (x * y) ∧ Fin64 (pdTP nf x y (x * y)) ∧ val (x * y) + val (pdTP nf x y (x * y)) = val x * val y := by
  have z : ∀ {m n : ℤ}, m ≤ n → (2 : ℝ) ^ m ≤ 2 ^ n := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have f : Fin64 (x * y) := mul_fin fx fy (hp.trans (z (by norm_num)))
  refine ⟨f, ?_⟩
  rcases hx with h | ⟨h0, h1⟩
  · have p0 : val (x * y) = 0 := by
      rw [mul_val f, h, zero_mul]; exact roundAt_of_onGrid onGrid_zero
    cases nf
    · have e : val x * val y + val (-(x * y)) = 0 := by rw [val_neg f, p0, h]; ring
      have g : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin f) (by
        rw [e, abs_zero]; exact (two_zpow_pos _).le)
      refine ⟨g, ?_⟩
      change _ + val (ExecFloat.Binary.fma x y (-(x * y))) = _
      rw [fma_val g, e, roundAt_of_onGrid onGrid_zero, p0, h]; ring
    · obtain ⟨-, g, v, -⟩ := dkP_zero fx fy (by rw [h, abs_zero]; exact two_zpow_pos _) hy1 (.inl h)
      exact ⟨g, by change _ + val (dkP x y (x * y)) = _; rw [v, p0, h]; ring⟩
  · have m := mul_le_mul h0 hy0 (two_zpow_pos _).le (abs_nonneg _)
    rw [← abs_mul, ← zpow_add₀ (by norm_num)] at m
    cases nf
    · have g0 : OnGrid (val x * val y + val (-(x * y))) := by
        rw [val_neg f, mul_val f, ← sub_eq_add_neg, ← neg_sub]
        exact onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fy) h0 hy0 (by norm_num))
      have r := rerr (val x * val y)
      rw [← mul_val f] at r
      have g : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin f) (by
        rw [val_neg f, ← sub_eq_add_neg, abs_sub_comm]
        have u : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
        have v : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
        have w : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1000 : ℤ) * 2 ^ 23 := by norm_num
        rw [w]
        linarith only [r, hp, u, v])
      refine ⟨g, ?_⟩
      change _ + val (ExecFloat.Binary.fma x y (-(x * y))) = _
      rw [fma_exact g g0, val_neg f]; ring
    · obtain ⟨-, g, v⟩ := Mathri.F64.dkP_wide fx fy ((z (by norm_num)).trans h0) h1 ((z (by norm_num)).trans hy0)
        (hy1.le.trans (z (by norm_num))) ((z (by norm_num)).trans m) hp
      exact ⟨g, by change _ + val (dkP x y (x * y)) = _; rw [v]; ring⟩

end Mathri.Special.Zeta.F64
