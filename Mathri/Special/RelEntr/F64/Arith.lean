/-
The operations of `rel_entr` and `kl_div` with their errors: `a·b - c` for a `c` near `a·b`
(`res_spec`, `res_zero`), and `a·b + c` as one rounding of a real near it (`ma_rn`).
-/
module

public import Mathri.Special.RelEntr.F64.Fn
import Mathri.F64.DekkerS
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem big {v : ℝ} (h : |v| ≤ 2 ^ 1000) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans big900

/-- `res` for factors in the range of Dekker's product. -/
theorem res_spec (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c)
    (hx0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val x|) (hx1 : |val x| ≤ 2 ^ (500 : ℤ))
    (hy0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (500 : ℤ))
    (hc : |val x * val y - val c| ≤ 1 / 2 ^ 49 * |val x * val y|) :
    Fin64 (res b x y c) ∧
      |val (res b x y c) - (val x * val y - val c)| ≤ 1 / 2 ^ 53 * |val x * val y - val c| + 1 / 2 ^ 1000 := by
  cases b
  · obtain ⟨f, v⟩ := dkP_resid fx fy fc hx0 hx1 hy0 hy1 hc
    simp only [res, Bool.false_eq_true, ite_false]
    exact ⟨f, by rw [v]; exact rerr _⟩
  · have h1 : |val x * val y| ≤ 2 ^ 1000 := by
      rw [abs_mul]
      refine (mul_le_mul hx1 hy1 (abs_nonneg _) (two_zpow_pos _).le).trans (le_of_eq ?_)
      rw [← zpow_add₀ (by norm_num), show (500 + 500 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]
    have e : val x * val y + val (-c) = val x * val y - val c := by rw [val_neg fc]; ring
    have f : Fin64 (ExecFloat.Binary.fma x y (-c)) := fma_fin fx fy (neg_fin fc) (big (by
      rw [e]; refine hc.trans (le_trans ?_ h1)
      linarith only [abs_nonneg (val x * val y)]))
    simp only [res, ite_true]
    refine ⟨f, ?_⟩
    rw [fma_val f, e]; exact rerr _

private theorem z0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x = 0 ∨ val y = 0) :
    Fin64 (x * y) ∧ val (x * y) = 0 := by
  have e : val x * val y = 0 := mul_eq_zero.2 h
  obtain ⟨f, v⟩ := mul_ok fx fy (by rw [e]; norm_num)
  exact ⟨f, by rw [v, e, roundAt_of_onGrid onGrid_zero]⟩

private theorem zs {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : val x = 0) (hy : val y = 0) :
    (Fin64 (x - y) ∧ val (x - y) = 0) ∧ Fin64 (x + y) ∧ val (x + y) = 0 := by
  have e : val x - val y = 0 := by rw [hx, hy, sub_zero]
  have e' : val x + val y = 0 := by rw [hx, hy, add_zero]
  exact ⟨by have := sub_ex fx fy (by rw [e]; exact onGrid_zero) (by rw [e]; norm_num); rwa [e] at this,
    by have := add_ex fx fy (by rw [e']; exact onGrid_zero) (by rw [e']; norm_num); rwa [e'] at this⟩

/-- `res` for a zero factor. -/
theorem res_zero (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c) (hx : val x = 0)
    (hc : val c = 0) (hy0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (res b x y c) ∧ val (res b x y c) = 0 := by
  cases b
  · obtain ⟨-, K, E, -, fh, vh, -, -, -, hK, -, hE⟩ := dkH_halves fy hy0 hy1
    have hh : |val (dkH y)| ≤ 2 ^ (501 : ℤ) := by
      have h1 : |(K : ℝ)| ≤ 2 ^ (26 : ℤ) := by rw [← Int.cast_abs]; exact_mod_cast hK
      have h2 : (2 : ℝ) ^ (E + 27) ≤ 2 ^ (475 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [vh, abs_mul, abs_of_pos (two_zpow_pos _)]
      refine (mul_le_mul h1 h2 (two_zpow_pos _).le (two_zpow_pos _).le).trans (le_of_eq ?_)
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have fl : Fin64 (y - dkH y) := sub_fin fy fh (by
      have h1 := abs_sub (val y) (val (dkH y))
      have h2 : (2 : ℝ) ^ (500 : ℤ) ≤ 2 ^ (501 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (502 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h4 : (2 : ℝ) ^ (502 : ℤ) = 2 * 2 ^ (501 : ℤ) := by
        rw [show (502 : ℤ) = 1 + 501 by norm_num, zpow_add₀ (by norm_num), zpow_one]
      linarith only [h1, h2, h3, h4, hh, hy1])
    obtain ⟨fH, vH⟩ := dkH_of_zero fx hx
    obtain ⟨⟨fL, vL⟩, -⟩ := zs fx fH hx vH
    obtain ⟨f1, v1⟩ := z0 fH fh (.inl vH)
    obtain ⟨⟨f2, v2⟩, -⟩ := zs f1 fc v1 hc
    obtain ⟨f3, v3⟩ := z0 fH fl (.inl vH)
    obtain ⟨f4, v4⟩ := z0 fL fh (.inl vL)
    obtain ⟨-, f5, v5⟩ := zs f3 f4 v3 v4
    obtain ⟨-, f6, v6⟩ := zs f2 f5 v2 v5
    obtain ⟨f7, v7⟩ := z0 fL fl (.inl vL)
    obtain ⟨-, f8, v8⟩ := zs f6 f7 v6 v7
    simp only [res, Bool.false_eq_true, ite_false]
    exact ⟨f8, v8⟩
  · have e : val x * val y + val (-c) = 0 := by rw [val_neg fc, hx, hc]; ring
    have f : Fin64 (ExecFloat.Binary.fma x y (-c)) := fma_fin fx fy (neg_fin fc) (by rw [e, abs_zero]; exact (two_zpow_pos _).le)
    simp only [res, ite_true]
    exact ⟨f, by rw [fma_val f, e, roundAt_of_onGrid onGrid_zero]⟩

/-- `ma` rounds once a real near `a·b + c`. -/
theorem ma_rn (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c)
    (hp : |val x * val y| ≤ 2 ^ 998) (hc : |val c| ≤ 2 ^ 998) :
    Fin64 (ma b x y c) ∧ ∃ z, val (ma b x y c) = Model.roundAt fmt z ∧
      |z - (val x * val y + val c)| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 := by
  have e2 : (2 : ℝ) ^ 1000 = 4 * 2 ^ 998 := by rw [show 1000 = 998 + 2 from rfl, pow_add]; ring
  have p2 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have p3 : (1 : ℝ) ≤ 2 ^ 998 := one_le_pow₀ (by norm_num)
  have p4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have n0 := abs_nonneg (val x * val y)
  cases b
  · obtain ⟨f1, -, e1⟩ := op_mul fx fy (by linarith only [hp, e2, p3])
    have a1 := abs_sub_abs_le_abs_sub (val (x * y)) (val x * val y)
    have a2 := abs_add_le (val (x * y)) (val c)
    obtain ⟨f2, v2, -⟩ := op_add f1 fc (by linarith only [a1, a2, e1, hp, hc, e2, p3, p4, n0])
    refine ⟨f2, _, v2, ?_⟩
    rw [add_sub_add_right_eq_sub]; exact e1
  · have f : Fin64 (ExecFloat.Binary.fma x y c) := fma_fin fx fy fc (big (by
      have := abs_add_le (val x * val y) (val c); linarith only [this, hp, hc, e2, p3]))
    refine ⟨f, _, fma_val f, ?_⟩
    rw [sub_self, abs_zero]; positivity

/-- `ma` within three roundings of the product and one of the sum. -/
theorem ma_err (b : Bool) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c)
    (hp : |val x * val y| ≤ 2 ^ 998) (hc : |val c| ≤ 2 ^ 998) :
    Fin64 (ma b x y c) ∧ |val (ma b x y c) - (val x * val y + val c)| ≤
      1 / 2 ^ 53 * (3 * |val x * val y| + |val c|) + 3 / 2 ^ 1000 := by
  obtain ⟨f, z, v, e⟩ := ma_rn b fx fy fc hp hc
  refine ⟨f, ?_⟩
  have r := rerr z
  rw [← v] at r
  have a1 := abs_sub_le (val (ma b x y c)) z (val x * val y + val c)
  have a2 := abs_sub_abs_le_abs_sub z (val x * val y + val c)
  have a3 := abs_add_le (val x * val y) (val c)
  have p2 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  linarith only [r, e, a1, a2, a3, p2, abs_nonneg (val x * val y)]

end Mathri.Special.RelEntr.F64
