/-
`(-x/2)·x`, two products, is within one ulp of a value near `-x²/2`, for `|x| ≤ 2^-26`, the subnormal range
included (`halfSq_spec`).
-/
module

public import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

/-- **`(-x/2)·x`** (`0xbfe0…` is `-1/2`) is within one ulp of `R ≈ -x²/2`. -/
theorem halfSq_spec {x : Binary64} {R : ℝ} (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 26)
    (hR : |R + val x ^ 2 / 2| ≤ val x ^ 2 / 2 ^ 56) :
    Fin64 (d64 0xbfe0000000000000 * x * x) ∧ |val (d64 0xbfe0000000000000 * x * x) - R| ≤ ulp R := by
  obtain ⟨fn, vn⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  push_cast at vn
  have h0 := abs_nonneg (val x)
  have hx1 : |val x| ≤ 1 := h.trans (by norm_num)
  have em : |(-1 / 2 : ℝ) * val x| = 1 / 2 * |val x| := by rw [abs_mul]; norm_num
  have f1 : Fin64 (d64 0xbfe0000000000000 * x) := mul_fin fn fx (le_2_1023 (by
    rw [vn, em]; linarith only [hx1, h0]))
  have v1 := mul_val f1
  rw [vn] at v1
  have hx2 := sq_nonneg (val x)
  have m1 : |val (d64 0xbfe0000000000000 * x)| ≤ |val x| := by
    have g : OnGrid |val x| := by
      rcases abs_choice (val x) with k | k <;> rw [k]
      exacts [onGrid_val fx, onGrid_neg (onGrid_val fx)]
    obtain ⟨a1, a2⟩ := abs_le.1 em.le
    rw [v1, abs_le]
    exact ⟨rn_ge (onGrid_neg g) (by linarith only [a1, h0]), rn_le g (by linarith only [a2, h0])⟩
  have hp : |val (d64 0xbfe0000000000000 * x) * val x| ≤ val x ^ 2 := by
    rw [abs_mul, ← sq_abs (val x), sq]; exact mul_le_mul_of_nonneg_right m1 h0
  have hx2' : val x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ h0 hx1
  have f2 : Fin64 (d64 0xbfe0000000000000 * x * x) := mul_fin f1 fx (le_2_1023 (by linarith only [hp, hx2']))
  refine ⟨f2, ?_⟩
  rw [mul_val f2]
  refine faithful ?_
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  by_cases hb : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|
  · have v1' : val (d64 0xbfe0000000000000 * x) = -1 / 2 * val x := by
      rw [v1]
      refine roundAt_of_onGrid ?_
      obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fx
      refine ⟨-m, e - 1, ?_, by rwa [abs_neg], ?_⟩
      · rw [hv, zpow_sub_one₀ (by norm_num)]; push_cast; ring
      · by_contra hc
        have he' : e = -1074 := by omega
        rw [hv, he', abs_mul, abs_of_pos (two_zpow_pos _)] at hb
        have h3 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
        have := mul_lt_mul_of_pos_right h3 (two_zpow_pos (-1074))
        rw [show (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) = 2 ^ (-1021 : ℤ) by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num] at this
        exact absurd hb (not_le.2 this)
    have hu := ulp_ge R
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have k := neg_le_abs R
    rw [v1', show -1 / 2 * val x * val x - R = -(R + val x ^ 2 / 2) by ring, abs_neg]
    linarith only [hR, hu, k, r2, hx2]
  · have hs : val x ^ 2 ≤ 2 ^ (-1076 : ℤ) := by
      rw [← sq_abs, sq]
      refine (mul_le_mul (not_le.1 hb).le (not_le.1 hb).le h0 (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zl (by norm_num)
    have hu := ulp64_ge_min R
    rw [show (-1074 : ℤ) = -1076 + 2 by norm_num, zpow_add₀ (by norm_num)] at hu
    have k := abs_sub (val (d64 0xbfe0000000000000 * x) * val x) R
    have hR' : |R| ≤ val x ^ 2 := by rw [abs_le]; constructor <;> linarith only [r1, r2, hx2]
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at hu
    linarith only [hu, k, hR', hp, hs]

end Mathri.Special.F64
