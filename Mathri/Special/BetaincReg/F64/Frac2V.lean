/-
What an error of `T_4` or `T_5` leaves in `T_0`, for the ratios with `x ≤ 1/2`: the product of the first four factors is at most .129, of the first five .0535.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathri.Special.BetaincReg.F64.Frac2W
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

/-- Four factors. -/
theorem prod4' {r0 r1 r2 r3 t : ℝ} (h0 : 0 ≤ r0) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (k0 : r0 ≤ 66 / 7) (k1 : r1 ≤ 22 / 7) (k2 : r2 ≤ 33 / 17) (k3 : r3 ≤ 24 / 17)
    (ht : 1 ≤ t) : r0 * (r1 * r2 * r3 * t) ≤ 129 / 1000 * ((t + r3 + r2 * t + r1 * (t + r3)) * (t + r3 + r2 * t + r1 * (t + r3) + r0 * (t + r3 + r2 * t))) := by
  refine ratio_top h0 k0 (by norm_num) (by norm_num) (by positivity) ?_
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ t = 1 + u := ⟨t - 1, by linarith, by ring⟩
  obtain ⟨s1, z1, rfl⟩ := ratio_sub h1 k1
  obtain ⟨s2, z2, rfl⟩ := ratio_sub h2 k2
  obtain ⟨s3, z3, rfl⟩ := ratio_sub h3 k3
  clear h0 h1 h2 h3 k0 k1 k2 k3 ht
  have a1 : 0 < 1 + s1 := by linarith
  have a2 : 0 < 1 + s2 := by linarith
  have a3 : 0 < 1 + s3 := by linarith
  rw [← sub_nonneg]
  refine le_of_mul_le_mul_left ?_ (pow_pos (mul_pos (mul_pos a1 a2) a3) 2)
  rw [mul_zero]
  field_simp
  ring_nf
  positivity

set_option maxRecDepth 10000 in
/-- Five factors. -/
theorem prod5' {r0 r1 r2 r3 r4 t : ℝ} (h0 : 0 ≤ r0) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4) (k0 : r0 ≤ 66 / 7) (k1 : r1 ≤ 22 / 7) (k2 : r2 ≤ 33 / 17)
    (k3 : r3 ≤ 24 / 17) (k4 : r4 ≤ 10 / 9) (ht : 1 ≤ t) : r0 * (r1 * r2 * r3 * r4 * t) ≤
      535 / 10000 * ((t + r4 + r3 * t + r2 * (t + r4) + r1 * (t + r4 + r3 * t)) *
        (t + r4 + r3 * t + r2 * (t + r4) + r1 * (t + r4 + r3 * t) + r0 * (t + r4 + r3 * t + r2 * (t + r4)))) := by
  refine ratio_top h0 k0 (by norm_num) (by norm_num) (by positivity) ?_
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ t = 1 + u := ⟨t - 1, by linarith, by ring⟩
  obtain ⟨s1, z1, rfl⟩ := ratio_sub h1 k1
  obtain ⟨s2, z2, rfl⟩ := ratio_sub h2 k2
  obtain ⟨s3, z3, rfl⟩ := ratio_sub h3 k3
  obtain ⟨s4, z4, rfl⟩ := ratio_sub h4 k4
  clear h0 h1 h2 h3 h4 k0 k1 k2 k3 k4 ht
  have a1 : 0 < 1 + s1 := by linarith
  have a2 : 0 < 1 + s2 := by linarith
  have a3 : 0 < 1 + s3 := by linarith
  have a4 : 0 < 1 + s4 := by linarith
  rw [← sub_nonneg]
  refine le_of_mul_le_mul_left ?_ (pow_pos (mul_pos (mul_pos (mul_pos a1 a2) a3) a4) 2)
  rw [mul_zero]
  field_simp
  ring_nf
  positivity

end Mathri.Special.BetaincReg.F64
