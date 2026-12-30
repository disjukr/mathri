/-
What an error of `T_4` or `T_5` leaves in `T_0`, for the largest ratios: the product of the first four factors is at most .158, of the first five .0725.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

/-- A ratio below its bound. -/
theorem ratio_sub {r R : ℝ} (h0 : 0 < r) (h : r ≤ R) : ∃ s, 0 ≤ s ∧ r = R / (1 + s) :=
  ⟨R / r - 1, by rw [sub_nonneg, one_le_div h0]; exact h, by have : R ≠ 0 := (h0.trans_le h).ne'
                                                             field_simp; ring⟩

/-- The first ratio at its bound is the worst. -/
theorem ratio_top {r R A C p q : ℝ} (r0 : 0 ≤ r) (h : r ≤ R) (R0 : 0 < R) (C0 : 0 ≤ C) (hq : 0 ≤ q) (H : R * A ≤ C * (q * (q + R * p))) :
    r * A ≤ C * (q * (q + r * p)) := by
  have h1 : r / R ≤ 1 := (div_le_one R0).2 h
  have h2 : 0 ≤ r / R := div_nonneg r0 R0.le
  have a := mul_le_mul_of_nonneg_left H h2
  have b := mul_le_mul_of_nonneg_right h1 (mul_nonneg C0 (mul_nonneg hq hq))
  rw [show r / R * (R * A) = r * A by field_simp, show r / R * (C * (q * (q + R * p))) = r / R * (C * (q * q)) + C * (q * (r * p)) by field_simp] at a
  linarith

/-- Four factors. -/
theorem prod4 {r0 r1 r2 r3 t : ℝ} (h0 : 0 ≤ r0) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (k0 : r0 ≤ 31 / 3) (k1 : r1 ≤ 4) (k2 : r2 ≤ 87 / 35) (k3 : r3 ≤ 16 / 9)
    (ht : 1 ≤ t) : r0 * (r1 * r2 * r3 * t) ≤ 158 / 1000 * ((t + r3 + r2 * t + r1 * (t + r3)) * (t + r3 + r2 * t + r1 * (t + r3) + r0 * (t + r3 + r2 * t))) := by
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
theorem prod5 {r0 r1 r2 r3 r4 t : ℝ} (h0 : 0 ≤ r0) (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (h4 : 0 < r4) (k0 : r0 ≤ 31 / 3) (k1 : r1 ≤ 4) (k2 : r2 ≤ 87 / 35)
    (k3 : r3 ≤ 16 / 9) (k4 : r4 ≤ 15 / 11) (ht : 1 ≤ t) : r0 * (r1 * r2 * r3 * r4 * t) ≤
      725 / 10000 * ((t + r4 + r3 * t + r2 * (t + r4) + r1 * (t + r4 + r3 * t)) *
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
