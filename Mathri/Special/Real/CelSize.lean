/-
Sizes of the complete integral of the third kind and of its parts, by `Mathri.Real.cJ`.
-/
module

public import Mathri.Special.Real.CelEnd
public import Mathri.Special.Real.CelRun
public import Mathri.Special.Real.EllP
import Mathri.Special.Real.CelPi
import Mathri.Special.Real.CelFar
import Mathri.Special.Real.EllPErr
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open intervalIntegral (integral_const_mul integral_congr)

theorem cJ_mul (a b P A W c : ℝ) : cJ a b P (c * A) (c * W) = c * cJ a b P A W := by
  unfold cJ
  rw [← integral_const_mul]
  refine integral_congr fun θ _ => ?_
  unfold cR
  ring

/-- The first state is the integral times `P²`. -/
theorem cS0_J (far : Bool) {b P : ℝ} (P0 : 0 < P) : (cS0 far b P).J = P ^ 2 * cJ 1 b P (if far then 0 else 1) P⁻¹ := by
  rw [← cJ_mul]
  have e : P ^ 2 * P⁻¹ = P := by field_simp
  unfold CS.J cS0
  rw [e]
  cases far <;> simp

variable {m n : ℝ}

/-- `(Real.pi/2)/√(1-n) ≤ Π ≤ (Real.pi/2)/(√(1-n) √(1-m))`. -/
theorem compPi_size (h0 : 0 ≤ m) (hm : m < 1) (hn : n < 1) :
    Real.pi / 2 / √(1 - n) ≤ incP n m (Real.pi / 2) ∧ incP n m (Real.pi / 2) ≤ Real.pi / 2 / √(1 - n) / √(1 - m) := by
  have b0 : 0 < √(1 - m) := Real.sqrt_pos.2 (by linarith only [hm])
  have P0 : 0 < √(1 - n) := Real.sqrt_pos.2 (by linarith only [hn])
  have b1 : √(1 - m) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [h0])
  rw [compPi_lt hm hn]
  obtain ⟨l, u⟩ := cJ_bounds b0 b1 P0 zero_le_one (inv_nonneg.2 P0.le)
  have e : (1 * 1 + (√(1 - n))⁻¹) / (1 + √(1 - n)) = 1 / √(1 - n) := by field_simp; ring
  rw [e] at l u
  constructor
  · refine le_of_eq_of_le ?_ l; ring
  · refine le_of_le_of_eq u ?_; ring

/-- The integral without its first weight. -/
theorem cJ0_size {b P : ℝ} (b0 : 0 < b) (b1 : b ≤ 1) (P0 : 0 < P) :
    Real.pi / 2 / (P * (1 + P)) ≤ cJ 1 b P 0 P⁻¹ ∧ cJ 1 b P 0 P⁻¹ ≤ Real.pi / 2 / (P * (1 + P)) / b := by
  obtain ⟨l, u⟩ := cJ_bounds b0 b1 P0 le_rfl (inv_nonneg.2 P0.le)
  have e : (0 * 1 + P⁻¹) / (1 + P) = 1 / (P * (1 + P)) := by field_simp; ring
  rw [e] at l u
  constructor
  · refine le_of_eq_of_le ?_ l; ring
  · refine le_of_le_of_eq u ?_; ring

/-- The second part of `Π` is not larger than `Π`. -/
theorem compPi_part (h0 : 0 ≤ m) (hm : m < 1) (hn : n < 1) (nz : n ≠ 0) (hN : m / n < 1) (hnm : m ≤ n ^ 2) :
    |m / n * cJ 1 (√(1 - m)) (√(1 - m / n)) 0 (√(1 - m / n))⁻¹| ≤ incP n m (Real.pi / 2) := by
  rw [← incX_cJ hN hm]
  refine parts_X ⟨h0, hm.le, by positivity, le_rfl, ?_⟩ ?_ nz hN hnm
  · rw [Real.sin_pi_div_two]; linarith only [hm]
  · rw [Real.sin_pi_div_two]; linarith only [hn]

end Mathri.Real
