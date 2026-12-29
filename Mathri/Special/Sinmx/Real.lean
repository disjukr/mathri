/-
`sin x - x` over the reals, as `x³·S` with `S` near the polynomials of `Mathri.Special.Sinmx.Data`.
-/
module

public import Mathri.Special.Sinmx.Data
public import Mathri.Special.Sinmx.Spec
import Mathri.Real.SinTaylor
import Mathri.F64.Err
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.Sinmx

open Data

/-- The Taylor polynomial of degree 23. -/
theorem sin_tay (x : ℝ) : |sinmxR x - x ^ 3 * tay (x ^ 2)| ≤ |x| ^ 25 / (Nat.factorial 25 : ℝ) := by
  have h := Mathri.Real.abs_sin_sub_taylor_le x 24
  have e : ∑ i ∈ Finset.range (24 + 1), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) =
      x + x ^ 3 * tay (x ^ 2) := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
    unfold tay
    ring
  rw [e] at h
  unfold sinmxR
  rw [show Real.sin x - x - x ^ 3 * tay (x ^ 2) = Real.sin x - (x + x ^ 3 * tay (x ^ 2)) by ring]
  exact h

/-- `|x|²⁵ = |x|³·(x²)¹¹`. -/
private theorem pow25 (x : ℝ) : |x| ^ 25 = |x| ^ 3 * (x ^ 2) ^ 11 := by
  rw [← sq_abs x]; ring

private theorem fact25 : (Nat.factorial 25 : ℝ) = 15511210043330985984000000 := by
  norm_num [Nat.factorial]

/-- `sin x - x = x³·S`, `S` near the Taylor polynomial. -/
theorem sinmx_S (x : ℝ) :
    ∃ S : ℝ, sinmxR x = x ^ 3 * S ∧ |S - tay (x ^ 2)| ≤ (x ^ 2) ^ 11 / 15511210043330985984000000 := by
  by_cases h0 : x = 0
  · refine ⟨tay (x ^ 2), ?_, by rw [sub_self, abs_zero]; positivity⟩
    unfold sinmxR; rw [h0]; simp
  · refine ⟨sinmxR x / x ^ 3, by field_simp, ?_⟩
    have h3 : 0 < |x| ^ 3 := pow_pos (abs_pos.2 h0) 3
    have := sin_tay x
    rw [pow25, fact25] at this
    rw [show sinmxR x / x ^ 3 - tay (x ^ 2) = (sinmxR x - x ^ 3 * tay (x ^ 2)) / x ^ 3 by field_simp,
      abs_div, abs_pow, div_le_iff₀ h3]
    exact this.trans (le_of_eq (by ring))

theorem sinmx_neg (x : ℝ) : sinmxR (-x) = -sinmxR x := by unfold sinmxR; rw [Real.sin_neg]; ring

/-- Away from `0`, `|sin x - x| ≥ |x| - 1`. -/
theorem sinmx_ge (x : ℝ) : |x| - 1 ≤ |sinmxR x| := by
  have h := abs_sub_abs_le_abs_sub x (Real.sin x)
  rw [abs_sub_comm x] at h
  have := Real.abs_sin_le_one x
  unfold sinmxR; linarith only [h, this]

end Mathri.Special.Sinmx
