/-
The value of `Mathri.Special.Rgamma.F64.P2.Any.anyFn` for tiny `x`: `x` itself (`small_near`).
-/
module

public import Mathri.Special.Rgamma.Real
public import Mathri.F64.EFT
import Mathri.Real.GammaBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F64.P2.Any

open Mathri.F64 Mathri.Special.Rgamma

/-- `1/Γ(x)` below `2^-60` is within an ulp of `x`. -/
theorem small_near {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 60) : |v - rgammaR v| ≤ ulp (rgammaR v) := by
  by_cases h0 : v = 0
  · subst h0
    have e : rgammaR 0 = 0 := by simpa using rgammaR_pole 0
    rw [e, sub_zero, abs_zero]
    have := ulp_ge (0 : ℝ)
    simpa using this
  have av : 0 < |v| := abs_pos.2 h0
  have vq : |v| ≤ 1 / 4 := hv.trans (by norm_num)
  set g := Real.Gamma (1 + v) with hg
  have hb : |g - 1| ≤ 2 * |v| ∧ 1 / 2 ≤ g ∧ g ≤ 3 / 2 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [abs_of_neg h] at vq ⊢
      obtain ⟨a, b⟩ := Mathri.Real.gamma_one_add_neg h (by linarith only [vq])
      rw [← hg] at a b
      exact ⟨by rw [abs_of_pos (by linarith only [a])]; linarith only [b], by linarith only [a],
        by linarith only [b, vq]⟩
    · rw [abs_of_pos h] at vq ⊢
      obtain ⟨a, b⟩ := Mathri.Real.gamma_one_add_pos h vq
      rw [← hg] at a b
      exact ⟨by rw [abs_of_neg (by linarith only [b])]; linarith only [a], by linarith only [a, vq],
        by linarith only [b]⟩
  obtain ⟨h1, h2, h3⟩ := hb
  have gp : 0 < g := by linarith only [h2]
  have e : rgammaR v = v / g := by
    unfold rgammaR
    rw [hg, add_comm, Real.Gamma_add_one h0]
    have : Real.Gamma v ≠ 0 := by
      refine Real.Gamma_ne_zero fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with k | k
      · exact h0 (by rw [hn, k]; simp)
      · have : (1 : ℝ) ≤ n := by exact_mod_cast k
        rw [hn, abs_neg, Nat.abs_cast] at vq; linarith only [this, vq]
    field_simp
  have vl : 2 / 3 * |v| ≤ |rgammaR v| := by
    rw [e, abs_div, abs_of_pos gp, le_div_iff₀ gp]
    have := mul_le_mul_of_nonneg_left h3 av.le
    linarith only [this]
  have d : |v - rgammaR v| ≤ 4 * |v| * |v| := by
    have e' : v - rgammaR v = v * (g - 1) / g := by rw [e]; field_simp
    rw [e', abs_div, abs_mul, abs_of_pos gp, div_le_iff₀ gp]
    have m1 := mul_le_mul_of_nonneg_left h1 av.le
    have m2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * |v| * |v| by positivity)
    linarith only [m1, m2]
  have u1 := ulp_ge (rgammaR v)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have m3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4 * |v| by positivity)
  have n : (4 : ℝ) * |v| * (1 / 2 ^ 60) ≤ 1 / 2 ^ 53 * (2 / 3 * |v|) := by
    norm_num; linarith only [av]
  have m4 := mul_le_mul_of_nonneg_left vl (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  linarith only [d, u1, m3, n, m4]

end Mathri.Special.Rgamma.F64.P2.Any
