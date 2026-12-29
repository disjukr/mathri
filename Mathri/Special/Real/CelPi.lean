/-
The complete integral of the third kind as the integral `cJ` of the arithmetic-geometric mean, for `0 ≤ m < 1`: with
`b = √(1 - m)`,

- `n < 1`: `Π(n) = cJ(1, b, P, 1, 1/P)`, `P = √(1 - n)`;
- `n > 1`: the principal value is `Π(n) = -(m/n)·cJ(1, b, P, 0, 1/P)`, `P = √(1 - m/n)`, as the term of the pole vanishes at `π/2`.
-/
module

public import Mathri.Special.Real.CelInt
public import Mathri.Special.Real.EllP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

variable {n m : ℝ}

private theorem gD_dl (hm : m < 1) (θ : ℝ) : √(gD 1 (√(1 - m)) θ) = dl m θ := by
  unfold gD dl
  rw [Real.sq_sqrt (by linarith only [hm])]
  congr 1
  linear_combination sin_sq_add_cos_sq θ

private theorem cR_pi {k : ℝ} (hk : k < 1) (A θ : ℝ) :
    cR 1 (√(1 - k)) A (√(1 - k))⁻¹ θ = (A * cos θ ^ 2 + sin θ ^ 2) * (1 - k * sin θ ^ 2)⁻¹ := by
  have p : 0 < 1 - k := by linarith only [hk]
  unfold cR
  rw [Real.sq_sqrt p.le, inv_mul_cancel₀ (Real.sqrt_pos.2 p).ne', div_eq_mul_inv,
    show 1 ^ 2 * cos θ ^ 2 + (1 - k) * sin θ ^ 2 = 1 - k * sin θ ^ 2 by linear_combination sin_sq_add_cos_sq θ]
  ring

theorem compPi_lt (hm : m < 1) (hn : n < 1) :
    incP n m (π / 2) = cJ 1 (√(1 - m)) (√(1 - n)) 1 (√(1 - n))⁻¹ := by
  have d : 0 < min 1 (1 - n) := lt_min one_pos (by linarith only [hn])
  rw [incP_reg d fun θ _ => ?_]
  · unfold cJ
    refine integral_congr fun θ _ => ?_
    show piI n m θ = cR _ _ _ _ θ * _
    rw [gD_dl hm, cR_pi hn, one_mul, add_comm (cos θ ^ 2), sin_sq_add_cos_sq, one_mul]
    unfold piI dl; rw [mul_inv]
  · have s1 := sin_sq_le_one θ
    have s0 := sq_nonneg (sin θ)
    rcases le_total 0 n with h | h
    · have := mul_le_mul_of_nonneg_left s1 h
      exact (min_le_right _ _).trans (by linarith only [this])
    · have := mul_nonneg (neg_nonneg.2 h) s0
      exact (min_le_left _ _).trans (by linarith only [this])

theorem compPi_gt (h0 : 0 ≤ m) (hm : m < 1) (hn : 1 < n) :
    incP n m (π / 2) = -(m / n * cJ 1 (√(1 - m)) (√(1 - m / n)) 0 (√(1 - m / n))⁻¹) := by
  have n0 : 0 < n := by linarith only [hn]
  have k1 : m / n < 1 := (div_lt_one n0).2 (by linarith only [hm, hn])
  have q : 0 < (n - 1) * (1 - m / n) := mul_pos (by linarith only [hn]) (by linarith only [k1])
  have h : PVd n m (√((n - 1) * (1 - m / n))) (π / 2) :=
    { m0 := h0, mn := by linarith only [hm, hn], n1 := hn, φ0 := by positivity, φ1 := le_rfl,
      q := by rw [sin_pi_div_two]; linarith only [hm]
      p0 := Real.sqrt_pos.2 q, hp := Real.sq_sqrt q.le
      x := by rw [sin_pi_div_two]; linarith only [hn] }
  have l : pL m (√((n - 1) * (1 - m / n))) (π / 2) = 0 := by
    simp [pL, pU, pV]
  rw [h.incP, l, zero_sub]
  congr 1
  unfold cJ
  rw [← integral_const_mul]
  refine integral_congr fun θ _ => ?_
  show piH n m θ = _ * (cR _ _ _ _ θ * _)
  rw [gD_dl hm, cR_pi k1]
  have s1 := mul_le_mul_of_nonneg_left (sin_sq_le_one θ) (div_nonneg h0 n0.le)
  have y : 1 - m / n * sin θ ^ 2 ≠ 0 := ne_of_gt (by linarith only [s1, k1])
  show ((1 - m / n * sin θ ^ 2) * dl m θ)⁻¹ - (dl m θ)⁻¹ = _
  rw [mul_inv]
  generalize (dl m θ)⁻¹ = D
  generalize m / n = k at y ⊢
  field_simp
  ring

end Mathri.Real
