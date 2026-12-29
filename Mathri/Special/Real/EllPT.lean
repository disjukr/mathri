/-
**`Π(n, φ)` by a part without a pole**, for `0 ≤ m < 1`, `0 ≤ φ < π/2`, with `X` of `Mathri.Special.Real.EllPHalf`:

- `Π(n, φ) = F(φ) + X(n, φ)` for `n < 1` (`incP_F`);
- `Π(n, φ) = T - X(m/n, φ)` for `n ≠ 0`, `m/n < 1`, before the pole (`incP_T`): `T = A(-(n - 1)(1 - m/n), sin φ/(Δ cos φ))`,
  `A(K, t) = ∫₀^t du/(1 + K u²)`;
- the same past the pole, with the logarithm `pL` of `Mathri.Special.Real.EllP` for `T` (`incP_L`).
-/
module

public import Mathri.Special.Real.EllP
public import Mathri.Special.Real.EllPHalf
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {n N m φ : ℝ}

/-- `sin φ/(Δ cos φ)`. -/
noncomputable def tT (m θ : ℝ) : ℝ := sin θ / (dl m θ * cos θ)

private theorem split_piI {k : ℝ} {θ : ℝ} (hk : 1 - k * sin θ ^ 2 ≠ 0) :
    piI k m θ = (√(1 - m * sin θ ^ 2))⁻¹ + k * sin θ ^ 2 * ((1 - k * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ := by
  unfold piI
  rw [mul_inv]
  generalize (√(1 - m * sin θ ^ 2))⁻¹ = D
  generalize k * sin θ ^ 2 = x at *
  field_simp; ring

/-- The characteristic below the pole. -/
private theorem below (h : Ang m φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) :
    min 1 (1 - n * sin φ ^ 2) ≤ 1 - n * sin θ ^ 2 := by
  have a := (sin_le_of h0 h1 h.p1).2
  rcases le_total 0 n with k | k
  · have := mul_le_mul_of_nonneg_left a k; exact (min_le_right _ _).trans (by linarith only [this])
  · have := mul_nonneg (neg_nonneg.2 k) (sq_nonneg (sin θ)); exact (min_le_left _ _).trans (by linarith only [this])

/-- **Without a pole: `F` and `X`.** -/
theorem incP_F (hN : N < 1) (h : Ang m φ) : incP N m φ = incF m φ + incX N m φ := by
  have b : N * sin φ ^ 2 < 1 := by
    have a := sin_sq_le_one φ
    rcases le_total 0 N with k | k
    · have := mul_le_mul_of_nonneg_left a k; linarith only [this, hN]
    · have := mul_nonneg (neg_nonneg.2 k) (sq_nonneg (sin φ)); linarith only [this]
  have δ : 0 < min 1 (1 - N * sin φ ^ 2) := lt_min one_pos (by linarith only [b])
  rw [incP_reg δ fun θ ht => by rw [uIcc_of_le h.p0] at ht; exact below h ht.1 ht.2]
  unfold incF incX
  rw [← integral_add (incF_integrable h) (incX_integrable hN h)]
  refine integral_congr fun θ ht => ?_
  rw [uIcc_of_le h.p0] at ht
  exact split_piI (ne_of_gt (δ.trans_le (below h ht.1 ht.2)))

private theorem tT_deriv (h : Ang m φ) (c : 0 < cos φ) :
    HasDerivAt (tT m) ((1 - m * (sin φ ^ 2) ^ 2) / (dl m φ * (dl m φ * cos φ) ^ 2)) φ := by
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 h.d
  have hD : dl m φ ^ 2 = 1 - m * sin φ ^ 2 := Real.sq_sqrt h.d.le
  have dD : HasDerivAt (dl m) (-(m * sin φ * cos φ) / dl m φ) φ := by
    refine ((((hasDerivAt_sin φ).pow 2).const_mul m).const_sub 1 |>.sqrt h.d.ne').congr_deriv ?_
    have := D0.ne'
    simp only [Pi.pow_apply]
    unfold dl at this ⊢
    push_cast; field_simp
  refine ((hasDerivAt_sin φ).div (dD.mul (hasDerivAt_cos φ)) (mul_pos D0 c).ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize dl m φ = D at *
  have e : cos φ * (D * cos φ) - sin φ * (-(m * sin φ * cos φ) / D * cos φ + D * -sin φ) = (1 - m * (sin φ ^ 2) ^ 2) / D := by
    rw [eq_div_iff D0.ne']
    have : -(m * sin φ * cos φ) / D * cos φ * D = -(m * sin φ * cos φ ^ 2) := by field_simp
    linear_combination (-sin φ) * this + (cos φ ^ 2 + sin φ ^ 2) * hD + (1 - m * sin φ ^ 2) * sin_sq_add_cos_sq φ +
      m * sin φ ^ 2 * cos_sq' φ
  rw [e, div_div]

/-- `1 + K t²` of `T`. -/
theorem tT_k (hn : n ≠ 0) (h : Ang m φ) (c : 0 < cos φ) :
    1 + -((n - 1) * (1 - m / n)) * tT m φ ^ 2 = (1 - n * sin φ ^ 2) * (1 - m / n * sin φ ^ 2) / (dl m φ * cos φ) ^ 2 := by
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 h.d
  have hD : dl m φ ^ 2 = 1 - m * sin φ ^ 2 := Real.sq_sqrt h.d.le
  unfold tT
  rw [div_pow, eq_div_iff (by positivity)]
  have : sin φ ^ 2 / (dl m φ * cos φ) ^ 2 * (dl m φ * cos φ) ^ 2 = sin φ ^ 2 := div_mul_cancel₀ _ (by positivity)
  rw [add_mul, mul_assoc, this, mul_pow, hD, cos_sq']
  field_simp; ring

/-- **The part of the pole and `X`**, before the pole. -/
theorem incP_T (hn : n ≠ 0) (hN : m / n < 1) (hb : n * sin φ ^ 2 < 1) (h : Ang m φ) (c : 0 < cos φ) :
    incP n m φ = kA (-((n - 1) * (1 - m / n))) (tT m φ) - incX (m / n) m φ := by
  have δ : 0 < min 1 (1 - n * sin φ ^ 2) := lt_min one_pos (by linarith only [hb])
  have cθ : ∀ θ, 0 ≤ θ → θ ≤ φ → 0 < cos θ := fun θ h0 h1 =>
    c.trans_le (cos_le_cos_of_nonneg_of_le_pi h0 (by linarith only [h.p1, pi_pos]) h1)
  have yp : ∀ θ, 0 < 1 - m / n * sin θ ^ 2 := fun θ => by
    have a := sin_sq_le_one θ
    rcases le_total 0 (m / n) with k | k
    · have := mul_le_mul_of_nonneg_left a k; linarith only [this, hN]
    · have := mul_nonneg (neg_nonneg.2 k) (sq_nonneg (sin θ)); linarith only [this]
  have xp : ∀ θ, 0 ≤ θ → θ ≤ φ → 0 < 1 - n * sin θ ^ 2 := fun θ h0 h1 => δ.trans_le (below h h0 h1)
  have kp : ∀ θ, 0 ≤ θ → θ ≤ φ → 0 < 1 + -((n - 1) * (1 - m / n)) * tT m θ ^ 2 := fun θ h0 h1 => by
    rw [tT_k hn (h.sub h0 h1) (cθ θ h0 h1)]
    exact div_pos (mul_pos (xp θ h0 h1) (yp θ)) (by have := cθ θ h0 h1; have := Real.sqrt_pos.2 (h.sub h0 h1).d; unfold dl; positivity)
  have t0 : ∀ θ, 0 ≤ θ → θ ≤ φ → 0 ≤ tT m θ := fun θ h0 h1 =>
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, h.p1, pi_pos])) (mul_nonneg (Real.sqrt_nonneg _) (cθ θ h0 h1).le)
  have ii : IntervalIntegrable (piI n m) MeasureTheory.volume 0 φ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h.p0]
    exact ContinuousOn.inv₀ (by fun_prop) fun θ ht => (mul_pos (xp θ ht.1 ht.2) (Real.sqrt_pos.2 (h.sub ht.1 ht.2).d)).ne'
  rw [incP_reg δ fun θ ht => by rw [uIcc_of_le h.p0] at ht; exact below h ht.1 ht.2]
  have ix := incX_integrable hN h
  have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := φ) (f := fun θ => kA (-((n - 1) * (1 - m / n))) (tT m θ))
    (f' := fun θ => piI n m θ + m / n * sin θ ^ 2 * ((1 - m / n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) (fun θ ht => by
      rw [uIcc_of_le h.p0] at ht
      have a := h.sub ht.1 ht.2
      have cc := cθ θ ht.1 ht.2
      refine ((kA_deriv (kp θ ht.1 ht.2) (t0 θ ht.1 ht.2)).comp θ (tT_deriv a cc)).congr_deriv ?_
      have D0 : 0 < dl m θ := Real.sqrt_pos.2 a.d
      have X0 := (xp θ ht.1 ht.2).ne'
      have Y0 := (yp θ).ne'
      rw [tT_k hn a cc]
      have k : 1 - m * (sin θ ^ 2) ^ 2 = (1 - n * sin θ ^ 2) + (1 - m / n * sin θ ^ 2) - (1 - n * sin θ ^ 2) * (1 - m / n * sin θ ^ 2) := by
        field_simp; ring
      rw [k]
      unfold piI
      change _ = ((1 - n * sin θ ^ 2) * dl m θ)⁻¹ + m / n * sin θ ^ 2 * ((1 - m / n * sin θ ^ 2) * dl m θ)⁻¹
      rw [show m / n * sin θ ^ 2 = 1 - (1 - m / n * sin θ ^ 2) by ring]
      rw [show 1 - (1 - (1 - m / n * sin θ ^ 2)) = 1 - m / n * sin θ ^ 2 by ring]
      generalize 1 - n * sin θ ^ 2 = X at *
      generalize 1 - m / n * sin θ ^ 2 = Y at *
      have := cc.ne'
      have := D0.ne'
      field_simp
      ring) (ii.add ix)
  rw [integral_add ii ix] at key
  have z : kA (-((n - 1) * (1 - m / n))) (tT m 0) = 0 := by simp [tT, kA]
  rw [z] at key
  unfold incX
  linarith only [key]

/-- **The same past the pole.** -/
theorem incP_L {p : ℝ} (h : PVd n m p φ) : incP n m φ = pL m p φ - incX (m / n) m φ := by
  rw [h.incP]
  congr 1
  refine integral_congr fun θ _ => ?_
  have a : m / n < 1 := (div_lt_one (by linarith only [h.n1])).2 h.mn
  have b := mul_le_mul_of_nonneg_left (sin_sq_le_one θ) (div_nonneg h.m0 (by linarith only [h.n1] : 0 ≤ n))
  have e := split_piI (m := m) (k := m / n) (θ := θ) (ne_of_gt (by linarith only [a, b]))
  show piI (m / n) m θ - (dl m θ)⁻¹ = _
  rw [e]; unfold dl; ring

end Mathri.Real
