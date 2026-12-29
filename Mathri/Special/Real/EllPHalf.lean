/-
**The halving of the third kind.** What `Π(N, φ)` has beyond `F(φ)`,

    X(N, φ) = ∫₀^φ N sin²θ/((1 - N sin²θ)√(1 - m sin²θ)) dθ        (`incX N m φ`),

goes with the angle `h` of `Mathri.Special.Real.EllInc` as

    X(N, φ) = 2·X(N, h) + 2N·A(N(1 - N)(N - m), t),   t = sin³φ/((P + cos φ)(P + Δ)(P + 1)),   P = √(1 - N sin²φ),

`A(K, t) = ∫₀^t du/(1 + K u²)` (`kA`), an arc tangent or its hyperbolic counterpart by the sign of `K` (`incX_half`). This is
Carlson's duplication of `R_J`, by the derivatives of both sides.
-/
module

public import Mathri.Special.Real.EllInc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

/-- `X(N, φ)` of the parameter `m`: `Π(N, φ) - F(φ)`. -/
noncomputable def incX (N m φ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹

/-- `∫₀^t du/(1 + K u²)`. -/
noncomputable def kA (K t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, (1 + K * u ^ 2)⁻¹

/-- `(P + cos θ)(P + Δ)(P + 1)`. -/
noncomputable def dX (N m θ : ℝ) : ℝ :=
  (√(1 - N * sin θ ^ 2) + cos θ) * (√(1 - N * sin θ ^ 2) + √(1 - m * sin θ ^ 2)) * (√(1 - N * sin θ ^ 2) + 1)

/-- The argument of `A` in the halving. -/
noncomputable def tX (N m θ : ℝ) : ℝ := sin θ ^ 3 / dX N m θ

variable {N m φ K t : ℝ}

theorem kA_pos (h : 0 < 1 + K * t ^ 2) {u : ℝ} (hu : u ∈ Icc 0 t) : 0 < 1 + K * u ^ 2 := by
  have a := pow_le_pow_left₀ hu.1 hu.2 2
  rcases le_total 0 K with k | k
  · have := mul_nonneg k (sq_nonneg u); linarith only [this]
  · have := mul_le_mul_of_nonpos_left a k; linarith only [this, h]

theorem kA_deriv (h : 0 < 1 + K * t ^ 2) (t0 : 0 ≤ t) : HasDerivAt (kA K) (1 + K * t ^ 2)⁻¹ t := by
  have c : Continuous fun u : ℝ => 1 + K * u ^ 2 := by fun_prop
  refine integral_hasDerivAt_right ?_ ?_ (c.continuousAt.inv₀ h.ne')
  · refine ContinuousOn.intervalIntegrable (c.continuousOn.inv₀ fun u hu => ?_)
    rw [uIcc_of_le t0] at hu
    exact (kA_pos h hu).ne'
  · exact ContinuousAt.stronglyMeasurableAtFilter (s := {u | 0 < 1 + K * u ^ 2}) (isOpen_lt continuous_const c)
      (fun u hu => c.continuousAt.inv₀ (ne_of_gt hu)) t h

/-- What the characteristic satisfies at an angle. -/
private theorem one_sub_pos (hN : N < 1) (θ : ℝ) : 0 < 1 - N * sin θ ^ 2 := by
  have a := sin_sq_le_one θ
  have b := sq_nonneg (sin θ)
  rcases le_total 0 N with k | k
  · have := mul_le_mul_of_nonneg_left a k; linarith only [this, hN]
  · have := mul_nonneg (neg_nonneg.2 k) b; linarith only [this]

private theorem cont_X (hN : N < 1) (h : Ang m φ) :
    ContinuousOn (fun θ => N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) (Icc 0 φ) :=
  ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun θ ht =>
    (mul_pos (one_sub_pos hN θ) (Real.sqrt_pos.2 (h.sub ht.1 ht.2).d)).ne')

theorem incX_integrable (hN : N < 1) (h : Ang m φ) :
    IntervalIntegrable (fun θ => N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) MeasureTheory.volume 0 φ :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h.p0]; exact cont_X hN h)

private theorem incX_deriv (hN : N < 1) (h : Ang m φ) :
    HasDerivAt (incX N m) (N * sin φ ^ 2 * ((1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2))⁻¹) φ := by
  have ca : ∀ θ, 0 < 1 - m * sin θ ^ 2 → ContinuousAt (fun θ => N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) θ :=
    fun θ hθ => ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) (mul_pos (one_sub_pos hN θ) (Real.sqrt_pos.2 hθ)).ne')
  refine integral_hasDerivAt_right (incX_integrable hN h) ?_ (ca φ h.d)
  exact ContinuousAt.stronglyMeasurableAtFilter (s := {θ | 0 < 1 - m * sin θ ^ 2}) (isOpen_lt continuous_const (by fun_prop)) (fun θ ht => ca θ ht) φ h.d

/-! ## The algebra

`c = cos θ`, `s = sin θ`, `D = Δ(θ)`, `P = √(1 - N s²)`. -/

/-- The derivative of `t = s³/d`: `t' = s²λ/(d P D)`, `λ = cD + c + D`. -/
private theorem alg_t {c s D P : ℝ} (hs : s ^ 2 = 1 - c ^ 2) (hD : D ^ 2 = 1 - m * s ^ 2) (hP : P ^ 2 = 1 - N * s ^ 2) (D0 : 0 < D) (P0 : 0 < P) :
    3 * c * ((P + c) * (P + D) * (P + 1)) -
        s * (((-(N * s * c) / P - s) * (P + D) + (P + c) * (-(N * s * c) / P + -(m * s * c) / D)) * (P + 1) + (P + c) * (P + D) * (-(N * s * c) / P)) =
      (c * D + c + D) * ((P + c) * (P + D) * (P + 1)) / (P * D) := by
  have a : s * (-(N * s * c) / P) = -((1 - P ^ 2) * c / P) := by field_simp; linear_combination -c * hP
  have b : s * (-(m * s * c) / D) = -((1 - D ^ 2) * c / D) := by field_simp; linear_combination -c * hD
  have e : s * (((-(N * s * c) / P - s) * (P + D) + (P + c) * (-(N * s * c) / P + -(m * s * c) / D)) * (P + 1) + (P + c) * (P + D) * (-(N * s * c) / P)) =
      ((s * (-(N * s * c) / P) - s ^ 2) * (P + D) + (P + c) * (s * (-(N * s * c) / P) + s * (-(m * s * c) / D))) * (P + 1) +
        (P + c) * (P + D) * (s * (-(N * s * c) / P)) := by ring
  rw [e, a, b, hs]
  field_simp
  ring

/-- `1 + K t² = 2P(P² + λ)/d`. -/
private theorem alg_k {c s D P d : ℝ} (hs : s ^ 2 = 1 - c ^ 2) (hD : D ^ 2 = 1 - m * s ^ 2) (hP : P ^ 2 = 1 - N * s ^ 2)
    (hd : d = (P + c) * (P + D) * (P + 1)) (d0 : 0 < d) :
    1 + N * (1 - N) * (N - m) * (s ^ 3 / d) ^ 2 = 2 * P * (P ^ 2 + (c * D + c + D)) / d := by
  have k : N * (1 - N) * (N - m) * s ^ 6 = (1 - P ^ 2) * (P ^ 2 - c ^ 2) * (D ^ 2 - P ^ 2) := by
    rw [show c ^ 2 = 1 - s ^ 2 by linarith only [hs], hD, hP]; ring
  rw [div_pow, ← pow_mul, mul_div_assoc', k, eq_div_iff d0.ne']
  field_simp
  rw [hd]; ring

private theorem alg_s {c s D P : ℝ} (hs : s ^ 2 = 1 - c ^ 2) (hP : P ^ 2 = 1 - N * s ^ 2) (c0 : 0 ≤ c) (D0 : 0 < D) (P0 : 0 < P) :
    (1 - c) / (1 + D) * (1 - N * ((1 - c) / (1 + D)))⁻¹ = s ^ 2 / (P ^ 2 + (c * D + c + D)) := by
  have a : (1 - c) / (1 + D) = s ^ 2 / (1 + (c * D + c + D)) := by
    rw [hs, div_eq_div_iff (by positivity) (by positivity)]; ring
  have b : 1 - N * (s ^ 2 / (1 + (c * D + c + D))) = (P ^ 2 + (c * D + c + D)) / (1 + (c * D + c + D)) := by
    rw [hP, eq_div_iff (by positivity)]; field_simp; ring
  rw [a, b, inv_div]
  field_simp

/-! ## The halving -/

private theorem rN (hN : N < 1) (θ : ℝ) : 0 < √(1 - N * sin θ ^ 2) := Real.sqrt_pos.2 (one_sub_pos hN θ)

theorem dX_pos (hN : N < 1) (h : Ang m φ) : 0 < dX N m φ := by
  have a := rN hN φ
  have b := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h.p0, pi_pos]) h.p1
  unfold dX; positivity

theorem tX_nonneg (hN : N < 1) (h : Ang m φ) : 0 ≤ tX N m φ :=
  div_nonneg (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])) 3) (dX_pos hN h).le

theorem tX_k (hN : N < 1) (h : Ang m φ) : 1 + N * (1 - N) * (N - m) * tX N m φ ^ 2 =
    2 * √(1 - N * sin φ ^ 2) * (√(1 - N * sin φ ^ 2) ^ 2 + (cos φ * √(1 - m * sin φ ^ 2) + cos φ + √(1 - m * sin φ ^ 2))) / dX N m φ :=
  alg_k (sin_sq φ) (Real.sq_sqrt h.d.le) (Real.sq_sqrt (one_sub_pos hN φ).le) rfl (dX_pos hN h)

theorem tX_kpos (hN : N < 1) (h : Ang m φ) : 0 < 1 + N * (1 - N) * (N - m) * tX N m φ ^ 2 := by
  rw [tX_k hN h]
  have a := rN hN φ
  have b := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h.p0, pi_pos]) h.p1
  have c := Real.sqrt_pos.2 h.d
  have d := dX_pos hN h
  positivity

private theorem tX_deriv (hN : N < 1) (h : Ang m φ) :
    HasDerivAt (tX N m) (sin φ ^ 2 * (cos φ * √(1 - m * sin φ ^ 2) + cos φ + √(1 - m * sin φ ^ 2)) /
      (dX N m φ * (√(1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2)))) φ := by
  have r : ∀ k : ℝ, 0 < 1 - k * sin φ ^ 2 → HasDerivAt (fun θ => √(1 - k * sin θ ^ 2)) (-(k * sin φ * cos φ) / √(1 - k * sin φ ^ 2)) φ := fun k hk => by
    refine ((((hasDerivAt_sin φ).pow 2).const_mul k).const_sub 1 |>.sqrt hk.ne').congr_deriv ?_
    have := (Real.sqrt_pos.2 hk).ne'
    simp only [Pi.pow_apply]
    push_cast; field_simp
  have p0 := rN hN φ
  have D0 := Real.sqrt_pos.2 h.d
  have d0 := dX_pos hN h
  have dP := r N (one_sub_pos hN φ)
  have dD := r m h.d
  have dd := ((dP.add (hasDerivAt_cos φ)).mul (dP.add dD)).mul (dP.add_const 1)
  refine (((hasDerivAt_sin φ).pow 3).div dd d0.ne').congr_deriv ?_
  have A := alg_t (sin_sq φ) (Real.sq_sqrt h.d.le) (Real.sq_sqrt (one_sub_pos hN φ).le) D0 p0
  unfold dX at d0 ⊢
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at d0 ⊢
  generalize √(1 - N * sin φ ^ 2) = P at *
  generalize √(1 - m * sin φ ^ 2) = D at *
  rw [eq_div_iff (by positivity)] at A
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  linear_combination (sin φ ^ 2 * ((P + cos φ) * (P + D) * (P + 1))) * A

private theorem cont_half : Continuous fun θ => arcsin √(hq m θ) := by
  unfold hq
  refine continuous_arcsin.comp (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_))
  have := Real.sqrt_nonneg (1 - m * sin θ ^ 2); positivity

/-- **The halving of `X`.** -/
theorem incX_half (hN : N < 1) (h : Ang m φ) :
    incX N m φ = 2 * incX N m (arcsin √(hq m φ)) + 2 * N * kA (N * (1 - N) * (N - m)) (tX N m φ) := by
  have ck : ContinuousOn (fun θ => 2 * incX N m (arcsin √(hq m θ)) + 2 * N * kA (N * (1 - N) * (N - m)) (tX N m θ)) (Icc 0 φ) := fun θ ht => by
    have a := h.sub ht.1 ht.2
    refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
    · exact continuousAt_const.mul (ContinuousAt.comp (f := fun θ => arcsin √(hq m θ)) (incX_deriv hN (half_ang a)).continuousAt cont_half.continuousAt)
    · exact continuousAt_const.mul (ContinuousAt.comp (f := tX N m) (kA_deriv (tX_kpos hN a) (tX_nonneg hN a)).continuousAt (tX_deriv hN a).continuousAt)
  have key := integral_eq_sub_of_hasDerivAt_of_le h.p0
    (f := fun θ => 2 * incX N m (arcsin √(hq m θ)) + 2 * N * kA (N * (1 - N) * (N - m)) (tX N m θ))
    (f' := fun θ => N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) ck
    (fun θ ht => by
      have a := h.sub ht.1.le ht.2.le
      have b := half_ang a
      have d1 := ((incX_deriv hN b).comp θ (half_deriv a ht.1)).const_mul 2
      have d2 := ((kA_deriv (tX_kpos hN a) (tX_nonneg hN a)).comp θ (tX_deriv hN a)).const_mul (2 * N)
      refine (d1.add d2).congr_deriv ?_
      have bd := Real.sqrt_pos.2 b.d
      have np := one_sub_pos hN (arcsin √(hq m θ))
      rw [half_sin a] at bd np ⊢
      rw [tX_k hN a]
      have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ) (by linarith only [ht.1, pi_pos]) a.p1
      have D0 := Real.sqrt_pos.2 a.d
      have P0 := rN hN θ
      have hP := Real.sq_sqrt (one_sub_pos hN θ).le
      have d0 := dX_pos hN a
      have S := alg_s (D := √(1 - m * sin θ ^ 2)) (sin_sq θ) hP c0 D0 P0
      change hq m θ * (1 - N * hq m θ)⁻¹ = _ at S
      rw [show 2 * (N * hq m θ * ((1 - N * hq m θ) * √(1 - m * hq m θ))⁻¹ * (√(1 - m * hq m θ) / (2 * √(1 - m * sin θ ^ 2)))) =
        N * (hq m θ * (1 - N * hq m θ)⁻¹) / √(1 - m * sin θ ^ 2) by
          generalize √(1 - m * hq m θ) = R at bd ⊢
          generalize 1 - N * hq m θ = Y at np ⊢
          field_simp, S,
        show (1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2) = √(1 - N * sin θ ^ 2) ^ 2 * √(1 - m * sin θ ^ 2) by rw [hP]]
      generalize √(1 - N * sin θ ^ 2) = P at *
      generalize √(1 - m * sin θ ^ 2) = D at *
      generalize dX N m θ = d at *
      have : 0 < P ^ 2 + (cos θ * D + cos θ + D) := by positivity
      field_simp)
    (incX_integrable hN h)
  have z : arcsin √(hq m 0) = 0 := by simp [hq]
  have z' : tX N m 0 = 0 := by simp [tX]
  simp only [z, z'] at key
  have e : incX N m 0 = 0 := integral_same
  have e' : kA (N * (1 - N) * (N - m)) 0 = 0 := integral_same
  rw [e, e'] at key
  change incX N m φ = _ at key
  rw [key]; ring

end Mathri.Real
