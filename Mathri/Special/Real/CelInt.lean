/-
**The complete elliptic integral of the third kind by the arithmetic-geometric mean**: for `a, b, P > 0`

    cJ(a, b, P, A, W) = ∫₀^{π/2} (A a²cos²θ + W P sin²θ)/(a²cos²θ + P²sin²θ) · dθ/√(a²cos²θ + b²sin²θ)

is unchanged by the step (`cJ_step`)

    a' = (a + b)/2,  b' = √(ab),  g = ab/P,  P' = (P + g)/2,  A' = (A + W/P)/2,  W' = (A g + W)/2.

Landen's substitution (`Mathri.Special.Real.AgmIntegral`) carries the quotient of the new integrand to the mean of the old
one and of its image under `cos ψ = b sin θ/√D`, `sin ψ = a cos θ/√D`, which keeps `dθ/√D`. For `a = b` the integral is
`(π/2)(A a + W)/(a (a + P))` whatever `P` is, and otherwise within the ratio of `a` and `b` of it
(`Mathri.Special.Real.CelEnd`).
-/
module

public import Mathri.Special.Real.AgmIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

/-- The quotient of the integrand. -/
noncomputable def cR (a P A W θ : ℝ) : ℝ :=
  (A * a ^ 2 * cos θ ^ 2 + W * P * sin θ ^ 2) / (a ^ 2 * cos θ ^ 2 + P ^ 2 * sin θ ^ 2)

noncomputable def cJ (a b P A W : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, cR a P A W θ * (√(gD a b θ))⁻¹

variable {a b P : ℝ}

theorem cR_continuous (ha : 0 < a) (hP : 0 < P) (A W : ℝ) : Continuous (cR a P A W) :=
  Continuous.div (by fun_prop) (gD_continuous a P) fun θ => (gD_pos ha hP θ).ne'

private theorem cJ_continuous (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (A W : ℝ) :
    Continuous fun θ => cR a P A W θ * (√(gD a b θ))⁻¹ :=
  (cR_continuous ha hP A W).mul (gD_inv_continuous ha hb)

/-- The sine and the cosine of the substitution. -/
theorem landen_cos_sin (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    cos (landen a b θ) = (a * cos θ ^ 2 - b * sin θ ^ 2) / √(gD a b θ) ∧
      sin (landen a b θ) = (a + b) * (sin θ * cos θ) / √(gD a b θ) := by
  have hN := gN_pos ha hb θ
  have hD := gD_pos ha hb θ
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
  have q : 1 + ((a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) ^ 2 =
      gD a b θ / (a * cos θ ^ 2 + b * sin θ ^ 2) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hN.ne'), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne'),
      show ((a - b) * (sin θ * cos θ)) ^ 2 = (a - b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2) by ring]
    unfold gD; rw [hc]; ring
  have r : √(1 + ((a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) ^ 2) =
      √(gD a b θ) / (a * cos θ ^ 2 + b * sin θ ^ 2) := by
    rw [q, Real.sqrt_div hD.le, Real.sqrt_sq hN.le]
  have c1 : 1 / (√(gD a b θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) =
      (a * cos θ ^ 2 + b * sin θ ^ 2) / √(gD a b θ) := one_div_div _ _
  have c2 : (a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2) /
      (√(gD a b θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) =
      (a - b) * (sin θ * cos θ) / √(gD a b θ) := div_div_div_cancel_right₀ hN.ne' _ _
  constructor
  · unfold landen
    rw [cos_sub, cos_arctan, sin_arctan, r, c1, c2, cos_two_mul, sin_two_mul, mul_div_assoc', mul_div_assoc', ← add_div]
    congr 1
    rw [show 2 * sin θ * cos θ * ((a - b) * (sin θ * cos θ)) = 2 * (a - b) * (sin θ ^ 2 * cos θ ^ 2) by ring, hc]
    ring
  · unfold landen
    rw [sin_sub, cos_arctan, sin_arctan, r, c1, c2, cos_two_mul, sin_two_mul, mul_div_assoc', mul_div_assoc', ← sub_div]
    congr 1
    rw [show 2 * sin θ * cos θ * (a * cos θ ^ 2 + b * sin θ ^ 2) -
      (2 * cos θ ^ 2 - 1) * ((a - b) * (sin θ * cos θ)) = sin θ * cos θ * (2 * (a * cos θ ^ 2 + b * sin θ ^ 2) -
      (2 * cos θ ^ 2 - 1) * (a - b)) by ring, hc]
    ring

/-- The reflection `tan ψ = (a/b)·cot θ`. -/
noncomputable def refl (a b θ : ℝ) : ℝ := π / 2 + θ - landen a b θ

theorem refl_deriv (ha : 0 < a) (hb : 0 < b) (θ : ℝ) : HasDerivAt (refl a b) (-(a * b / gD a b θ)) θ := by
  have hD := gD_pos ha hb θ
  refine (((hasDerivAt_id θ).const_add (π / 2)).sub (landen_deriv ha hb θ)).congr_deriv ?_
  rw [eq_neg_iff_add_eq_zero, show (1 : ℝ) - (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ + a * b / gD a b θ =
    (gD a b θ - (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) + a * b) / gD a b θ by field_simp]
  rw [div_eq_zero_iff]; left
  unfold gD; rw [show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith only [sin_sq_add_cos_sq θ]]; ring

private theorem refl_cos_sin (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    cos (refl a b θ) = b * sin θ / √(gD a b θ) ∧ sin (refl a b θ) = a * cos θ / √(gD a b θ) := by
  obtain ⟨c, s⟩ := landen_cos_sin ha hb θ
  have t := sin_sq_add_cos_sq θ
  have e : refl a b θ = π / 2 - (landen a b θ - θ) := by unfold refl; ring
  rw [e, cos_pi_div_two_sub, sin_pi_div_two_sub, sin_sub, cos_sub, c, s]
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]; congr 1
    linear_combination b * sin θ * t
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1
    linear_combination a * cos θ * t

/-- The integral with the reflected quotient. -/
private theorem cJ_refl (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (A W : ℝ) :
    ∫ θ in (0 : ℝ)..π / 2, cR a P A W (refl a b θ) * (√(gD a b θ))⁻¹ = cJ a b P A W := by
  have cN : Continuous fun θ => -(a * b / gD a b θ) :=
    (Continuous.div continuous_const (gD_continuous a b) fun θ => (gD_pos ha hb θ).ne').neg
  have h := integral_comp_mul_deriv (a := 0) (b := π / 2) (f := refl a b)
    (fun θ _ => refl_deriv ha hb θ) cN.continuousOn (cJ_continuous ha hb hP A W)
  have e0 : refl a b 0 = π / 2 := by simp [refl, landen]
  have e1 : refl a b (π / 2) = 0 := by simp [refl, landen]; ring
  rw [e0, e1] at h
  have e : ∀ θ : ℝ, ((fun θ => cR a P A W θ * (√(gD a b θ))⁻¹) ∘ refl a b) θ * -(a * b / gD a b θ) =
      -(cR a P A W (refl a b θ) * (√(gD a b θ))⁻¹) := by
    intro θ
    have hD := gD_pos ha hb θ
    have hs := Real.sqrt_pos.2 hD
    have hsq := Real.sq_sqrt hD.le
    obtain ⟨c, s⟩ := refl_cos_sin ha hb θ
    have g : gD a b (refl a b θ) = (a * b / √(gD a b θ)) ^ 2 := by
      rw [show gD a b (refl a b θ) = a ^ 2 * cos (refl a b θ) ^ 2 + b ^ 2 * sin (refl a b θ) ^ 2 from rfl, c, s]
      simp only [div_pow, mul_pow]
      linear_combination (a ^ 2 * b ^ 2 / √(gD a b θ) ^ 2) * sin_sq_add_cos_sq θ
    simp only [Function.comp]
    rw [g, Real.sqrt_sq (by positivity), mul_neg, mul_assoc]
    congr 2
    rw [inv_div, div_mul_div_comm, ← one_div, div_eq_div_iff (by positivity) hs.ne']
    linear_combination (a * b) * hsq
  simp only [e] at h
  rw [integral_neg, integral_symm (0 : ℝ) (π / 2)] at h
  exact neg_injective h

/-- The new quotient at the substitution: the mean. -/
private theorem cR_landen (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (A W θ : ℝ) :
    cR ((a + b) / 2) ((P + a * b / P) / 2) ((A + W / P) / 2) ((A * (a * b / P) + W) / 2) (landen a b θ) =
      (cR a P A W θ + cR a P A W (refl a b θ)) / 2 := by
  have hD := gD_pos ha hb θ
  have hs := Real.sqrt_pos.2 hD
  have t := sin_sq_add_cos_sq θ
  obtain ⟨c, s⟩ := landen_cos_sin ha hb θ
  obtain ⟨c', s'⟩ := refl_cos_sin ha hb θ
  have d1 : 0 < a ^ 2 * cos θ ^ 2 + P ^ 2 * sin θ ^ 2 := gD_pos ha hP θ
  have d2 : 0 < P ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2 := gD_pos hP hb θ
  have r1 : cR a P A W (refl a b θ) = (A * b ^ 2 * sin θ ^ 2 + W * P * cos θ ^ 2) / (P ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2) := by
    unfold cR; rw [c', s']; simp only [div_pow, mul_pow]
    rw [show A * a ^ 2 * (b ^ 2 * sin θ ^ 2 / √(gD a b θ) ^ 2) + W * P * (a ^ 2 * cos θ ^ 2 / √(gD a b θ) ^ 2) =
        a ^ 2 / √(gD a b θ) ^ 2 * (A * b ^ 2 * sin θ ^ 2 + W * P * cos θ ^ 2) by ring,
      show a ^ 2 * (b ^ 2 * sin θ ^ 2 / √(gD a b θ) ^ 2) + P ^ 2 * (a ^ 2 * cos θ ^ 2 / √(gD a b θ) ^ 2) =
        a ^ 2 / √(gD a b θ) ^ 2 * (P ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2) by ring, mul_div_mul_left _ _ (by positivity)]
  have r2 : cR ((a + b) / 2) ((P + a * b / P) / 2) ((A + W / P) / 2) ((A * (a * b / P) + W) / 2) (landen a b θ) =
      ((A * P + W) * P * (a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 + 2 * (A * (a * b) + W * P) * (P ^ 2 + a * b) * (sin θ ^ 2 * cos θ ^ 2)) /
        (2 * ((a ^ 2 * cos θ ^ 2 + P ^ 2 * sin θ ^ 2) * (P ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2))) := by
    unfold cR; rw [c, s]; simp only [div_pow, mul_pow]
    have hab : 0 < a + b := by positivity
    have e : (a ^ 2 * cos θ ^ 2 + P ^ 2 * sin θ ^ 2) * (P ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2) =
        P ^ 2 * (a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 + (P ^ 2 + a * b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2) := by ring
    have p0 : 0 < P ^ 2 * (a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 + (P ^ 2 + a * b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2) := by
      rw [← e]; positivity
    rw [e]
    have e2 : (a + b) ^ 2 / 2 ^ 2 * ((a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 / √(gD a b θ) ^ 2) +
        (P + a * b / P) ^ 2 / 2 ^ 2 * ((a + b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2) / √(gD a b θ) ^ 2) =
        (a + b) ^ 2 / (4 * P ^ 2 * √(gD a b θ) ^ 2) *
          (P ^ 2 * (a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 + (P ^ 2 + a * b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2)) := by
      field_simp; ring
    have e3 : (A + W / P) / 2 * ((a + b) ^ 2 / 2 ^ 2) * ((a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 / √(gD a b θ) ^ 2) +
        (A * (a * b / P) + W) / 2 * ((P + a * b / P) / 2) * ((a + b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2) / √(gD a b θ) ^ 2) =
        (a + b) ^ 2 / (4 * P ^ 2 * √(gD a b θ) ^ 2) *
          (((A * P + W) * P * (a * cos θ ^ 2 - b * sin θ ^ 2) ^ 2 + 2 * (A * (a * b) + W * P) * (P ^ 2 + a * b) * (sin θ ^ 2 * cos θ ^ 2)) / 2) := by
      field_simp; ring
    rw [e2, e3, mul_div_mul_left _ _ (by positivity), div_div]
  rw [r1, r2]
  unfold cR
  rw [div_add_div _ _ d1.ne' d2.ne', div_div, mul_comm _ (2 : ℝ)]
  congr 1
  ring

private theorem cJ_half (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (A W : ℝ) :
    ∫ θ in (0 : ℝ)..π, cR a P A W θ * (√(gD a b θ))⁻¹ = 2 * cJ a b P A W := by
  have c := cJ_continuous ha hb hP A W
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (π / 2)) (c.intervalIntegrable (π / 2) π)]
  have h : ∫ θ in (π / 2 : ℝ)..π, cR a P A W θ * (√(gD a b θ))⁻¹ = cJ a b P A W := by
    have := integral_comp_sub_left (a := 0) (b := π / 2) (fun θ => cR a P A W θ * (√(gD a b θ))⁻¹) π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at this
    rw [← this]
    unfold cJ
    congr 1; funext θ
    simp only [cR, gD, cos_pi_sub, sin_pi_sub, neg_sq]
  rw [h]; unfold cJ; ring

/-- **A step keeps the integral.** -/
theorem cJ_step (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (A W : ℝ) :
    cJ ((a + b) / 2) (√(a * b)) ((P + a * b / P) / 2) ((A + W / P) / 2) ((A * (a * b / P) + W) / 2) = cJ a b P A W := by
  have ha' : 0 < (a + b) / 2 := by positivity
  have hb' : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have hP' : 0 < (P + a * b / P) / 2 := by positivity
  have cN : Continuous fun θ => (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ :=
    Continuous.div (by fun_prop) (gD_continuous a b) fun θ => (gD_pos ha hb θ).ne'
  have h := integral_comp_mul_deriv (a := 0) (b := π / 2) (f := landen a b)
    (fun θ _ => landen_deriv ha hb θ) cN.continuousOn
    (cJ_continuous ha' hb' hP' ((A + W / P) / 2) ((A * (a * b / P) + W) / 2))
  have e0 : landen a b 0 = 0 := by simp [landen]
  have e1 : landen a b (π / 2) = π := by simp [landen]; ring
  rw [e0, e1, cJ_half ha' hb' hP'] at h
  have e : ∀ θ : ℝ, ((fun θ => cR ((a + b) / 2) ((P + a * b / P) / 2) ((A + W / P) / 2) ((A * (a * b / P) + W) / 2) θ *
      (√(gD ((a + b) / 2) (√(a * b)) θ))⁻¹) ∘ landen a b) θ *
      ((a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ) =
      cR a P A W θ * (√(gD a b θ))⁻¹ + cR a P A W (refl a b θ) * (√(gD a b θ))⁻¹ := by
    intro θ
    have hN := gN_pos ha hb θ
    have hD := gD_pos ha hb θ
    have hs := Real.sqrt_pos.2 hD
    have hsq := Real.sq_sqrt hD.le
    simp only [Function.comp]
    rw [landen_gD ha hb, cR_landen ha hb hP, ← add_mul]
    nth_rewrite 2 [← hsq]
    have hab : 0 < a + b := by positivity
    field_simp
  simp only [e] at h
  have cr : Continuous fun θ => cR a P A W (refl a b θ) * (√(gD a b θ))⁻¹ :=
    ((cR_continuous ha hP A W).comp (continuous_iff_continuousAt.2 fun θ => (refl_deriv ha hb θ).continuousAt)).mul (gD_inv_continuous ha hb)
  rw [integral_add ((cJ_continuous ha hb hP A W).intervalIntegrable _ _) (cr.intervalIntegrable _ _), cJ_refl ha hb hP] at h
  have u : ∫ θ in (0 : ℝ)..π / 2, cR a P A W θ * (√(gD a b θ))⁻¹ = cJ a b P A W := rfl
  linarith only [h, u]

end Mathri.Real
