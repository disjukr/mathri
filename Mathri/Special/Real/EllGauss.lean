/-
Gauss's descending transformation of the incomplete elliptic integrals. With `D² = a²cos²θ + b²sin²θ`
(`gD`), `G(a, b, φ) = ∫₀^φ dθ/D` (`gauG`) and `J(a, b, φ) = ∫₀^φ D dθ` (`gauJ`), the step

    a' = (a + b)/2    b' = √(ab)    sin φ' = (a + b)·sin φ/(a + D(φ))

keeps `G` and gives `J(a, b, φ) = 2·J(a', b', φ') - ab·G(a', b', φ') + (a - b)·cos φ·sin φ'` (`gauG_step`,
`gauJ_step`), for `0 ≤ φ ≤ π/2`. Unlike the halving of the argument it converges quadratically.
-/
module

public import Mathri.Special.Real.AgmIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

/-- `∫₀^φ dθ/√(a²cos²θ + b²sin²θ)`. -/
noncomputable def gauG (a b φ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, (√(gD a b θ))⁻¹

/-- `∫₀^φ √(a²cos²θ + b²sin²θ) dθ`. -/
noncomputable def gauJ (a b φ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, √(gD a b θ)

/-- The sine of the next angle. -/
noncomputable def gauS (a b θ : ℝ) : ℝ := (a + b) * sin θ / (a + √(gD a b θ))

/-- The next angle. -/
noncomputable def gauA (a b θ : ℝ) : ℝ := arcsin (gauS a b θ)

variable {a b θ φ : ℝ}

/-- The algebra of the step, with `s`, `c` the sine and cosine and `D` the root. -/
private theorem alg {s c D : ℝ} (hb : 0 < b) (ha : 0 < a) (hs : s ^ 2 = 1 - c ^ 2) (hD : D ^ 2 = a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2)
    (D0 : 0 < D) :
    1 - ((a + b) * s / (a + D)) ^ 2 = 2 * a * (a * c ^ 2 + D - b * s ^ 2) / (a + D) ^ 2 ∧
      ((a + b) / 2) ^ 2 * (1 - ((a + b) * s / (a + D)) ^ 2) + a * b * ((a + b) * s / (a + D)) ^ 2 =
        ((a + b) / 2) ^ 2 * (2 * a * (a * c ^ 2 + D + b * s ^ 2) / (a + D) ^ 2) := by
  have h : (a + D) ≠ 0 := by positivity
  constructor
  · field_simp; linear_combination (-a ^ 2) * hs + hD
  · field_simp; linear_combination (-a ^ 2) * hs + hD

private theorem facts (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    0 ≤ gauS a b θ ∧ gauS a b θ ≤ 1 ∧ (θ < π / 2 → gauS a b θ < 1) ∧
      √(1 - gauS a b θ ^ 2) * √(gD ((a + b) / 2) √(a * b) (gauA a b θ)) = a * (a + b) * cos θ / (a + √(gD a b θ)) := by
  have ha : 0 < a := hb.trans_le hab
  have g0 := gD_pos ha hb θ
  have D0 := Real.sqrt_pos.2 g0
  have hD : √(gD a b θ) ^ 2 = a ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2 := Real.sq_sqrt g0.le
  have s0 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, pi_pos])
  have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ) (by linarith only [h0, pi_pos]) h1
  obtain ⟨e1, e2⟩ := alg hb ha (sin_sq θ) hD D0
  have S : gauS a b θ = (a + b) * sin θ / (a + √(gD a b θ)) := rfl
  have A : gD ((a + b) / 2) √(a * b) (gauA a b θ) =
      ((a + b) / 2) ^ 2 * (1 - gauS a b θ ^ 2) + a * b * sin (gauA a b θ) ^ 2 := by
    unfold gD gauA; rw [cos_arcsin, Real.sq_sqrt (x := a * b) (by positivity)]
    by_cases h : 0 ≤ 1 - gauS a b θ ^ 2
    · rw [Real.sq_sqrt h]
    · exfalso; apply h; rw [S, e1]
      have : b * sin θ ^ 2 ≤ √(gD a b θ) := by
        refine Real.le_sqrt_of_sq_le ?_
        unfold gD
        have k : sin θ ^ 2 * sin θ ^ 2 ≤ 1 * sin θ ^ 2 := mul_le_mul_of_nonneg_right (sin_sq_le_one θ) (sq_nonneg _)
        have k2 := mul_le_mul_of_nonneg_left k (sq_nonneg b)
        have := mul_nonneg (sq_nonneg a) (sq_nonneg (cos θ))
        nlinarith only [k2, this]
      refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
      have := mul_nonneg ha.le (sq_nonneg (cos θ))
      linarith only [this, ‹b * sin θ ^ 2 ≤ √(gD a b θ)›]
  -- `D² - b²s⁴ = c²(a² + b²s²)`
  have q : (√(gD a b θ) - b * sin θ ^ 2) * (√(gD a b θ) + b * sin θ ^ 2) = cos θ ^ 2 * (a ^ 2 + b ^ 2 * sin θ ^ 2) := by
    linear_combination hD - b ^ 2 * sin θ ^ 2 * sin_sq θ
  have p : 0 < √(gD a b θ) + b * sin θ ^ 2 := by positivity
  have q0 : 0 ≤ √(gD a b θ) - b * sin θ ^ 2 := by
    have : 0 ≤ cos θ ^ 2 * (a ^ 2 + b ^ 2 * sin θ ^ 2) := by positivity
    rw [← q] at this; exact nonneg_of_mul_nonneg_left this p
  have n0 : 0 ≤ gauS a b θ := by rw [S]; positivity
  have r0 : 0 ≤ 1 - gauS a b θ ^ 2 := by
    rw [S, e1]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith only [q0, mul_nonneg ha.le (sq_nonneg (cos θ))])) (by positivity)
  have n1 : gauS a b θ ≤ 1 := (sq_le_one_iff₀ n0).1 (by linarith only [r0])
  refine ⟨n0, n1, fun h => ?_, ?_⟩
  · have c1 := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith only [h0, pi_pos], h⟩
    have : 0 < 1 - gauS a b θ ^ 2 := by
      rw [S, e1]
      exact div_pos (mul_pos (by positivity) (by linarith only [q0, mul_pos ha (pow_pos c1 2)])) (by positivity)
    exact (sq_lt_one_iff₀ n0).1 (by linarith only [this])
  · have sA : sin (gauA a b θ) = gauS a b θ := sin_arcsin (by linarith only [n0]) n1
    rw [sA] at A
    rw [← Real.sqrt_mul r0, A]
    have e : (1 - gauS a b θ ^ 2) * (((a + b) / 2) ^ 2 * (1 - gauS a b θ ^ 2) + a * b * gauS a b θ ^ 2) =
        (a * (a + b) * cos θ / (a + √(gD a b θ))) ^ 2 := by
      rw [S, e2, e1]
      have h : (a + √(gD a b θ)) ≠ 0 := by positivity
      field_simp
      linear_combination (1 - cos θ ^ 2) * hD - b ^ 2 * sin θ ^ 2 * sin_sq θ
    rw [e, Real.sqrt_sq (by positivity)]

private theorem gauS_sin (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : sin (gauA a b θ) = gauS a b θ :=
  have f := facts hb hab h0 h1
  sin_arcsin (by linarith only [f.1]) f.2.1

/-- The next angle is in the same quarter. -/
theorem gauA_mem (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : 0 ≤ gauA a b θ ∧ gauA a b θ ≤ π / 2 :=
  ⟨arcsin_nonneg.2 (facts hb hab h0 h1).1, arcsin_le_pi_div_two _⟩

private theorem root_deriv (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    HasDerivAt (fun θ => √(gD a b θ)) (-((a ^ 2 - b ^ 2) * sin θ * cos θ) / √(gD a b θ)) θ := by
  have g0 := gD_pos ha hb θ
  have := ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).add (((hasDerivAt_sin θ).pow 2).const_mul (b ^ 2))).sqrt g0.ne'
  refine this.congr_deriv ?_
  have := (Real.sqrt_pos.2 g0).ne'
  simp only [Pi.pow_apply]
  change _ / (2 * √(gD a b θ)) = _
  field_simp; norm_num; ring

private theorem gauS_deriv (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    HasDerivAt (gauS a b) (a * (a + b) * cos θ / (a + √(gD a b θ)) / √(gD a b θ)) θ := by
  have D0 := Real.sqrt_pos.2 (gD_pos ha hb θ)
  have hD : √(gD a b θ) ^ 2 = a ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2 := Real.sq_sqrt (gD_pos ha hb θ).le
  refine (((hasDerivAt_sin θ).const_mul (a + b)).div ((root_deriv ha hb θ).const_add a) (by positivity)).congr_deriv ?_
  have h : (a + √(gD a b θ)) ≠ 0 := by positivity
  field_simp
  linear_combination cos θ * (hD + a ^ 2 * sin_sq θ)

private theorem gauA_deriv (hb : 0 < b) (hab : b ≤ a) (h0 : 0 < θ) (h1 : θ < π / 2) :
    HasDerivAt (gauA a b) (√(gD ((a + b) / 2) √(a * b) (gauA a b θ)) / √(gD a b θ)) θ := by
  have ha := hb.trans_le hab
  obtain ⟨f0, -, f1, e⟩ := facts hb hab h0.le h1.le
  have f1 := f1 h1
  have r := Real.sqrt_pos.2 (show 0 < 1 - gauS a b θ ^ 2 by
    have := (sq_lt_one_iff₀ f0).2 f1; linarith only [this])
  refine ((hasDerivAt_arcsin (by linarith only [f0]) f1.ne).comp θ (gauS_deriv ha hb θ)).congr_deriv ?_
  rw [← e]
  have := r.ne'
  field_simp

private theorem cont_root (a b : ℝ) : Continuous fun θ => √(gD a b θ) := (gD_continuous a b).sqrt

private theorem gauG_deriv (ha : 0 < a) (hb : 0 < b) (θ : ℝ) : HasDerivAt (gauG a b) (√(gD a b θ))⁻¹ θ :=
  integral_hasDerivAt_right ((gD_inv_continuous ha hb).intervalIntegrable _ _)
    ((gD_inv_continuous ha hb).stronglyMeasurableAtFilter _ _) (gD_inv_continuous ha hb).continuousAt

private theorem gauJ_deriv (a b θ : ℝ) : HasDerivAt (gauJ a b) √(gD a b θ) θ :=
  integral_hasDerivAt_right ((cont_root a b).intervalIntegrable _ _)
    ((cont_root a b).stronglyMeasurableAtFilter _ _) (cont_root a b).continuousAt

private theorem gauS_cont (ha : 0 < a) (hb : 0 < b) : Continuous (gauS a b) :=
  continuous_iff_continuousAt.2 fun x => (gauS_deriv ha hb x).continuousAt

private theorem gauA_cont (ha : 0 < a) (hb : 0 < b) : Continuous (gauA a b) := continuous_arcsin.comp (gauS_cont ha hb)

private theorem gauA_zero : gauA a b 0 = 0 := by simp [gauA, gauS]

/-- **The step keeps `G`.** -/
theorem gauG_step (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    gauG a b φ = gauG ((a + b) / 2) √(a * b) (gauA a b φ) := by
  have ha := hb.trans_le hab
  have a' : 0 < (a + b) / 2 := by positivity
  have b' : 0 < √(a * b) := by positivity
  have cG : Continuous (gauG ((a + b) / 2) √(a * b)) := continuous_iff_continuousAt.2 fun x => (gauG_deriv a' b' x).continuousAt
  have key := integral_eq_sub_of_hasDerivAt_of_le h0 (f := fun θ => gauG ((a + b) / 2) √(a * b) (gauA a b θ))
    (f' := fun θ => (√(gD a b θ))⁻¹) (cG.comp (gauA_cont ha hb)).continuousOn
    (fun θ ht => by
      refine ((gauG_deriv a' b' (gauA a b θ)).comp θ (gauA_deriv hb hab ht.1 (ht.2.trans_le h1))).congr_deriv ?_
      have := (Real.sqrt_pos.2 (gD_pos a' b' (gauA a b θ))).ne'
      field_simp)
    ((gD_inv_continuous ha hb).intervalIntegrable _ _)
  rw [gauA_zero] at key
  unfold gauG at key ⊢
  rw [key, integral_same, sub_zero]

/-- **The step of `J`.** -/
theorem gauJ_step (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    gauJ a b φ = 2 * gauJ ((a + b) / 2) √(a * b) (gauA a b φ) - a * b * gauG ((a + b) / 2) √(a * b) (gauA a b φ) +
      (a - b) * cos φ * gauS a b φ := by
  have ha := hb.trans_le hab
  have a' : 0 < (a + b) / 2 := by positivity
  have b' : 0 < √(a * b) := by positivity
  have cG : Continuous (gauG ((a + b) / 2) √(a * b)) := continuous_iff_continuousAt.2 fun x => (gauG_deriv a' b' x).continuousAt
  have cJ : Continuous (gauJ ((a + b) / 2) √(a * b)) := continuous_iff_continuousAt.2 fun x => (gauJ_deriv _ _ x).continuousAt
  have cA := gauA_cont ha hb
  have key := integral_eq_sub_of_hasDerivAt_of_le h0
    (f := fun θ => 2 * gauJ ((a + b) / 2) √(a * b) (gauA a b θ) - a * b * gauG ((a + b) / 2) √(a * b) (gauA a b θ) +
      (a - b) * cos θ * gauS a b θ)
    (f' := fun θ => √(gD a b θ))
    (((continuous_const.mul (cJ.comp cA)).sub (continuous_const.mul (cG.comp cA))).add
      ((continuous_const.mul continuous_cos).mul (gauS_cont ha hb))).continuousOn
    (fun θ ht => by
      have h2 := ht.2.trans_le h1
      have dA := gauA_deriv hb hab ht.1 h2
      have d := ((((gauJ_deriv ((a + b) / 2) √(a * b) (gauA a b θ)).comp θ dA).const_mul 2).sub
        (((gauG_deriv a' b' (gauA a b θ)).comp θ dA).const_mul (a * b))).add
        (((hasDerivAt_cos θ).const_mul (a - b)).mul (gauS_deriv ha hb θ))
      refine d.congr_deriv ?_
      have g0 := gD_pos a' b' (gauA a b θ)
      have D0 := Real.sqrt_pos.2 (gD_pos ha hb θ)
      have hD : √(gD a b θ) ^ 2 = a ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2 := Real.sq_sqrt (gD_pos ha hb θ).le
      have f := facts hb hab ht.1.le h2.le
      have r0 : 0 ≤ 1 - gauS a b θ ^ 2 := by
        have := (sq_le_one_iff₀ f.1).2 f.2.1; linarith only [this]
      have hD' : √(gD ((a + b) / 2) √(a * b) (gauA a b θ)) ^ 2 =
          ((a + b) / 2) ^ 2 * (2 * a * (a * cos θ ^ 2 + √(gD a b θ) + b * sin θ ^ 2) / (a + √(gD a b θ)) ^ 2) := by
        rw [Real.sq_sqrt g0.le, ← (alg hb ha (sin_sq θ) hD D0).2]
        change ((a + b) / 2) ^ 2 * cos (gauA a b θ) ^ 2 + √(a * b) ^ 2 * sin (gauA a b θ) ^ 2 = _
        rw [gauS_sin hb hab ht.1.le h2.le, Real.sq_sqrt (by positivity), gauA, cos_arcsin, Real.sq_sqrt r0]; rfl
      have r := (Real.sqrt_pos.2 g0).ne'
      generalize √(gD ((a + b) / 2) √(a * b) (gauA a b θ)) = D' at *
      have S : gauS a b θ = (a + b) * sin θ / (a + √(gD a b θ)) := rfl
      rw [S]
      rw [show D' * (D' / √(gD a b θ)) = D' ^ 2 / √(gD a b θ) by ring, hD',
        show D'⁻¹ * (D' / √(gD a b θ)) = 1 / √(gD a b θ) by field_simp]
      have h : (a + √(gD a b θ)) ≠ 0 := by positivity
      generalize √(gD a b θ) = D at *
      field_simp
      have sc := sin_sq θ
      generalize sin θ = s at *
      generalize cos θ = c at *
      linear_combination (-D ^ 2 - 2 * a * D - 2 * a ^ 2 - a * b - a ^ 2 * (s ^ 2 + c ^ 2 - 1)) * hD +
        (-a * (a ^ 2 + b ^ 2) * D + a ^ 3 * b - a ^ 2 * (a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2)) * sc)
    ((cont_root a b).intervalIntegrable _ _)
  have z : gauS a b 0 = 0 := by simp [gauS]
  rw [gauA_zero, z] at key
  unfold gauJ gauG at key ⊢
  rw [key]; simp

end Mathri.Real
