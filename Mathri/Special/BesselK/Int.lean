/-
The modified Bessel functions of the second kind, `kR n x = ∫₀^∞ e^(-x cosh t)·cosh(nt) dt` for `x > 0`:

* `lapK n k`: the moments of `e^x·K_n(x)`, a Laplace transform in `v = cosh t - 1` (`kR_eq_lap`), those of `K₁` and `K₂`
  by those of `K₀` (`lapK_one`, `lapK_two`), and their recurrence (`lapK_rec`);
* `kR_two`: `K₂ = K₀ + 2 K₁/x`;
* `hasDerivAt_kR_zero`, `hasDerivAt_mul_kR_one`: `K₀' = -K₁`, `(x K₁)' = -x K₀`;
* `mul_kR_one_bounds`: `e^(-x) ≤ x K₁(x) ≤ e^(-x)·(1 + x)`.
-/
module

public import Mathri.Special.Real.Laplace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace Mathri.Special.BesselK

open MeasureTheory Set Filter Topology Mathri.Special.Laplace

/-- `K_n x`, for `x > 0`. -/
noncomputable def kR (n : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (n * t)

/-- The moments of `e^x·K_n(x)`. -/
noncomputable def lapK (n k : ℕ) (x : ℝ) : ℝ :=
  mom (volume.restrict (Ioi (0 : ℝ))) (fun t => Real.cosh t - 1) (fun t => Real.cosh (n * t)) k x

theorem kR_eq_lap (n : ℕ) (x : ℝ) : kR n x = Real.exp (-x) * lapK n 0 x := by
  rw [kR, lapK, mom, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [show -x * Real.cosh t = -x + -x * (Real.cosh t - 1) by ring, Real.exp_add]; ring

private theorem v_nonneg (t : ℝ) : 0 ≤ Real.cosh t - 1 := sub_nonneg.2 (Real.one_le_cosh t)

private theorem sq_le_cosh (t : ℝ) : t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  have h := Real.self_le_sinh_iff.2 (abs_nonneg (t / 2))
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : Real.sinh |t / 2| ^ 2 = Real.sinh (t / 2) ^ 2 := by
    rcases abs_choice (t / 2) with h | h <;> rw [h]
    rw [Real.sinh_neg, neg_sq]
  have h3 := Real.cosh_two_mul (t / 2)
  have h4 := Real.cosh_sq (t / 2)
  rw [sq_abs, h2] at h1
  rw [show 2 * (t / 2) = t by ring] at h3
  linarith only [h1, h3, h4]

theorem lapK_ok0 {x : ℝ} (hx : 0 < x) :
    Ok (volume.restrict (Ioi (0 : ℝ))) (fun t => Real.cosh t - 1) (fun t => Real.cosh ((0 : ℕ) * t)) x where
  mv := (by fun_prop : Continuous fun t : ℝ => Real.cosh t - 1).aestronglyMeasurable
  mw := (by fun_prop : Continuous fun t : ℝ => Real.cosh ((0 : ℕ) * t)).aestronglyMeasurable
  v0 := .of_forall v_nonneg
  w0 := .of_forall fun t => (Real.cosh_pos _).le
  int := by
    refine Integrable.mono' (g := fun t => Real.exp (-(x / 2) * t ^ 2))
      (integrable_exp_neg_mul_sq (half_pos hx)).integrableOn
      (by fun_prop : Continuous fun t : ℝ => Real.cosh ((0 : ℕ) * t) * Real.exp (-x * (Real.cosh t - 1))).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [Nat.cast_zero, zero_mul, Real.cosh_zero, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (sq_le_cosh t) hx.le
    linarith only [this]

private theorem cosh_one_eq (t : ℝ) : Real.cosh ((1 : ℕ) * t) = 1 + (Real.cosh t - 1) := by
  rw [Nat.cast_one, one_mul]; ring

private theorem cosh_two_eq (t : ℝ) :
    Real.cosh ((2 : ℕ) * t) = 1 + 4 * (Real.cosh t - 1) + 2 * (Real.cosh t - 1) ^ 2 := by
  have h := Real.cosh_two_mul t
  have h4 := Real.cosh_sq t
  rw [Nat.cast_ofNat]; linear_combination h - h4

/-- The integrand of the moments of `K₀`. -/
private noncomputable def g (k : ℕ) (x t : ℝ) : ℝ := (Real.cosh t - 1) ^ k * Real.exp (-x * (Real.cosh t - 1))

private theorem g_int {x : ℝ} (hx : 0 < x) (k : ℕ) : IntegrableOn (g k x) (Ioi 0) :=
  ((lapK_ok0 (half_pos hx)).integrable (half_lt_self hx) k).congr (.of_forall fun t => by simp [g])

private theorem lapK_zero (k : ℕ) (x : ℝ) : lapK 0 k x = ∫ t in Ioi (0 : ℝ), g k x t := by
  rw [lapK, mom]; exact integral_congr_ae (.of_forall fun t => by simp [g])

private theorem comb {x : ℝ} (hx : 0 < x) (a b c : ℝ) (i j k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (a * g i x t + b * g j x t + c * g k x t) = a * lapK 0 i x + b * lapK 0 j x + c * lapK 0 k x := by
  have h1 := (g_int hx i).const_mul a
  have h2 := (g_int hx j).const_mul b
  have h3 := (g_int hx k).const_mul c
  have h4 : IntegrableOn (fun t => a * g i x t + b * g j x t) (Ioi 0) := h1.add h2
  rw [integral_add h4 h3, integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    ← lapK_zero, ← lapK_zero, ← lapK_zero]

theorem lapK_ok1 {x : ℝ} (hx : 0 < x) :
    Ok (volume.restrict (Ioi (0 : ℝ))) (fun t => Real.cosh t - 1) (fun t => Real.cosh ((1 : ℕ) * t)) x where
  mv := (lapK_ok0 hx).mv
  mw := (by fun_prop : Continuous fun t : ℝ => Real.cosh ((1 : ℕ) * t)).aestronglyMeasurable
  v0 := .of_forall v_nonneg
  w0 := .of_forall fun t => (Real.cosh_pos _).le
  int := ((g_int hx 0).add (g_int hx 1)).congr (.of_forall fun t => by
    simp only [Pi.add_apply, g, cosh_one_eq]; ring)

theorem lapK_ok2 {x : ℝ} (hx : 0 < x) :
    Ok (volume.restrict (Ioi (0 : ℝ))) (fun t => Real.cosh t - 1) (fun t => Real.cosh ((2 : ℕ) * t)) x where
  mv := (lapK_ok0 hx).mv
  mw := (by fun_prop : Continuous fun t : ℝ => Real.cosh ((2 : ℕ) * t)).aestronglyMeasurable
  v0 := .of_forall v_nonneg
  w0 := .of_forall fun t => (Real.cosh_pos _).le
  int := (((g_int hx 0).add ((g_int hx 1).const_mul 4)).add ((g_int hx 2).const_mul 2)).congr (.of_forall fun t => by
    simp only [Pi.add_apply, g, cosh_two_eq]; ring)

theorem lapK_one {x : ℝ} (hx : 0 < x) (k : ℕ) : lapK 1 k x = lapK 0 k x + lapK 0 (k + 1) x := by
  rw [lapK_zero, lapK_zero, ← integral_add (g_int hx _) (g_int hx _), lapK, mom]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [g, cosh_one_eq]; ring

theorem lapK_two {x : ℝ} (hx : 0 < x) (k : ℕ) :
    lapK 2 k x = lapK 0 k x + 4 * lapK 0 (k + 1) x + 2 * lapK 0 (k + 2) x := by
  have h := comb hx 1 4 2 k (k + 1) (k + 2)
  rw [one_mul] at h
  rw [← h, lapK, mom]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [g, cosh_two_eq]; ring

private theorem g_cont (k : ℕ) (x : ℝ) : Continuous (g k x) := by unfold g; fun_prop

private theorem sinh_le (t : ℝ) : |Real.sinh t| ≤ 1 + (Real.cosh t - 1) := by
  have h1 := Real.cosh_add_sinh t
  have h2 := Real.exp_pos t
  have h3 := (Real.sinh_lt_cosh t).le
  exact abs_le.2 ⟨by linarith only [h1, h2], by linarith only [h3]⟩

private theorem sg_int {x : ℝ} (hx : 0 < x) (k : ℕ) : IntegrableOn (fun t => Real.sinh t * g k x t) (Ioi 0) := by
  refine ((g_int hx k).add (g_int hx (k + 1))).mono' (Real.continuous_sinh.mul (g_cont k x)).aestronglyMeasurable
    (.of_forall fun t => ?_)
  have h0 : 0 ≤ g k x t := mul_nonneg (pow_nonneg (v_nonneg t) k) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_right (sinh_le t) h0).trans (le_of_eq ?_)
  simp only [Pi.add_apply, g]; ring

private theorem parts {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (h1 : IntegrableOn f (Ioi 0))
    (h2 : IntegrableOn f' (Ioi 0)) : ∫ t in Ioi (0 : ℝ), f' t = -f 0 := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => h t) h2
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun t _ => h t) h2 h1)
  rw [this, zero_sub]

private theorem g_deriv (k : ℕ) (x t : ℝ) :
    HasDerivAt (g k x) (k * (Real.cosh t - 1) ^ (k - 1) * Real.sinh t * Real.exp (-x * (Real.cosh t - 1)) -
      x * Real.sinh t * g k x t) t := by
  have hv : HasDerivAt (fun t => Real.cosh t - 1) (Real.sinh t) t := (Real.hasDerivAt_cosh t).sub_const 1
  refine ((hv.pow k).mul (hv.const_mul (-x)).exp).congr_deriv ?_
  simp only [g, Pi.pow_apply]; ring

/-- **The recurrence of the moments.** -/
theorem lapK_rec {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x * lapK 0 (k + 2) x = (k + 1 - 2 * x) * lapK 0 (k + 1) x + (2 * k + 1) * lapK 0 k x := by
  have h := parts (f := fun t => Real.sinh t * g k x t)
    (f' := fun t => (2 * k + 1) * g k x t + (k + 1 - 2 * x) * g (k + 1) x t + -x * g (k + 2) x t)
    (fun t => by
      refine ((Real.hasDerivAt_sinh t).mul (g_deriv k x t)).congr_deriv ?_
      have e : Real.sinh t ^ 2 = 2 * (Real.cosh t - 1) + (Real.cosh t - 1) ^ 2 := by
        have := Real.cosh_sq t; linear_combination -this
      simp only [g]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, zero_add]
        linear_combination (-x * Real.exp (-x * (Real.cosh t - 1))) * e
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        linear_combination ((k + 1 - x * (Real.cosh t - 1)) * (Real.cosh t - 1) ^ k *
          Real.exp (-x * (Real.cosh t - 1))) * e)
    (sg_int hx k) ((((g_int hx _).const_mul _).add ((g_int hx _).const_mul _)).add ((g_int hx _).const_mul _))
  rw [comb hx, Real.sinh_zero, zero_mul, neg_zero] at h
  linarith only [h]

/-- `K₂ = K₀ + 2 K₁/x`. -/
theorem kR_two {x : ℝ} (hx : 0 < x) : kR 2 x = kR 0 x + 2 * kR 1 x / x := by
  have h := lapK_rec hx 0
  rw [kR_eq_lap, kR_eq_lap, kR_eq_lap, lapK_two hx, lapK_one hx]
  simp only [zero_add, Nat.cast_zero, mul_zero] at h ⊢
  field_simp
  linear_combination 2 * h

theorem lapK_nonneg {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 ≤ lapK 0 k x := mom_nonneg (lapK_ok0 hx) k x

theorem hasDerivAt_lapK {x : ℝ} (hx : 0 < x) (k : ℕ) : HasDerivAt (lapK 0 k) (-lapK 0 (k + 1) x) x :=
  hasDerivAt_mom (lapK_ok0 (half_pos hx)) (half_lt_self hx) k

/-- `K₀' = -K₁`. -/
theorem hasDerivAt_kR_zero {x : ℝ} (hx : 0 < x) : HasDerivAt (kR 0) (-kR 1 x) x := by
  have a1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x :=
    (hasDerivAt_neg x).exp.congr_deriv (by ring)
  have := a1.mul (hasDerivAt_lapK hx 0)
  rw [show kR 0 = fun x => Real.exp (-x) * lapK 0 0 x from funext (kR_eq_lap 0)]
  refine this.congr_deriv ?_
  rw [kR_eq_lap, lapK_one hx]; ring

private theorem deriv_mul_K1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * (Real.exp (-x) * (lapK 0 0 x + lapK 0 1 x))) (-(x * kR 0 x)) x := by
  have a1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x :=
    (hasDerivAt_neg x).exp.congr_deriv (by ring)
  refine ((hasDerivAt_id x).mul (a1.mul ((hasDerivAt_lapK hx 0).add (hasDerivAt_lapK hx 1)))).congr_deriv ?_
  have h := lapK_rec hx 0
  simp only [zero_add, Nat.cast_zero, mul_zero] at h
  rw [kR_eq_lap]
  simp only [id, Pi.add_apply, Pi.mul_apply]
  linear_combination -Real.exp (-x) * h

/-- `(x K₁)' = -x K₀`. -/
theorem hasDerivAt_mul_kR_one {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => x * kR 1 x) (-(x * kR 0 x)) x := by
  refine (deriv_mul_K1 hx).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [kR_eq_lap, lapK_one hy]

theorem kR_zero_nonneg (x : ℝ) : 0 ≤ kR 0 x :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

theorem kR_zero_le_one {x : ℝ} (hx : 0 < x) : kR 0 x ≤ kR 1 x := by
  rw [kR_eq_lap, kR_eq_lap, lapK_one hx]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (lapK_nonneg hx 1)) (Real.exp_pos _).le

/-- **`x K₁(x)` near 0.** -/
theorem mul_kR_one_bounds {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x * kR 1 x ∧ x * kR 1 x ≤ Real.exp (-x) * (1 + x) := by
  have h := parts (f := g 0 x) (f' := fun t => -x * (Real.sinh t * g 0 x t))
    (fun t => (g_deriv 0 x t).congr_deriv (by simp [g]; ring)) (g_int hx 0) ((sg_int hx 0).const_mul _)
  rw [integral_const_mul] at h
  have g0 : g 0 x 0 = 1 := by simp [g]
  rw [g0] at h
  have i1 : IntegrableOn (fun t => Real.cosh t * g 0 x t) (Ioi 0) :=
    ((g_int hx 0).add (g_int hx 1)).congr (.of_forall fun t => by simp only [Pi.add_apply, g]; ring)
  have e1 : lapK 1 0 x = ∫ t in Ioi (0 : ℝ), Real.cosh t * g 0 x t := by
    rw [lapK, mom]; exact integral_congr_ae (.of_forall fun t => by simp only [g, Nat.cast_one, one_mul]; ring)
  have e2 : (∫ t in Ioi (0 : ℝ), Real.cosh t * g 0 x t) - ∫ t in Ioi (0 : ℝ), Real.sinh t * g 0 x t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g 0 x t := by
    rw [← integral_sub i1 (sg_int hx 0)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only; rw [← Real.cosh_sub_sinh]; ring
  have gb : ∀ t, 0 ≤ g 0 x t ∧ g 0 x t ≤ 1 := fun t => by
    simp only [g, pow_zero, one_mul]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have := mul_nonneg hx.le (v_nonneg t); linarith only [this]
  have b0 : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g 0 x t :=
    integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (gb t).1
  have b1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g 0 x t ≤ 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    refine setIntegral_mono_on ?_ (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi fun _ _ =>
      mul_le_of_le_one_right (Real.exp_pos _).le (gb _).2
    refine (integrableOn_exp_neg_Ioi 0).mono' ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).mul
      (g_cont 0 x)).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (gb t).1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (gb _).2
  have hE := Real.exp_pos (-x)
  rw [kR_eq_lap, e1]
  generalize (∫ t in Ioi (0 : ℝ), Real.cosh t * g 0 x t) = A at *
  generalize (∫ t in Ioi (0 : ℝ), Real.sinh t * g 0 x t) = B at *
  generalize (∫ t in Ioi (0 : ℝ), Real.exp (-t) * g 0 x t) = C at *
  have e3 : x * (Real.exp (-x) * A) = Real.exp (-x) + Real.exp (-x) * (x * C) := by
    linear_combination (Real.exp (-x) * x) * e2 - Real.exp (-x) * h
  have m1 : 0 ≤ x * C := mul_nonneg hx.le b0
  have m2 : x * C ≤ x := mul_le_of_le_one_right hx.le b1
  rw [e3]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hE.le m1),
    by have := mul_le_mul_of_nonneg_left m2 hE.le; linarith only [this]⟩

end Mathri.Special.BesselK
