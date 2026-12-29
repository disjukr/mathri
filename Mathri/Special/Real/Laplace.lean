/-
A Laplace transform `L x = ∫ w·e^(-x v) dμ` with `v, w ≥ 0`: its moments `mom k x = ∫ v^k·w·e^(-x v) dμ`, Taylor's
polynomial about `c` with the bound `(|z|/η)^N·L(c - |z| - η)` of the rest (`lap_taylor`), from `v^N/N! ≤ η^-N·e^(ηv)`, and
the derivative (`hasDerivAt_mom`).
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathri.Real.ErfcxTay

@[expose] public section

namespace Mathri.Special.Laplace

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v w : Ω → ℝ}

/-- The moments. -/
noncomputable def mom (μ : Measure Ω) (v w : Ω → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∫ t, v t ^ k * w t * Real.exp (-x * v t) ∂μ

/-- What the transform needs: nonnegative, measurable, and finite at `x₀`. -/
structure Ok (μ : Measure Ω) (v w : Ω → ℝ) (x₀ : ℝ) : Prop where
  mv : AEStronglyMeasurable v μ
  mw : AEStronglyMeasurable w μ
  v0 : ∀ᵐ t ∂μ, 0 ≤ v t
  w0 : ∀ᵐ t ∂μ, 0 ≤ w t
  int : Integrable (fun t => w t * Real.exp (-x₀ * v t)) μ

/-- `v^k ≤ k!/η^k·e^(ηv)`. -/
theorem pow_le_exp {η u : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k ≤ k.factorial / η ^ k * Real.exp (η * u) := by
  have h := Real.pow_div_factorial_le_exp (η * u) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h]

theorem Ok.meas {x₀ : ℝ} (h : Ok μ v w x₀) (k : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun t => v t ^ k * w t * Real.exp (-x * v t)) μ :=
  ((h.mv.pow k).mul h.mw).mul (Real.continuous_exp.comp_aestronglyMeasurable (h.mv.const_mul (-x)))

theorem Ok.integrable {x₀ x : ℝ} (h : Ok μ v w x₀) (hx : x₀ < x) (k : ℕ) :
    Integrable (fun t => v t ^ k * w t * Real.exp (-x * v t)) μ := by
  refine (h.int.const_mul (k.factorial / (x - x₀) ^ k)).mono' (h.meas k x) ?_
  filter_upwards [h.v0, h.w0] with t h1 h2
  have h3 := pow_le_exp (sub_pos.2 hx) h1 k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e : Real.exp (-x₀ * v t) = Real.exp ((x - x₀) * v t) * Real.exp (-x * v t) := by
    rw [← Real.exp_add]; congr 1; ring
  have := mul_le_mul_of_nonneg_right h3 (mul_nonneg h2 (Real.exp_pos (-x * v t)).le)
  rw [e]; linarith only [this]

theorem Ok.mono {x₀ x₁ : ℝ} (h : Ok μ v w x₀) (hx : x₀ ≤ x₁) : Ok μ v w x₁ := by
  rcases hx.eq_or_lt with rfl | hx
  · exact h
  · exact ⟨h.mv, h.mw, h.v0, h.w0, by simpa using h.integrable hx 0⟩

theorem mom_nonneg {x₀ : ℝ} (h : Ok μ v w x₀) (k : ℕ) (x : ℝ) : 0 ≤ mom μ v w k x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [h.v0, h.w0] with t h1 h2
  simp only [Pi.zero_apply]; positivity

/-- **Taylor's polynomial about `c`.** -/
theorem lap_taylor {c z ρ η : ℝ} (hη : 0 < η) (hz : |z| ≤ ρ) (h : Ok μ v w (c - ρ - η)) (N : ℕ) :
    |mom μ v w 0 (c + z) - ∑ k ∈ range N, (-1) ^ k * mom μ v w k c / k.factorial * z ^ k| ≤
      (|z| / η) ^ N * mom μ v w 0 (c - ρ - η) := by
  have hz' := abs_le.1 hz
  have hz0 := abs_nonneg z
  have i0 := h.integrable (x := c + z) (by linarith only [hz', hη]) 0
  have ik : ∀ k ∈ range N, Integrable (fun t => (-z) ^ k / k.factorial * (v t ^ k * w t * Real.exp (-c * v t))) μ :=
    fun k _ => (h.integrable (by linarith only [hz, hz0, hη]) k).const_mul _
  have e1 : ∑ k ∈ range N, (-1) ^ k * mom μ v w k c / k.factorial * z ^ k =
      ∫ t, ∑ k ∈ range N, (-z) ^ k / k.factorial * (v t ^ k * w t * Real.exp (-c * v t)) ∂μ := by
    rw [integral_finsetSum _ ik]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← mom, neg_pow z k]; ring
  have i1 : Integrable (fun t => v t ^ 0 * w t * Real.exp (-(c - ρ - η) * v t)) μ := by simpa using h.int
  rw [e1, mom, ← integral_sub i0 (integrable_finsetSum _ ik), mom, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ (i1.const_mul _) ?_)
  · exact (i0.sub (integrable_finsetSum _ ik)).abs
  filter_upwards [h.v0, h.w0] with t h1 h2
  have k1 := Mathri.Real.abs_exp_sub_sum_le (-z * v t) N
  have k2 := pow_le_exp hη h1 N
  have e2 : v t ^ 0 * w t * Real.exp (-(c + z) * v t) -
      ∑ k ∈ range N, (-z) ^ k / k.factorial * (v t ^ k * w t * Real.exp (-c * v t)) =
      w t * Real.exp (-c * v t) * (Real.exp (-z * v t) - ∑ k ∈ range N, (-z * v t) ^ k / k.factorial) := by
    rw [mul_sub, mul_sum, pow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 1
    · congr 2; ring
    · exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have h3 : 0 ≤ w t * Real.exp (-c * v t) := mul_nonneg h2 (Real.exp_pos _).le
  rw [e2, abs_mul, abs_of_nonneg h3, pow_zero, one_mul]
  have e3 : |-z * v t| = |z| * v t := by rw [abs_mul, abs_neg, abs_of_nonneg h1]
  rw [e3] at k1
  have k3 : (|z| * v t) ^ N / N.factorial * Real.exp (|z| * v t) ≤
      (|z| / η) ^ N * (Real.exp (η * v t) * Real.exp (|z| * v t)) := by
    rw [mul_pow, div_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left k2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have k4 : Real.exp (η * v t) * Real.exp (|z| * v t) * Real.exp (-c * v t) ≤ Real.exp (-(c - ρ - η) * v t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hz h1
    linarith only [this]
  have k5 := mul_le_mul_of_nonneg_left (k1.trans k3) h3
  have k6 := mul_le_mul_of_nonneg_left k4 (mul_nonneg (by positivity : 0 ≤ (|z| / η) ^ N) h2)
  refine k5.trans (le_trans (le_of_eq ?_) (k6.trans (le_of_eq ?_))) <;> ring

/-- **The derivative.** -/
theorem hasDerivAt_mom {x₀ x : ℝ} (h : Ok μ v w x₀) (hx : x₀ < x) (k : ℕ) :
    HasDerivAt (mom μ v w k) (-mom μ v w (k + 1) x) x := by
  have hm : x₀ < (x₀ + x) / 2 := by linarith only [hx]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x) (s := Set.Ioi ((x₀ + x) / 2))
    (F := fun y t => v t ^ k * w t * Real.exp (-y * v t))
    (F' := fun y t => -(v t ^ (k + 1) * w t * Real.exp (-y * v t)))
    (bound := fun t => v t ^ (k + 1) * w t * Real.exp (-((x₀ + x) / 2) * v t))
    (Ioi_mem_nhds (by linarith only [hx])) (.of_forall fun y => h.meas k y) (h.integrable hx k) (h.meas (k + 1) x).neg
    (by
      filter_upwards [h.v0, h.w0] with t h1 h2 y hy
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := mul_le_mul_of_nonneg_right (Set.mem_Ioi.1 hy).le h1
      linarith only [this])
    (h.integrable hm (k + 1))
    (.of_forall fun t y _ => by
      have := (((hasDerivAt_id y).neg.mul_const (v t)).exp.const_mul (v t ^ k * w t))
      simp only [id, Pi.neg_apply] at this
      exact this.congr_deriv (by ring))
  exact key.2.congr_deriv (integral_neg _)

/-- The transform decreases. -/
theorem mom_anti {x₀ x y : ℝ} (h : Ok μ v w x₀) (hx : x₀ < x) (hxy : x ≤ y) (k : ℕ) :
    mom μ v w k y ≤ mom μ v w k x := by
  refine integral_mono_ae (h.integrable (hx.trans_le hxy) k) (h.integrable hx k) ?_
  filter_upwards [h.v0, h.w0] with t h1 h2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := mul_le_mul_of_nonneg_right hxy h1
  linarith only [this]

end Mathri.Special.Laplace
