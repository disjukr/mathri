/-
`(1 + w·t)^(-1/2)` for a complex `w` off the negative axis and real `t ≥ 0`, and its integral with a Gaussian weight:

* `cpow_rest`: `|(1 + iy)^(-1/2) - Σ_{k<N} b_k·(-iy)^k| ≤ b_N·y^N` for `y ≥ 0`, `b_k` the binomials of
  `Mathri.Special.SqrtSer.bin`;
* `gF i w = ∫₀^∞ u^(2i)·(1 + w·u²)^(-1/2)·e^(-u²/2) du` is differentiable in `w` (`gF_diff`), and at `w = ia`, `a ≥ 0`, it is
  its asymptotic series up to the first term left out (`gF_ser`).
-/
module

public import Mathri.Special.Real.SqrtSer
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Mathri.Special.BesselJ

open Complex MeasureTheory Set Filter Topology Finset Mathri.Special.SqrtSer

/-- `p(p + 1)…(p + k - 1)/k!`. -/
noncomputable def rf (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => rf p k * (p + k) / (k + 1)

theorem rf_succ (p : ℝ) (k : ℕ) : (k + 1) * rf p (k + 1) = p * rf (p + 1) k := by
  induction k with
  | zero => simp [rf]
  | succ k ih =>
    rw [rf]; rw [rf] at ih ⊢
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ h1] at ih
    rw [rf, mul_div_cancel₀ _ h2, ih]; push_cast; field_simp; ring

theorem rf_nonneg {p : ℝ} (hp : 0 ≤ p) : ∀ k, 0 ≤ rf p k
  | 0 => zero_le_one
  | k + 1 => by have := rf_nonneg hp k; rw [rf]; positivity

theorem rf_half (k : ℕ) : rf (1 / 2) k = bin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rf, ih, bin]; field_simp; ring

private theorem one_add_slit (y : ℝ) : 1 + I * y ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; simp

private theorem rest_deriv (p : ℝ) (N : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (1 + I * y) ^ (-p : ℂ) - ∑ k ∈ range (N + 1), (rf p k : ℂ) * (-I * y) ^ k)
      (-I * p * ((1 + I * y) ^ (-(p + 1 : ℝ) : ℂ) - ∑ k ∈ range N, (rf (p + 1) k : ℂ) * (-I * y) ^ k)) y := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + I * z) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).const_mul I).const_add 1
  have h2 := (h1.cpow_const (c := (-p : ℂ)) (one_add_slit y)).comp_ofReal
  have h3 : ∀ k : ℕ, HasDerivAt (fun y : ℝ => (rf p k : ℂ) * (-I * (y : ℂ)) ^ k)
      ((rf p k : ℂ) * (k * (-I * y) ^ (k - 1) * -I)) y := fun k => by
    have h4 : HasDerivAt (fun z : ℂ => -I * z) (-I) (y : ℂ) := by simpa using (hasDerivAt_id (y : ℂ)).const_mul (-I)
    exact ((h4.fun_pow k).const_mul (rf p k : ℂ)).comp_ofReal
  refine (h2.sub (HasDerivAt.fun_sum fun k _ => h3 k)).congr_deriv ?_
  rw [sum_range_succ', mul_sub, mul_sum]
  congr 1
  · push_cast; rw [show -(p : ℂ) - 1 = -(p + 1) by ring]; ring
  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    have := rf_succ p k
    have e : ((k : ℂ) + 1) * rf p (k + 1) = p * rf (p + 1) k := by exact_mod_cast this
    rw [Nat.add_sub_cancel]; push_cast; linear_combination (-I * (-I * y) ^ k) * e

theorem rest_le (N : ℕ) : ∀ (p : ℝ), 0 ≤ p → ∀ y : ℝ, 0 ≤ y →
    ‖(1 + I * y) ^ (-p : ℂ) - ∑ k ∈ range N, (rf p k : ℂ) * (-I * y) ^ k‖ ≤ rf p N * y ^ N := by
  induction N with
  | zero =>
    intro p hp y hy
    rw [range_zero, sum_empty, sub_zero, pow_zero, mul_one, rf, show (-p : ℂ) = ((-p : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith only [hp])
    refine le_trans ?_ (abs_re_le_norm _)
    simp
  | succ N ih =>
    intro p hp y hy
    have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => rf p (N + 1) * t ^ (N + 1)) (p * (rf (p + 1) N * t ^ N)) t := fun t => by
      refine ((hasDerivAt_pow (N + 1) t).const_mul _).congr_deriv ?_
      rw [Nat.add_sub_cancel, ← mul_assoc p, ← rf_succ]; push_cast; ring
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (fun t _ => (rest_deriv p N t).continuousAt.continuousWithinAt) (fun t _ => (rest_deriv p N t).hasDerivWithinAt)
      ?_ hB (fun t ht => ?_) ⟨hy, le_rfl⟩
    · rw [sum_range_succ']; simp [rf]
    · rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (ih (p + 1) (by linarith only [hp]) t ht.1) hp

/-- **The binomial series on the imaginary axis.** -/
theorem cpow_rest (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖(1 + I * y) ^ (-(1 / 2) : ℂ) - ∑ k ∈ range N, (bin k : ℂ) * (-I * y) ^ k‖ ≤ bin N * y ^ N := by
  have h := rest_le N (1 / 2) (by norm_num) y hy
  simp only [rf_half] at h
  push_cast at h
  exact h

/-! ## The integral -/

/-- `∫₀^∞ u^(2i)·(1 + w·u²)^(-1/2)·e^(-u²/2) du`. -/
noncomputable def gF (i : ℕ) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (1 + w * (u ^ 2 : ℝ)) ^ (-(1 / 2) : ℂ) * ((u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)

theorem mem_slit {w : ℂ} (hw : w ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) : 1 + w * (t : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  rcases ht.eq_or_lt with rfl | ht
  · left; simp
  rcases hw with h | h
  · left
    have := mul_pos h ht
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; linarith only [this]
  · right; simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    simpa using ⟨h, ht.ne'⟩

/-- `1 + wt` stays away from 0, for `w` near `w₀` and all `t`. -/
private theorem away {w₀ : ℂ} (hw : w₀ ∈ slitPlane) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 w₀, w ∈ slitPlane ∧ ∀ t : ℝ, 0 ≤ t → δ ≤ ‖1 + w * (t : ℂ)‖ := by
  -- with `s² = w₀`, `Re s > 0`, both `1/s` and `w/s` have positive real parts
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℂ, 0 < s.re ∧ s * s = w₀ := by
    refine ⟨w₀ ^ (1 / 2 : ℂ), ?_, ?_⟩
    · have h0 := slitPlane_ne_zero hw
      rw [cpow_def_of_ne_zero h0, exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have e : (log w₀ * (1 / 2)).im = arg w₀ / 2 := by simp [log_im]; ring
      have a1 := neg_pi_lt_arg w₀
      have a2 := (arg_le_pi w₀).lt_of_ne (mem_slitPlane_iff_arg.1 hw).1
      rw [e]; constructor <;> linarith only [a1, a2]
    · rw [← cpow_add _ _ (slitPlane_ne_zero hw)]; norm_num
  have s0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have ns : 0 < ‖s‖ := norm_pos_iff.2 s0
  have h1 : 0 < (1 / s).re := by
    rw [one_div, inv_re]; exact div_pos hs (normSq_pos.2 s0)
  have hc : ∀ᶠ w in 𝓝 w₀, 0 < (w / s).re := by
    have : ContinuousAt (fun w : ℂ => (w / s).re) w₀ := by fun_prop
    refine this.eventually (lt_mem_nhds ?_)
    change 0 < (w₀ / s).re
    rw [← hsw, mul_div_assoc, div_self s0, mul_one]; exact hs
  refine ⟨(1 / s).re * ‖s‖, by positivity, ?_⟩
  filter_upwards [hc, isOpen_slitPlane.mem_nhds hw] with w h2 h3
  refine ⟨h3, fun t ht => ?_⟩
  have e : 1 + w * (t : ℂ) = (1 / s + w / s * t) * s := by field_simp
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (re_le_norm _)) ns.le
  have := mul_nonneg h2.le ht
  rw [add_re, re_mul_ofReal]; linarith only [this]

private theorem wt_meas (w : ℂ) (p : ℂ) (i : ℕ) : AEStronglyMeasurable
    (fun u : ℝ => (1 + w * (u ^ 2 : ℝ)) ^ p * ((u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := by
  refine Measurable.aestronglyMeasurable ?_
  fun_prop

/-- The integrand is integrable. -/
theorem gF_int {w : ℂ} (hw : w ∈ slitPlane) (i : ℕ) : IntegrableOn
    (fun u : ℝ => (1 + w * (u ^ 2 : ℝ)) ^ (-(1 / 2) : ℂ) * ((u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨δ, hδ, h⟩ := away hw
  have h := h.self_of_nhds.2
  refine ((gM_int (2 * i)).const_mul (δ ^ (-(1 / 2) : ℝ))).mono' (wt_meas w _ i) (.of_forall fun u => ?_)
  have hu : 0 ≤ u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) := by rw [pow_mul]; positivity
  rw [norm_mul, norm_real, Real.norm_of_nonneg hu, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ (h _ (sq_nonneg u)) (by norm_num)) hu

theorem gF_diff (i : ℕ) : DifferentiableOn ℂ (gF i) slitPlane := by
  intro w₀ hw
  obtain ⟨δ, hδ, h⟩ := away hw
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℂ)
    (F := fun w (u : ℝ) => (1 + w * (u ^ 2 : ℝ)) ^ (-(1 / 2) : ℂ) * ((u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ))
    (F' := fun w (u : ℝ) => -(1 / 2) * ((1 + w * (u ^ 2 : ℝ)) ^ (-(3 / 2) : ℂ) * ((u ^ (2 * (i + 1)) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)))
    (bound := fun u : ℝ => 1 / 2 * (δ ^ (-(3 / 2) : ℝ) * (u ^ (2 * (i + 1)) * Real.exp (-(u ^ 2 / 2)))))
    (x₀ := w₀) h (.of_forall fun w => wt_meas w _ i) (gF_int hw i) ((wt_meas w₀ _ (i + 1)).const_mul _)
    (.of_forall fun u w hw' => ?_) (((gM_int (2 * (i + 1))).const_mul _).const_mul _) (.of_forall fun u w hw' => ?_)
  · exact k.2.differentiableAt.differentiableWithinAt
  · have hu : 0 ≤ u ^ (2 * (i + 1)) * Real.exp (-(u ^ 2 / 2)) := by rw [pow_mul]; positivity
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hu, show (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
      show ‖(-(1 / 2) : ℂ)‖ = 1 / 2 by rw [norm_neg]; norm_num]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hδ (hw'.2 _ (sq_nonneg u)) (by norm_num)) hu) (by norm_num)
  · have h1 : HasDerivAt (fun w : ℂ => 1 + w * ((u ^ 2 : ℝ) : ℂ)) ((u ^ 2 : ℝ) : ℂ) w := by
      have := ((hasDerivAt_id w).mul_const ((u ^ 2 : ℝ) : ℂ)).const_add 1
      rw [one_mul] at this; exact this
    refine ((h1.cpow_const (c := (-(1 / 2) : ℂ)) (mem_slit hw'.1 (sq_nonneg u))).mul_const _).congr_deriv ?_
    rw [show (-(1 / 2) : ℂ) - 1 = -(3 / 2) by norm_num]; push_cast; ring

/-- **The asymptotic series.** -/
theorem gF_ser (i N : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖gF i (I * a) - ∑ k ∈ range N, (bin k : ℂ) * (-I * a) ^ k * gM (k + i)‖ ≤ bin N * a ^ N * gM (N + i) := by
  have hw : I * (a : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; right; simpa using ha.ne'
  have c : ∀ k, IntegrableOn (fun u : ℝ => (bin k : ℂ) * (-I * a) ^ k * ((u ^ (2 * (k + i)) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)) (Ioi 0) :=
    fun k => ((gM_int (2 * (k + i))).ofReal (𝕜 := ℂ)).const_mul _
  have e1 : ∑ k ∈ range N, (bin k : ℂ) * (-I * a) ^ k * gM (k + i) =
      ∫ u in Ioi (0 : ℝ), ∑ k ∈ range N, (bin k : ℂ) * (-I * a) ^ k * ((u ^ (2 * (k + i)) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [integral_finsetSum _ fun k _ => c k]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, gM]
    exact congrArg _ (integral_ofReal (𝕜 := ℂ)).symm
  rw [e1, gF, ← integral_sub (gF_int hw i) (integrable_finsetSum _ fun k _ => c k), gM, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((gM_int (2 * (N + i))).const_mul _) (.of_forall fun u => ?_)
  have h := cpow_rest N (y := a * u ^ 2) (by positivity)
  have hu : 0 ≤ u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) := by rw [pow_mul]; positivity
  have e2 : (1 + I * (a : ℂ) * ((u ^ 2 : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) * ((u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) -
      ∑ k ∈ range N, (bin k : ℂ) * (-I * a) ^ k * ((u ^ (2 * (k + i)) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) =
      ((1 + I * ((a * u ^ 2 : ℝ) : ℂ)) ^ (-(1 / 2) : ℂ) - ∑ k ∈ range N, (bin k : ℂ) * (-I * ((a * u ^ 2 : ℝ) : ℂ)) ^ k) *
        ((u ^ (2 * i) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [sub_mul, sum_mul]
    congr 1
    · push_cast; ring_nf
    · refine sum_congr rfl fun k _ => ?_
      push_cast; rw [mul_add, pow_add, pow_mul, ← mul_assoc (-I), mul_pow (-I * (a : ℂ))]; ring
  rw [e2, norm_mul, norm_real, Real.norm_of_nonneg hu]
  refine (mul_le_mul_of_nonneg_right h hu).trans (le_of_eq ?_)
  rw [mul_pow, mul_add 2, pow_add, pow_mul]; ring

end Mathri.Special.BesselJ
