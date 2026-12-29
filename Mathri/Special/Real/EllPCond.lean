/-
**What the parts of `Π(n, φ)` are against its derivative in `φ`**, for the promise of `ellint_3`.

- `Π(n, ·)`, a principal value or not, has the derivative `1/((1 - n sin²φ)Δ(φ))` where `n sin²φ ≠ 1` (`incP_deriv`).
- The part of the pole is at most `2 sin φ cos φ/(|1 - n sin²φ|·Δ)`, before the pole (`kA_le`) and past it (`pL_le`). So it is
  no larger than `2φ` times that derivative: near a zero of `Π`, where the parts cancel, the condition number carries their size.
- `X(N, φ) ≤ X(N, π/2)` for `0 ≤ N` (`incX_mono`).
-/
module

public import Mathri.Special.Real.EllPT
public import Mathri.Special.Real.EllPRed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Filter Topology

variable {n N m φ p L : ℝ}

/-! ## The derivative -/

/-- The integrand of `cutP` where `1 - m sin²θ` stays positive. -/
theorem cutP_int_on {ε d a b : ℝ} (e0 : 0 < ε) (d0 : 0 < d) (hd : ∀ θ ∈ Set.uIcc a b, d ≤ 1 - m * sin θ ^ 2) :
    IntervalIntegrable (fun θ => if |1 - n * sin θ ^ 2| < ε then 0 else piI n m θ) MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := (ε * √d)⁻¹)).mono_fun' ?_ (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun θ ht => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold piI
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const (by fun_prop)
  · have d1 := Real.sqrt_le_sqrt (hd θ (Set.uIoc_subset_uIcc ht))
    have d2 := Real.sqrt_pos.2 d0
    unfold piI
    beta_reduce
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (1 - m * sin θ ^ 2))]
      exact inv_anti₀ (by positivity) (mul_le_mul (not_lt.1 h) d1 d2.le (abs_nonneg _))

/-- Next to an angle off the poles the limits differ by the integral between. -/
theorem cutP_near {d' : ℝ} (d0' : 0 < d') (h0 : ∀ θ ∈ Set.uIcc 0 φ, d' ≤ 1 - m * sin θ ^ 2) (hL : Tendsto (cutP n m φ) (𝓝[>] 0) (𝓝 L)) {x d : ℝ} (d0 : 0 < d)
    (h1 : ∀ θ ∈ Set.uIcc φ x, d' ≤ 1 - m * sin θ ^ 2) (hd : ∀ θ ∈ Set.uIcc φ x, d ≤ |1 - n * sin θ ^ 2|) :
    Tendsto (cutP n m x) (𝓝[>] 0) (𝓝 (L + ∫ θ in φ..x, piI n m θ)) := by
  refine (hL.add_const _).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT d0] with ε hε
  unfold cutP
  rw [← integral_add_adjacent_intervals (cutP_int_on hε.1 d0' h0) (cutP_int_on hε.1 d0' h1)]
  congr 1
  refine integral_congr fun θ hθ => ?_
  exact (ite_eq_right (not_lt.2 (hε.2.le.trans (hd θ hθ)))).symm

/-- **The derivative in `φ`**, where `1 - m sin²θ` stays positive from 0 to `φ`. -/
theorem incP_deriv {d : ℝ} (dp : 0 < d) (hd : ∀ θ ∈ Set.uIcc 0 φ, d ≤ 1 - m * sin θ ^ 2) (hL : Tendsto (cutP n m φ) (𝓝[>] 0) (𝓝 L)) (hw : 1 - n * sin φ ^ 2 ≠ 0) :
    HasDerivAt (incP n m) (piI n m φ) φ := by
  have cw : Continuous fun θ => |1 - n * sin θ ^ 2| := by fun_prop
  have cq : Continuous fun θ => 1 - m * sin θ ^ 2 := by fun_prop
  have d0 : 0 < |1 - n * sin φ ^ 2| / 2 := half_pos (abs_pos.2 hw)
  have qφ := hd φ Set.right_mem_uIcc
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 ((cw.continuousAt.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hw)))).and
    (cq.continuousAt.eventually (lt_mem_nhds ((half_lt_self dp).trans_le qφ))))
  have near : ∀ x ∈ Metric.ball φ δ, ∀ θ ∈ Set.uIcc φ x, |1 - n * sin φ ^ 2| / 2 ≤ |1 - n * sin θ ^ 2| ∧ d / 2 ≤ 1 - m * sin θ ^ 2 := fun x hx θ hθ =>
    have := hδ θ ((convex_ball φ δ).ordConnected.uIcc_subset (Metric.mem_ball_self δ0) hx hθ)
    ⟨this.1.le, this.2.le⟩
  have ca : ContinuousAt (piI n m) φ := by
    unfold piI
    exact ContinuousAt.inv₀ (by fun_prop) (mul_ne_zero hw (Real.sqrt_pos.2 (dp.trans_le qφ)).ne')
  have d' : HasDerivAt (fun x => L + ∫ θ in φ..x, piI n m θ) (piI n m φ) φ := by
    refine HasDerivAt.const_add L (integral_hasDerivAt_right IntervalIntegrable.refl ?_ ca)
    refine ContinuousAt.stronglyMeasurableAtFilter (s := {θ | (1 - n * sin θ ^ 2) * √(1 - m * sin θ ^ 2) ≠ 0})
      (isOpen_ne_fun (by fun_prop) continuous_const) (fun θ h => ?_) φ (mul_ne_zero hw (Real.sqrt_pos.2 (dp.trans_le qφ)).ne')
    unfold piI; exact ContinuousAt.inv₀ (by fun_prop) h
  refine d'.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds φ δ0] with x hx
  exact incP_eq (cutP_near (half_pos dp) (fun θ h => (half_le_self dp.le).trans (hd θ h)) hL d0 (fun θ h => (near x hx θ h).2) (fun θ h => (near x hx θ h).1))

/-! ## The part of the pole -/

theorem dl_le_pN (m0 : 0 ≤ m) (hn : 1 ≤ n) (θ : ℝ) : 1 - m * sin θ ^ 2 ≤ 1 - m / n * sin θ ^ 2 := by
  have := mul_le_mul_of_nonneg_right (div_le_self m0 hn) (sq_nonneg (sin θ))
  linarith only [this]

/-- Before the pole. -/
theorem kA_le (hn : 1 ≤ n) (N1 : m / n < 1) (hb : n * sin φ ^ 2 < 1) (h : Ang m φ) (c : 0 < cos φ) :
    kA (-((n - 1) * (1 - m / n))) (tT m φ) ≤ sin φ * cos φ / ((1 - n * sin φ ^ 2) * dl m φ) := by
  have n0 : 0 < n := by linarith only [hn]
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 h.d
  have hD : dl m φ ^ 2 = 1 - m * sin φ ^ 2 := Real.sq_sqrt h.d.le
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])
  have w0 : 0 < 1 - n * sin φ ^ 2 := by linarith only [hb]
  have y1 := dl_le_pN h.m0 hn φ
  have y0 : 0 < 1 - m / n * sin φ ^ 2 := h.d.trans_le y1
  have t0 : 0 ≤ tT m φ := div_nonneg s0 (by positivity)
  have K0 : 0 ≤ (n - 1) * (1 - m / n) := mul_nonneg (by linarith only [hn]) (by linarith only [N1])
  have e := tT_k n0.ne' h c
  have kp : 0 < 1 + -((n - 1) * (1 - m / n)) * tT m φ ^ 2 := by rw [e]; positivity
  have b : kA (-((n - 1) * (1 - m / n))) (tT m φ) ≤ tT m φ * (1 + -((n - 1) * (1 - m / n)) * tT m φ ^ 2)⁻¹ := by
    have c1 : IntervalIntegrable (fun u : ℝ => (1 + -((n - 1) * (1 - m / n)) * u ^ 2)⁻¹) MeasureTheory.volume 0 (tT m φ) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_)
      rw [Set.uIcc_of_le t0] at hu
      exact (kA_pos kp hu).ne'
    have := integral_mono_on t0 c1 (intervalIntegrable_const (c := (1 + -((n - 1) * (1 - m / n)) * tT m φ ^ 2)⁻¹)) fun u hu => by
      refine inv_anti₀ kp ?_
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) K0
      linarith only [this]
    rw [integral_const, smul_eq_mul, sub_zero] at this
    exact this
  refine b.trans ?_
  rw [e, inv_div]
  unfold tT
  rw [show sin φ / (dl m φ * cos φ) * ((dl m φ * cos φ) ^ 2 / ((1 - n * sin φ ^ 2) * (1 - m / n * sin φ ^ 2))) =
    sin φ * cos φ * dl m φ / ((1 - n * sin φ ^ 2) * (1 - m / n * sin φ ^ 2)) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left (hD.le.trans y1) (by positivity : 0 ≤ sin φ * cos φ * (1 - n * sin φ ^ 2))
  linarith only [this]

/-- Past the pole. -/
theorem pL_le (h : PVd n m p φ) : 0 ≤ pL m p φ ∧ pL m p φ ≤ 2 * (sin φ * cos φ / ((n * sin φ ^ 2 - 1) * dl m φ)) := by
  have n0 : 0 < n := by linarith only [h.n1]
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 h.q
  have hD : dl m φ ^ 2 = 1 - m * sin φ ^ 2 := Real.sq_sqrt h.q.le
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.φ0 (by linarith only [h.φ1, pi_pos])
  have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := φ) (by linarith only [h.φ0, pi_pos]) h.φ1
  have p0 := h.p0
  have w0 : 0 < n * sin φ ^ 2 - 1 := by linarith only [h.x]
  have s1 : 0 < sin φ := by
    rcases s0.lt_or_eq with q | q
    · exact q
    · have := h.x; rw [← q] at this; norm_num at this
  have y1 := dl_le_pN h.m0 h.n1.le φ
  have y0 : 0 < 1 - m / n * sin φ ^ 2 := h.q.trans_le y1
  have uv := pU_pV n0 h.hp h.q
  have a0 : 0 ≤ dl m φ * cos φ := mul_nonneg D0.le c0
  have b0 : 0 < p * sin φ := mul_pos p0 s1
  unfold pL
  have eU : pU m p φ = dl m φ * cos φ + p * sin φ := rfl
  have eV : pV m p φ = dl m φ * cos φ - p * sin φ := rfl
  rw [eU, eV] at uv ⊢
  generalize ha : dl m φ * cos φ = a at *
  generalize hb : p * sin φ = b at *
  have ab : a < b := by
    by_contra q
    have := mul_nonneg (by linarith only [a0, b0] : 0 ≤ a + b) (by linarith only [not_lt.1 q] : 0 ≤ a - b)
    rw [uv] at this
    have k := mul_pos w0 y0
    linarith only [this, k]
  have v0 : 0 < b - a := by linarith only [ab]
  have u0 : 0 < a + b := by linarith only [a0, b0]
  have l : log (a + b) - log (a - b) = log ((a + b) / (b - a)) := by
    rw [show a - b = -(b - a) by ring, log_neg_eq_log, log_div u0.ne' v0.ne']
  have r1 : 1 ≤ (a + b) / (b - a) := (one_le_div v0).2 (by linarith only [a0])
  rw [l]
  refine ⟨div_nonneg (log_nonneg r1) (by positivity), ?_⟩
  have l1 := log_le_sub_one_of_pos (one_pos.trans_le r1)
  have e1 : (a + b) / (b - a) - 1 = 2 * a * (a + b) / ((n * sin φ ^ 2 - 1) * (1 - m / n * sin φ ^ 2)) := by
    rw [div_sub_one v0.ne', div_eq_div_iff v0.ne' (by positivity)]
    linear_combination (2 * a) * uv
  rw [e1] at l1
  have l2 : 2 * a * (a + b) / ((n * sin φ ^ 2 - 1) * (1 - m / n * sin φ ^ 2)) ≤
      2 * a * (2 * b) / ((n * sin φ ^ 2 - 1) * (1 - m / n * sin φ ^ 2)) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ab]) (by linarith only [a0])) (by positivity)
  refine (div_le_div_of_nonneg_right (l1.trans l2) (by positivity)).trans ?_
  rw [← hb]
  rw [show 2 * a * (2 * (p * sin φ)) / ((n * sin φ ^ 2 - 1) * (1 - m / n * sin φ ^ 2)) / (2 * p) =
    2 * (a * sin φ / ((n * sin φ ^ 2 - 1) * (1 - m / n * sin φ ^ 2))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← ha, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left (hD.le.trans y1) (by positivity : 0 ≤ sin φ * cos φ * (n * sin φ ^ 2 - 1))
  linarith only [this]

/-! ## The part without a pole -/

theorem incX_mono (N0 : 0 ≤ N) (hN : N < 1) (h : Ang m φ) {r : ℝ} (r0 : 0 ≤ r) (h1 : r ≤ φ) : 0 ≤ incX N m r ∧ incX N m r ≤ incX N m φ := by
  have p : ∀ θ ∈ Set.Icc 0 φ, 0 ≤ N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ := fun θ _ => by
    have := mul_le_mul_of_nonneg_left (sin_sq_le_one θ) N0
    have : 0 ≤ 1 - N * sin θ ^ 2 := by linarith only [this, hN]
    positivity
  have i := incX_integrable hN h
  have i1 : IntervalIntegrable _ MeasureTheory.volume 0 r := i.mono_set (by rw [Set.uIcc_of_le r0, Set.uIcc_of_le h.p0]; exact Set.Icc_subset_Icc le_rfl h1)
  have i2 : IntervalIntegrable _ MeasureTheory.volume r φ := i.mono_set (by rw [Set.uIcc_of_le h1, Set.uIcc_of_le h.p0]; exact Set.Icc_subset_Icc r0 le_rfl)
  have a := integral_nonneg (μ := MeasureTheory.volume) r0 fun θ ht => p θ ⟨ht.1, ht.2.trans h1⟩
  have b := integral_nonneg (μ := MeasureTheory.volume) h1 fun θ ht => p θ ⟨r0.trans ht.1, ht.2⟩
  have e := integral_add_adjacent_intervals i1 i2
  unfold incX
  exact ⟨a, by linarith only [b, e]⟩

end Mathri.Real
