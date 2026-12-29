/-
`√x·e^x·K_n(x)` by its asymptotic series, with a bound of the rest that needs no large `x`. With `q = sinh²(t/2)` and
`u = 2√x·sinh(t/2)`, `√x·∫ q^i·e^(-2xq) dt` is `∫₀^∞ q^i·(1 + q)^(-1/2)·e^(-u²/2) du`, `q = u²/(4x)`; the series of the
root gives (`lapK_ser`)

    √x·lapK 0 i x/2^i = Σ_{k<N} (-1)^k·b_k·gM(k+i)/(4x)^(k+i) + R,  |R| ≤ b_N·gM(N+i)/(4x)^(N+i).
-/
module

public import Mathri.Special.BesselK.Int
public import Mathri.Special.Real.SqrtSer
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Mathri.Special.BesselK

open MeasureTheory Set Filter Topology Mathri.Special.Laplace Mathri.Special.SqrtSer

/-- `q = sinh²(t/2)`. -/
private noncomputable def q (t : ℝ) : ℝ := Real.sinh (t / 2) ^ 2

private theorem q_eq (t : ℝ) : q t = (Real.cosh t - 1) / 2 := by
  have h3 := Real.cosh_two_mul (t / 2)
  have h4 := Real.cosh_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h3
  rw [q]; linarith only [h3, h4]

private theorem root_eq (t : ℝ) : √(1 + q t) = Real.cosh (t / 2) := by
  rw [q, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]

private theorem m_int {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t => q t ^ k * Real.exp (-(2 * x * q t))) (Ioi 0) := by
  refine (((lapK_ok0 (half_pos hx)).integrable (half_lt_self hx) k).const_mul (1 / 2 ^ k)).congr (.of_forall fun t => ?_)
  simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, mul_one]
  rw [q_eq, div_pow, show -(2 * x * ((Real.cosh t - 1) / 2)) = -x * (Real.cosh t - 1) by ring]; ring

private theorem m_eq {x : ℝ} (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), q t ^ k * Real.exp (-(2 * x * q t)) = lapK 0 k x / 2 ^ k := by
  rw [lapK, mom, ← integral_div]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, mul_one]
  rw [q_eq, div_pow, show -(2 * x * ((Real.cosh t - 1) / 2)) = -x * (Real.cosh t - 1) by ring]; ring

private theorem ch_int {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t => Real.cosh (t / 2) * (q t ^ k * Real.exp (-(2 * x * q t)))) (Ioi 0) := by
  have hc : Continuous fun t => Real.cosh (t / 2) * (q t ^ k * Real.exp (-(2 * x * q t))) := by unfold q; fun_prop
  refine ((m_int hx k).add (m_int hx (k + 1))).mono' hc.aestronglyMeasurable (.of_forall fun t => ?_)
  have h0 : 0 ≤ q t := sq_nonneg _
  have h1 : 0 ≤ q t ^ k * Real.exp (-(2 * x * q t)) := by positivity
  have h2 : Real.cosh (t / 2) ≤ 1 + q t := by
    rw [← root_eq]; exact Real.sqrt_le_iff.2 ⟨by linarith only [h0], by nlinarith only [h0]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, abs_of_pos (Real.cosh_pos _)]
  refine (mul_le_mul_of_nonneg_right h2 h1).trans (le_of_eq ?_)
  simp only [Pi.add_apply]; ring

/-- The substitution `u = 2√x·sinh(t/2)`. -/
private theorem subst_u {x : ℝ} (hx : 0 < x) (k : ℕ) :
    √x * ∫ t in Ioi (0 : ℝ), Real.cosh (t / 2) * (q t ^ k * Real.exp (-(2 * x * q t))) = gM k / (4 * x) ^ k := by
  have hs := Real.sqrt_pos.2 hx
  have hsq := Real.sq_sqrt hx.le
  let f : ℝ → ℝ := fun t => 2 * √x * Real.sinh (t / 2)
  have hf : ∀ t, HasDerivAt f (√x * Real.cosh (t / 2)) t := fun t =>
    ((((hasDerivAt_id t).div_const 2).sinh).const_mul (2 * √x)).congr_deriv (by simp only [id]; ring)
  have e : ∀ t, ((fun u : ℝ => u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) ∘ f) t * (√x * Real.cosh (t / 2)) =
      √x * (4 * x) ^ k * (Real.cosh (t / 2) * (q t ^ k * Real.exp (-(2 * x * q t)))) := fun t => by
    have : f t ^ 2 = 4 * x * q t := by simp only [f, q]; rw [mul_pow, mul_pow, hsq]; ring
    simp only [Function.comp]
    rw [pow_mul, this, mul_pow, show 4 * x * q t / 2 = 2 * x * q t by ring]; ring
  have hft : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun t => √x * t) ?_ (tendsto_id.const_mul_atTop hs)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := Real.self_le_sinh_iff.2 (by linarith only [ht] : 0 ≤ t / 2)
    have := mul_le_mul_of_nonneg_left this hs.le
    simp only [f]; linarith only [this]
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hsub : f '' Ici 0 ⊆ Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have := Real.sinh_nonneg_iff.2 (by linarith only [mem_Ici.1 ht] : 0 ≤ t / 2)
    simp only [f, mem_Ici]; positivity
  have h := integral_comp_mul_deriv_Ioi (f := f) (f' := fun t => √x * Real.cosh (t / 2))
    (g := fun u => u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) (a := 0) hcf.continuousOn hft
    (fun t _ => (hf t).hasDerivWithinAt) (by fun_prop)
    (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 (gM_int (2 * k))).mono_set hsub)
    (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 ((ch_int hx k).const_mul (√x * (4 * x) ^ k))).congr
      (.of_forall fun t => (e t).symm))
  have f0 : f 0 = 0 := by simp [f]
  rw [f0, ← gM, setIntegral_congr_fun measurableSet_Ioi (fun t _ => e t), integral_const_mul] at h
  rw [← h]; field_simp

/-- **The asymptotic series.** -/
theorem lapK_ser {x : ℝ} (hx : 0 < x) (i : ℕ) {N : ℕ} (hN : 0 < N) :
    |√x * (lapK 0 i x / 2 ^ i) - ∑ k ∈ Finset.range N, (-1) ^ k * bin k * (gM (k + i) / (4 * x) ^ (k + i))| ≤
      bin N * (gM (N + i) / (4 * x) ^ (N + i)) := by
  have hs := Real.sqrt_pos.2 hx
  have c := fun k => (ch_int hx (k + i)).const_mul ((-1) ^ k * bin k)
  have e1 : ∑ k ∈ Finset.range N, (-1) ^ k * bin k * (gM (k + i) / (4 * x) ^ (k + i)) =
      √x * ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range N,
        (-1) ^ k * bin k * (Real.cosh (t / 2) * (q t ^ (k + i) * Real.exp (-(2 * x * q t)))) := by
    rw [integral_finsetSum _ fun k _ => c k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← subst_u hx]; ring
  have c' := integrable_finsetSum (Finset.range N) fun k _ => c k
  rw [e1, ← m_eq, ← mul_sub, ← integral_sub (m_int hx i) c', abs_mul, abs_of_pos hs, ← subst_u hx, mul_left_comm,
    ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun t => abs_nonneg _) ((ch_int hx (N + i)).const_mul _) (.of_forall fun t => ?_))) hs.le
  have h0 : 0 ≤ q t := sq_nonneg _
  have h1 : 0 ≤ q t ^ i * Real.exp (-(2 * x * q t)) := by positivity
  have h2 := sqrt_ser_neg hN h0
  rw [root_eq] at h2
  have e2 : q t ^ i * Real.exp (-(2 * x * q t)) - ∑ k ∈ Finset.range N,
      (-1) ^ k * bin k * (Real.cosh (t / 2) * (q t ^ (k + i) * Real.exp (-(2 * x * q t)))) =
      q t ^ i * Real.exp (-(2 * x * q t)) * (1 - Real.cosh (t / 2) * ps N (-q t)) := by
    rw [mul_sub, mul_one, ps, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (q t) k, pow_add]; ring
  simp only
  rw [e2, abs_mul, abs_of_nonneg h1]
  have h3 := mul_le_mul_of_nonneg_left h2 h1
  have h4 : 0 ≤ bin N * (q t ^ (N + i) * Real.exp (-(2 * x * q t))) := mul_nonneg (bin_pos N).le (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (Real.one_le_cosh (t / 2)) h4
  refine h3.trans (le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)))
  · rw [pow_add]; ring
  · ring

end Mathri.Special.BesselK
