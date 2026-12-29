/-
`√x·e^(-x)·I_n(x)` by its asymptotic series, with a bound of the rest that needs no large `x`. With `q = sin²(t/2)` and
`u = 2√x·sin(t/2)`, `√x·∫₀^π q^i·e^(-2xq) dt` is `∫₀^{2√x} q^i·(1 - q)^(-1/2)·e^(-u²/2) du`, `q = u²/(4x)`; the series of
the root, whose remainder is small for `q ≤ 7/8` and where else `e^(-2xq) ≤ e^(-7x/4)`, gives (`lapI_ser`)

    π·√x·lapI 0 i x/2^i = Σ_{k<N} b_k·gM(k+i)/(4x)^(k+i) + R,
    |R| ≤ (8 b_N + N)·gM(N+i)/(4x)^(N+i) + π·√x·e^(-7x/4).

`lapI_one_mom` and `lapI_two_mom` are `lapI 1 0` and `lapI 2 0` by these.
-/
module

public import Mathri.Special.BesselI.Order
public import Mathri.Special.Real.SqrtSer

@[expose] public section

namespace Mathri.Special.BesselI

open MeasureTheory Set Mathri.Special.Laplace Mathri.Special.SqrtSer

/-- `q = sin²(t/2)`. -/
private noncomputable def q (t : ℝ) : ℝ := Real.sin (t / 2) ^ 2

private theorem q_eq (t : ℝ) : q t = (1 - Real.cos t) / 2 := by
  have h3 := Real.cos_two_mul (t / 2)
  have h4 := Real.sin_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h3
  rw [q]; linarith only [h3, h4]

private theorem root_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) : √(1 - q t) = Real.cos (t / 2) := by
  rw [q, ← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [h0, Real.pi_pos],
    by linarith only [h1]⟩)]

private theorem q_cont : Continuous q := by unfold q; fun_prop

/-- `q^k·e^(-2xq)`. -/
private noncomputable def m (x : ℝ) (k : ℕ) (t : ℝ) : ℝ := q t ^ k * Real.exp (-(2 * x * q t))

private theorem m_cont (x : ℝ) (k : ℕ) : Continuous (m x k) := by
  have := q_cont; unfold m; fun_prop

private theorem m_eq (x : ℝ) (k : ℕ) : ∫ t in (0 : ℝ)..Real.pi, m x k t = Real.pi * lapI 0 k x / 2 ^ k := by
  rw [lapI_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : cI 0 = 1 / Real.pi := by simp [cI]
  simp only [mul_zero, pow_zero, mul_one]
  rw [this, m, q_eq, div_pow, show -(2 * x * ((1 - Real.cos t) / 2)) = -x * (1 - Real.cos t) by ring]
  have := Real.pi_ne_zero
  field_simp

private theorem gM_split {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (∫ u in (0 : ℝ)..2 * √x, u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) +
      ∫ u in Ioi (2 * √x), u ^ (2 * k) * Real.exp (-(u ^ 2 / 2)) = gM k := by
  have h : (0 : ℝ) ≤ 2 * √x := by positivity
  have hi := gM_int (2 * k)
  exact intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi h))

/-- `∫_{2√x}^∞ u^(2k)·e^(-u²/2) du/(4x)^k`. -/
private noncomputable def tl (x : ℝ) (k : ℕ) : ℝ :=
  (∫ u in Ioi (2 * √x), u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) / (4 * x) ^ k

/-- The substitution `u = 2√x·sin(t/2)`. -/
private theorem subst_u {x : ℝ} (hx : 0 < x) (k : ℕ) :
    √x * ∫ t in (0 : ℝ)..Real.pi, Real.cos (t / 2) * m x k t = gM k / (4 * x) ^ k - tl x k := by
  have hsq := Real.sq_sqrt hx.le
  let f : ℝ → ℝ := fun t => 2 * √x * Real.sin (t / 2)
  have hf : ∀ t, HasDerivAt f (√x * Real.cos (t / 2)) t := fun t =>
    ((((hasDerivAt_id t).div_const 2).sin).const_mul (2 * √x)).congr_deriv (by simp only [id]; ring)
  have e : ∀ t, ((fun u : ℝ => u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) ∘ f) t * (√x * Real.cos (t / 2)) =
      √x * (4 * x) ^ k * (Real.cos (t / 2) * m x k t) := fun t => by
    have : f t ^ 2 = 4 * x * q t := by simp only [f, q]; rw [mul_pow, mul_pow, hsq]; ring
    simp only [Function.comp, m]
    rw [pow_mul, this, mul_pow, show 4 * x * q t / 2 = 2 * x * q t by ring]; ring
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := f)
    (f' := fun t => √x * Real.cos (t / 2)) (g := fun u => u ^ (2 * k) * Real.exp (-(u ^ 2 / 2)))
    (fun t _ => hf t) (by fun_prop) (by fun_prop)
  have f0 : f 0 = 0 := by simp [f]
  have f1 : f Real.pi = 2 * √x := by simp [f]
  have h2 := gM_split hx k
  rw [f0, f1, intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul] at h
  rw [tl, ← sub_div, ← h2, add_sub_cancel_right, ← h]; field_simp

private theorem tl_le {x : ℝ} (hx : 0 < x) {k N : ℕ} (hk : k ≤ N) :
    0 ≤ tl x k ∧ tl x k ≤ gM N / (4 * x) ^ N := by
  have hs : 0 ≤ 2 * √x := by positivity
  have hi := fun k => (gM_int (2 * k)).mono_set (Ioi_subset_Ioi hs)
  have p0 : ∀ k, ∀ u ∈ Ioi (2 * √x), 0 ≤ u ^ (2 * k) * Real.exp (-(u ^ 2 / 2)) := fun k u _ => by
    rw [pow_mul]; positivity
  have h1 : tl x k ≤ tl x N := by
    rw [tl, tl, div_le_div_iff₀ (by positivity) (by positivity), ← integral_mul_const, ← integral_mul_const]
    refine setIntegral_mono_on ((hi k).mul_const _) ((hi N).mul_const _) measurableSet_Ioi fun u hu => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 : 4 * x ≤ u ^ 2 := by
      have := pow_le_pow_left₀ hs (mem_Ioi.1 hu).le 2
      rw [mul_pow, Real.sq_sqrt hx.le] at this; linarith only [this]
    have h3 := pow_le_pow_left₀ (by positivity) h2 d
    have h4 : 0 ≤ u ^ (2 * k) * Real.exp (-(u ^ 2 / 2)) * (4 * x) ^ k := mul_nonneg (p0 k u hu) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    rw [← pow_mul] at h5
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> ring
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Ioi (p0 k)) (by positivity), h1.trans ?_⟩
  have h2 := gM_split hx N
  have h3 : 0 ≤ ∫ u in (0 : ℝ)..2 * √x, u ^ (2 * N) * Real.exp (-(u ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg hs fun u _ => by rw [pow_mul]; positivity
  exact div_le_div_of_nonneg_right (by linarith only [h2, h3]) (by positivity)

/-- The remainder of the root under the integral. -/
private theorem rest_le {x : ℝ} (hx : 0 < x) (i : ℕ) {N : ℕ} (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    |m x i t * (1 - Real.cos (t / 2) * ps N (q t))| ≤
      8 * bin N * (Real.cos (t / 2) * m x (N + i) t) + Real.exp (-(7 / 4 * x)) := by
  have q0 : 0 ≤ q t := sq_nonneg _
  have q1 : q t ≤ 1 := Real.sin_sq_le_one _
  have hB := (bin_pos N).le
  have hm : 0 ≤ m x i t := by unfold m; positivity
  have hm' : 0 ≤ m x (N + i) t := by unfold m; positivity
  have hr := root_eq h0 h1
  have hc : 0 ≤ Real.cos (t / 2) := hr ▸ Real.sqrt_nonneg _
  have b1 : 0 ≤ 8 * bin N * (Real.cos (t / 2) * m x (N + i) t) := by positivity
  rcases le_or_gt (q t) (7 / 8) with hq | hq
  · obtain ⟨k1, k2⟩ := sqrt_ser_pos hN q0 (hq.trans_lt (by norm_num))
    rw [hr] at k1 k2
    have hc2 : 1 / 8 ≤ Real.cos (t / 2) ^ 2 := by
      rw [← hr, Real.sq_sqrt (by linarith only [q1])]; linarith only [hq]
    have hc0 : 0 < Real.cos (t / 2) := lt_of_le_of_ne hc fun h => by rw [← h] at hc2; norm_num at hc2
    have k3 : bin N * q t ^ N / Real.cos (t / 2) ≤ 8 * bin N * (Real.cos (t / 2) * q t ^ N) := by
      rw [div_le_iff₀ hc0]
      have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 8 * (bin N * q t ^ N))
      linarith only [this]
    rw [abs_mul, abs_of_nonneg hm, abs_of_nonneg k1]
    refine (mul_le_mul_of_nonneg_left (k2.trans k3) hm).trans (le_trans (le_of_eq ?_)
      (le_add_of_nonneg_right (Real.exp_pos _).le))
    rw [m, m, pow_add]; ring
  · have k0 : 0 ≤ 1 - Real.cos (t / 2) * ps N (q t) ∧ 1 - Real.cos (t / 2) * ps N (q t) ≤ 1 := by
      have hp : 0 ≤ ps N (q t) := Finset.sum_nonneg fun k _ => mul_nonneg (bin_pos k).le (by positivity)
      refine ⟨?_, by linarith only [mul_nonneg hc hp]⟩
      rcases q1.lt_or_eq with h | h
      · have := (sqrt_ser_pos hN q0 h).1; rwa [hr] at this
      · rw [← hr, h]; simp
    have hm1 : m x i t ≤ Real.exp (-(7 / 4 * x)) := by
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ q0 q1)).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left hq.le hx.le
      linarith only [this]
    rw [abs_mul, abs_of_nonneg hm, abs_of_nonneg k0.1]
    exact (mul_le_of_le_one_right hm k0.2).trans (hm1.trans (le_add_of_nonneg_left b1))

/-- **The asymptotic series.** -/
theorem lapI_ser {x : ℝ} (hx : 0 < x) (i : ℕ) {N : ℕ} (hN : 0 < N) :
    |√x * (Real.pi * lapI 0 i x / 2 ^ i) - ∑ k ∈ Finset.range N, bin k * (gM (k + i) / (4 * x) ^ (k + i))| ≤
      (8 * bin N + N) * (gM (N + i) / (4 * x) ^ (N + i)) + √x * (Real.pi * Real.exp (-(7 / 4 * x))) := by
  have hs := Real.sqrt_nonneg x
  have hci : ∀ k, IntervalIntegrable (fun t => Real.cos (t / 2) * m x k t) volume 0 Real.pi := fun k => by
    have := m_cont x k; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have c := fun k => (hci (k + i)).const_mul (bin k)
  have e1 : ∑ k ∈ Finset.range N, bin k * (gM (k + i) / (4 * x) ^ (k + i)) =
      √x * (∫ t in (0 : ℝ)..Real.pi, ∑ k ∈ Finset.range N, bin k * (Real.cos (t / 2) * m x (k + i) t)) +
        ∑ k ∈ Finset.range N, bin k * tl x (k + i) := by
    rw [intervalIntegral.integral_finsetSum fun k _ => c k, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := subst_u hx (k + i)
    rw [intervalIntegral.integral_const_mul]; linear_combination (-bin k) * this
  have t0 : 0 ≤ ∑ k ∈ Finset.range N, bin k * tl x (k + i) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (bin_pos k).le (tl_le hx le_rfl).1
  have t1 : ∑ k ∈ Finset.range N, bin k * tl x (k + i) ≤ N * (gM (N + i) / (4 * x) ^ (N + i)) := by
    have := Finset.sum_le_card_nsmul (Finset.range N) (fun k => bin k * tl x (k + i)) (gM (N + i) / (4 * x) ^ (N + i))
      fun k hk => by
        obtain ⟨a, b⟩ := tl_le hx (k := k + i) (N := N + i) (by have := Finset.mem_range.1 hk; omega)
        exact (mul_le_of_le_one_left a (bin_le_one k)).trans b
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have hsum : Continuous fun t => ∑ k ∈ Finset.range N, bin k * (Real.cos (t / 2) * m x (k + i) t) :=
    continuous_finsetSum _ fun k _ => by have := m_cont x (k + i); fun_prop
  have e2 : ∀ t, m x i t - ∑ k ∈ Finset.range N, bin k * (Real.cos (t / 2) * m x (k + i) t) =
      m x i t * (1 - Real.cos (t / 2) * ps N (q t)) := fun t => by
    rw [mul_sub, mul_one, ps, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [m, m, pow_add]; ring
  have key : |∫ t in (0 : ℝ)..Real.pi, (m x i t - ∑ k ∈ Finset.range N, bin k * (Real.cos (t / 2) * m x (k + i) t))| ≤
      8 * bin N * (∫ t in (0 : ℝ)..Real.pi, Real.cos (t / 2) * m x (N + i) t) +
        Real.pi * Real.exp (-(7 / 4 * x)) := by
    have h1 : ∫ t in (0 : ℝ)..Real.pi, (8 * bin N * (Real.cos (t / 2) * m x (N + i) t) + Real.exp (-(7 / 4 * x))) =
        8 * bin N * (∫ t in (0 : ℝ)..Real.pi, Real.cos (t / 2) * m x (N + i) t) +
          Real.pi * Real.exp (-(7 / 4 * x)) := by
      rw [intervalIntegral.integral_add ((hci _).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← h1]
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.pi_pos.le ?_ (((hci _).const_mul _).add intervalIntegrable_const)
        fun t ht => ?_)
    · exact ((m_cont x i).sub hsum).abs.intervalIntegrable _ _
    · rw [e2]; exact rest_le hx i hN ht.1 ht.2
  rw [intervalIntegral.integral_sub ((m_cont x i).intervalIntegrable _ _) (hsum.intervalIntegrable _ _), m_eq] at key
  have k2 := mul_le_mul_of_nonneg_left key hs
  rw [← abs_of_nonneg hs, ← abs_mul, abs_of_nonneg hs, mul_add, mul_left_comm (√x) (8 * bin N), subst_u hx] at k2
  have k3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (bin_pos N).le) (tl_le hx (le_refl (N + i))).1
  rw [e1, ← sub_sub, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg t0]
  linarith only [k2, k3, t1]

private theorem sin_sq_eq (t : ℝ) : Real.sin t ^ 2 = 2 * (1 - Real.cos t) - (1 - Real.cos t) ^ 2 := by
  have := Real.sin_sq_add_cos_sq t; linarith only [this]

private theorem g_int (k : ℕ) (x : ℝ) : IntervalIntegrable (fun t => (1 - Real.cos t) ^ k *
    (cI 0 * Real.sin t ^ (2 * 0)) * Real.exp (-x * (1 - Real.cos t))) volume 0 Real.pi :=
  Continuous.intervalIntegrable (by fun_prop) _ _

theorem lapI_one_mom (x : ℝ) : lapI 1 0 x = 2 * lapI 0 1 x - lapI 0 2 x := by
  rw [lapI_eq, lapI_eq, lapI_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((g_int 1 x).const_mul 2) (g_int 2 x)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : cI 1 = cI 0 := by simp [cI]
  simp only [mul_one, mul_zero, pow_zero, one_mul]
  rw [sin_sq_eq, h1]; ring

theorem lapI_two_mom (x : ℝ) : lapI 2 0 x = (4 * lapI 0 2 x - 4 * lapI 0 3 x + lapI 0 4 x) / 3 := by
  rw [lapI_eq, lapI_eq, lapI_eq, lapI_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((g_int 2 x).const_mul 4) ((g_int 3 x).const_mul 4),
    ← intervalIntegral.integral_add (((g_int 2 x).const_mul 4).sub ((g_int 3 x).const_mul 4)) (g_int 4 x),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : cI 2 = cI 0 / 3 := by simp [cI, Nat.factorial]; ring
  simp only [mul_one, mul_zero, pow_zero, one_mul]
  rw [show Real.sin t ^ (2 * 2) = (Real.sin t ^ 2) ^ 2 by ring, sin_sq_eq, h1]; ring

end Mathri.Special.BesselI
