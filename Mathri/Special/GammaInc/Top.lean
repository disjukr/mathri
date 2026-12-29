/-
`P(a, x) → 1` as `x → ∞`, and comparisons of `Q(a, x) = 1 - P(a, x)` and `P(a, x)` with functions of `x` that have the same
limit at `∞` or at `0`: `cmp_top`, one-sided `le_top` and `ge_top`, and the bounds of both by the density `p`

    p(x) ≤ Q(a, x)  (a ≥ 1),        Q(a, x) ≤ c·p(x)  (c·(1 - (a-1)/x) ≥ 1),
    x·p(x)/a ≤ P(a, x),             P(a, x) ≤ x·p(x)/(a - x)  (x < a).
-/
module

public import Mathri.Special.GammaInc.Cmp

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology MeasureTheory

theorem tendsto_igamma {a : ℝ} (ha : 0 < a) : Tendsto (fun x => igamma a x) atTop (𝓝 1) := by
  have h1 := Real.GammaIntegral_convergent ha
  have h2 := (intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id).div_const (Real.Gamma a)
  rw [← Real.Gamma_eq_integral ha, div_self (Real.Gamma_pos_of_pos ha).ne'] at h2
  refine h2.congr fun x => ?_
  unfold igamma
  simp only [id]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

/-- `x^b·e^-x → 0`. -/
theorem tendsto_rpow_exp (b : ℝ) : Tendsto (fun x : ℝ => x ^ b * Real.exp (-x)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b 1 one_pos
  simpa using h

theorem hasDerivAt_dens {a x : ℝ} (hx : 0 < x) : HasDerivAt (dens a) (((a - 1) / x - 1) * dens a x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hx.ne')
  have h2 := (h1.mul (hasDerivAt_neg x).exp).div_const (Real.Gamma a)
  refine h2.congr_deriv ?_
  unfold dens
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring

theorem tendsto_dens (a : ℝ) : Tendsto (dens a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_exp (a - 1)).div_const (Real.Gamma a)
  rwa [zero_div] at h

/-- `F' ≤ p` beyond `x` and `F → 1`: `P(a, x) ≤ F(x)`. -/
theorem le_top {a x : ℝ} (ha : 0 < a) (hx : 0 < x) {F F' : ℝ → ℝ} (hd : ∀ t ∈ Ici x, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ici x, F' t ≤ dens a t) (hl : Tendsto F atTop (𝓝 1)) : igamma a x ≤ F x := by
  have hP : ∀ t ∈ Ici x, HasDerivAt (fun t => igamma a t - F t) (dens a t - F' t) t := fun t ht =>
    (hasDerivAt_igamma_right ha (hx.trans_le ht)).sub (hd t ht)
  have key : MonotoneOn (fun t => igamma a t - F t) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun t ht => (hP t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hP t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hP t (le_of_lt ht)).deriv]
      linarith only [hb t (le_of_lt ht)]
  have hl2 : Tendsto (fun t => igamma a t - F t) atTop (𝓝 (1 - 1)) := (tendsto_igamma ha).sub hl
  have := ge_of_tendsto hl2 (eventually_atTop.2 ⟨x, fun t ht => key self_mem_Ici ht ht⟩)
  linarith only [this]

/-- `p ≤ F'` beyond `x` and `F → 1`: `F(x) ≤ P(a, x)`. -/
theorem ge_top {a x : ℝ} (ha : 0 < a) (hx : 0 < x) {F F' : ℝ → ℝ} (hd : ∀ t ∈ Ici x, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ici x, dens a t ≤ F' t) (hl : Tendsto F atTop (𝓝 1)) : F x ≤ igamma a x := by
  have hP : ∀ t ∈ Ici x, HasDerivAt (fun t => F t - igamma a t) (F' t - dens a t) t := fun t ht =>
    (hd t ht).sub (hasDerivAt_igamma_right ha (hx.trans_le ht))
  have key : MonotoneOn (fun t => F t - igamma a t) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun t ht => (hP t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hP t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hP t (le_of_lt ht)).deriv]
      linarith only [hb t (le_of_lt ht)]
  have hl2 : Tendsto (fun t => F t - igamma a t) atTop (𝓝 (1 - 1)) := hl.sub (tendsto_igamma ha)
  have := ge_of_tendsto hl2 (eventually_atTop.2 ⟨x, fun t ht => key self_mem_Ici ht ht⟩)
  linarith only [this]

/-- **The comparison up to `∞`.** -/
theorem cmp_top {a x ε : ℝ} (ha : 0 < a) (hx : 0 < x) {F F' : ℝ → ℝ} (hd : ∀ t ∈ Ici x, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ici x, |F' t - dens a t| ≤ ε * dens a t) (hl : Tendsto F atTop (𝓝 1)) :
    |igamma a x - F x| ≤ ε * igammac a x := by
  have h : ∀ z, x ≤ z → |(igamma a z - F z) - (igamma a x - F x)| ≤ ε * (igamma a z - igamma a x) := fun z hz =>
    cmp ha hx hz (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => hd t ht.1.le)
      fun t ht => hb t ht.1.le
  have l1 : Tendsto (fun z => |(igamma a z - F z) - (igamma a x - F x)|) atTop (𝓝 |(1 - 1) - (igamma a x - F x)|) :=
    (((tendsto_igamma ha).sub hl).sub_const _).abs
  have l2 : Tendsto (fun z => ε * (igamma a z - igamma a x)) atTop (𝓝 (ε * (1 - igamma a x))) :=
    ((tendsto_igamma ha).sub_const _).const_mul ε
  have := le_of_tendsto_of_tendsto l1 l2 (eventually_atTop.2 ⟨x, h⟩)
  rwa [sub_self, zero_sub, abs_neg] at this

theorem dens_le_Q {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) : dens a x ≤ igammac a x := by
  have a0 : 0 < a := by linarith only [ha]
  have h := le_top a0 hx (F := fun t => 1 - dens a t) (F' := fun t => -(((a - 1) / t - 1) * dens a t))
    (fun t ht => ((hasDerivAt_dens (hx.trans_le ht)).const_sub 1)) (fun t ht => by
      have t0 := hx.trans_le ht
      have h1 : 0 ≤ (a - 1) / t * dens a t := mul_nonneg (div_nonneg (by linarith only [ha]) t0.le) (dens_pos a0 t0).le
      linarith only [h1]) (by simpa using (tendsto_dens a).const_sub 1)
  unfold igammac
  linarith only [h]

theorem Q_le_dens {a x c : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hc : 0 ≤ c) (h : 1 ≤ c * (1 - (a - 1) / x)) :
    igammac a x ≤ c * dens a x := by
  have a0 : 0 < a := by linarith only [ha]
  have h := ge_top a0 hx (F := fun t => 1 - c * dens a t) (F' := fun t => -(c * (((a - 1) / t - 1) * dens a t)))
    (fun t ht => ((hasDerivAt_dens (hx.trans_le ht)).const_mul c).const_sub 1) (fun t ht => by
      have t0 := hx.trans_le ht
      have h1 : (a - 1) / t ≤ (a - 1) / x := div_le_div_of_nonneg_left (by linarith only [ha]) hx ht
      have h2 := mul_le_mul_of_nonneg_left h1 hc
      have h3 : 1 ≤ c * (1 - (a - 1) / t) := by linarith only [h, h2]
      have h4 := mul_le_mul_of_nonneg_right h3 (dens_pos a0 t0).le
      linarith only [h4]) (by simpa using ((tendsto_dens a).const_mul c).const_sub 1)
  unfold igammac
  linarith only [h]

/-- `x·p(x)`, whose derivative is `(a - x)·p(x)`. -/
theorem hasDerivAt_xdens {a x : ℝ} (hx : 0 < x) : HasDerivAt (fun t => t * dens a t) ((a - x) * dens a x) x := by
  refine ((hasDerivAt_id x).mul (hasDerivAt_dens hx)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem xdens_eq {a x : ℝ} (hx : 0 < x) : x * dens a x = x ^ a * Real.exp (-x) / Real.Gamma a := by
  unfold dens
  rw [Real.rpow_sub_one hx.ne']
  field_simp

theorem tendsto_xdens_zero {a : ℝ} (ha : 0 < a) : Tendsto (fun x => x ^ a * Real.exp (-x) / Real.Gamma a) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun x : ℝ => x ^ a * Real.exp (-x) / Real.Gamma a) 0 :=
    (((Real.continuousAt_rpow_const 0 a (Or.inr ha.le))).mul (by fun_prop)).div_const _
  have h2 : Tendsto (fun x : ℝ => x ^ a * Real.exp (-x) / Real.Gamma a) (𝓝 0) (𝓝 0) := by
    have := h1.tendsto
    simpa [Real.zero_rpow ha.ne'] using this
  exact h2.mono_left nhdsWithin_le_nhds

theorem tendsto_igamma_zero {a : ℝ} (ha : 0 < a) : Tendsto (fun x => igamma a x) (𝓝[>] 0) (𝓝 0) := by
  have hG := Real.Gamma_pos_of_pos ha
  -- between `0` and `x^a/Γ(a+1)`
  have up : ∀ x ∈ Ioi (0 : ℝ), igamma a x ≤ x ^ a / a / Real.Gamma a := fun x hx => by
    unfold igamma
    refine div_le_div_of_nonneg_right ?_ hG.le
    have e : ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / a := by
      rw [integral_rpow (Or.inl (by linarith only [ha]))]
      simp [Real.zero_rpow ha.ne']
    rw [← e]
    have i1 : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith only [ha])
    refine intervalIntegral.integral_mono_on (le_of_lt hx) (i1.mul_continuousOn (by fun_prop)) i1 fun t ht => ?_
    have := Real.rpow_nonneg ht.1 (a - 1)
    exact mul_le_of_le_one_right this (Real.exp_le_one_iff.2 (by linarith only [ht.1]))
  have h2 : Tendsto (fun x : ℝ => x ^ a / a / Real.Gamma a) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => x ^ a / a / Real.Gamma a) (𝓝 0) (𝓝 (0 ^ a / a / Real.Gamma a)) :=
      (((Real.continuousAt_rpow_const 0 a (Or.inr ha.le))).div_const _ |>.div_const _).tendsto
    rw [Real.zero_rpow ha.ne', zero_div, zero_div] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (eventually_nhdsWithin_of_forall fun x hx => igamma_nonneg ha (le_of_lt hx))
    (eventually_nhdsWithin_of_forall up) h2

/-- `F' ≤ p` on `(0, x]` and `F → 0` at `0`: `F(x) ≤ P(a, x)`; with `s = -1` the reverse. -/
theorem le_zero {a x s : ℝ} (ha : 0 < a) (hx : 0 < x) {F F' : ℝ → ℝ} (hd : ∀ t ∈ Ioc 0 x, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ioc 0 x, 0 ≤ s * (dens a t - F' t)) (hl : Tendsto F (𝓝[>] 0) (𝓝 0)) : 0 ≤ s * (igamma a x - F x) := by
  have hP : ∀ t ∈ Ioc 0 x, HasDerivAt (fun t => s * (igamma a t - F t)) (s * (dens a t - F' t)) t := fun t ht =>
    ((hasDerivAt_igamma_right ha ht.1).sub (hd t ht)).const_mul s
  have key : MonotoneOn (fun t => s * (igamma a t - F t)) (Ioc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x) (fun t ht => (hP t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hP t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hP t ⟨ht.1, ht.2.le⟩).deriv]
      exact hb t ⟨ht.1, ht.2.le⟩
  have hl2 : Tendsto (fun t => s * (igamma a t - F t)) (𝓝[>] 0) (𝓝 (s * (0 - 0))) :=
    ((tendsto_igamma_zero ha).sub hl).const_mul s
  rw [sub_zero, mul_zero] at hl2
  refine le_of_tendsto hl2 ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with t ht
  exact key ⟨ht.1, ht.2.le⟩ ⟨hx, le_rfl⟩ ht.2.le

theorem xdens_le_P {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : x * dens a x / a ≤ igamma a x := by
  have h := le_zero (s := 1) ha hx (F := fun t => t * dens a t / a) (F' := fun t => (a - t) * dens a t / a)
    (fun t ht => (hasDerivAt_xdens ht.1).div_const a) (fun t ht => by
      have h1 := mul_nonneg ht.1.le (dens_pos ha ht.1).le
      have h2 : dens a t - (a - t) * dens a t / a = t * dens a t / a := by field_simp; ring
      rw [h2, one_mul]; positivity) (by
      have h2 := (tendsto_xdens_zero ha).div_const a
      rw [zero_div] at h2
      refine h2.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      simp only
      rw [xdens_eq ht])
  linarith only [h]

theorem P_le_xdens {a x : ℝ} (hx : 0 < x) (hxa : x < a) : igamma a x ≤ x * dens a x / (a - x) := by
  have ha := hx.trans hxa
  have d0 : 0 < a - x := by linarith only [hxa]
  have h := le_zero (s := -1) ha hx (F := fun t => t * dens a t / (a - x)) (F' := fun t => (a - t) * dens a t / (a - x))
    (fun t ht => (hasDerivAt_xdens ht.1).div_const (a - x)) (fun t ht => by
      have h1 := mul_nonneg (sub_nonneg.2 ht.2) (dens_pos ha ht.1).le
      have h2 : -1 * (dens a t - (a - t) * dens a t / (a - x)) = (x - t) * dens a t / (a - x) := by field_simp; ring
      rw [h2]; positivity) (by
      have h2 := (tendsto_xdens_zero ha).div_const (a - x)
      rw [zero_div] at h2
      refine h2.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      simp only
      rw [xdens_eq ht])
  linarith only [h]

end Mathri.Special.GammaInc
