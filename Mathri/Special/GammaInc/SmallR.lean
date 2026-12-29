/-
`P` and `Q` for `0 < a ≤ 1`. `x^a·(1 + a·h(x))` for `x ≤ 1` and `B(x) = a·x^(a-1)·e^-x·C(x)` for `x ≥ 1` are compared with
`k·P` and `k·Q`, `k = c·Γ(a+1)`, `c = 1 + a·h(0)`, by their derivatives:

    (x^a·(1 + a·h))' = a·x^(a-1)·(c·e^-x + r),   r = x·h' + a·h + 1 - c·e^-x,
    B' = -a·x^(a-1)·e^-x·(c + R),                R = (1 + (1 - a)/x)·C - C' - c.

With `|r| ≤ ε·x` the first differs from `k·P` by at most `ε·a·x^a` (`small_P`), so by a multiple of `a`, as a tiny `Q` needs it; the second
is relatively as near to `k·Q` as `R` is small (`large_Q`). As `P + Q = 1`, their sum at 1 is `k`: `h(1) + e^-1·C(1)` is near 0 where `k` is
near 1, again up to a multiple of `a` (`small_k`).
-/
module

public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology

theorem dens_small {a y : ℝ} (ha : 0 < a) : dens a y = a * y ^ (a - 1) * Real.exp (-y) / Real.Gamma (a + 1) := by
  have := Real.Gamma_pos_of_pos ha
  rw [Real.Gamma_add_one ha.ne']; unfold dens; field_simp

theorem small_P {a ε x : ℝ} {h h' : ℝ → ℝ} (a0 : 0 < a) (ε0 : 0 ≤ ε) (x0 : 0 < x) (x1 : x ≤ 1) (hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' y) y)
    (R : ∀ y ∈ Ioc (0 : ℝ) 1, |y * h' y + a * h y + 1 - (1 + a * h 0) * Real.exp (-y)| ≤ ε * y) :
    |x ^ a * (1 + a * h x) - (1 + a * h 0) * Real.Gamma (a + 1) * igamma a x| ≤ ε * a * x ^ a := by
  have G0 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith only [a0])
  set k := (1 + a * h 0) * Real.Gamma (a + 1) with hk
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ ε * a * x ^ (a + 1) + s * (x ^ a * (1 + a * h x) - k * igamma a x) := fun s hs => by
    set W := fun y : ℝ => ε * a * y ^ (a + 1) + s * (y ^ a * (1 + a * h y) - k * igamma a y) with hW
    have dW : ∀ y ∈ Ioc (0 : ℝ) x, HasDerivAt W (ε * a * ((a + 1) * y ^ a) + s * (a * y ^ (a - 1) * (1 + a * h y) + y ^ a * (a * h' y) - k * dens a y)) y := fun y hy => by
      have d1 := Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl hy.1.ne')
      have d2 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.1.ne')
      rw [add_sub_cancel_right] at d1
      have d3 := ((hd y ⟨hy.1.le, hy.2.trans x1⟩).const_mul a).const_add 1
      exact (d1.const_mul (ε * a)).add (((d2.mul d3).sub ((hasDerivAt_igamma_right a0 hy.1).const_mul k)).const_mul s)
    have pos : ∀ y ∈ Ioc (0 : ℝ) x, 0 ≤ ε * a * ((a + 1) * y ^ a) + s * (a * y ^ (a - 1) * (1 + a * h y) + y ^ a * (a * h' y) - k * dens a y) := fun y hy => by
      have r := R y ⟨hy.1, hy.2.trans x1⟩
      have p1 : 0 < y ^ (a - 1) := Real.rpow_pos_of_pos hy.1 _
      have e1 : y ^ a = y ^ (a - 1) * y := by rw [← Real.rpow_add_one hy.1.ne']; ring_nf
      have e2 : k * dens a y = a * y ^ (a - 1) * ((1 + a * h 0) * Real.exp (-y)) := by rw [dens_small a0, hk]; field_simp
      rw [e2, e1, show a * y ^ (a - 1) * (1 + a * h y) + y ^ (a - 1) * y * (a * h' y) - a * y ^ (a - 1) * ((1 + a * h 0) * Real.exp (-y)) =
        a * y ^ (a - 1) * (y * h' y + a * h y + 1 - (1 + a * h 0) * Real.exp (-y)) by ring]
      generalize y * h' y + a * h y + 1 - (1 + a * h 0) * Real.exp (-y) = r' at r
      have q : |s * r'| ≤ ε * y := by rw [abs_mul, hs, one_mul]; exact r
      have q1 : 0 ≤ ε * y + s * r' := by linarith only [(abs_le.1 q).1]
      have q2 : 0 ≤ ε * a * (a * (y ^ (a - 1) * y)) := by have := hy.1.le; positivity
      have q3 : 0 ≤ a * y ^ (a - 1) * (ε * y + s * r') := mul_nonneg (by positivity) q1
      linarith only [q2, q3]
    have mono : ∀ y ∈ Ioc (0 : ℝ) x, W y ≤ W x := fun y hy => by
      have : MonotoneOn W (Icc y x) := monotoneOn_of_deriv_nonneg (convex_Icc y x) (fun z hz => (dW z ⟨hy.1.trans_le hz.1, hz.2⟩).continuousAt.continuousWithinAt)
        (fun z hz => by
          rw [interior_Icc] at hz
          exact (dW z ⟨hy.1.trans hz.1, hz.2.le⟩).differentiableAt.differentiableWithinAt) (fun z hz => by
          rw [interior_Icc] at hz
          rw [(dW z ⟨hy.1.trans hz.1, hz.2.le⟩).deriv]; exact pos z ⟨hy.1.trans hz.1, hz.2.le⟩)
      exact this (left_mem_Icc.2 hy.2) (right_mem_Icc.2 hy.2) hy.2
    have lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      have l1 : ∀ p : ℝ, 0 < p → Tendsto (fun y : ℝ => y ^ p) (𝓝[>] 0) (𝓝 0) := fun p hp => by
        have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [Real.zero_rpow hp.ne'] at this
      have l2 := (((hd 0 ⟨le_rfl, zero_le_one⟩).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul a).const_add 1
      have := ((l1 (a + 1) (by linarith only [a0])).const_mul (ε * a)).add ((((l1 a a0).mul l2).sub ((tendsto_igamma_zero a0).const_mul k)).const_mul s)
      simpa using this
    exact le_of_tendsto lim (by filter_upwards [Ioc_mem_nhdsGT x0] with y hy; exact mono y hy)
  have p0 : 0 < x ^ a := Real.rpow_pos_of_pos x0 _
  have m : ε * a * x ^ (a + 1) ≤ ε * a * x ^ a := by
    rw [Real.rpow_add_one x0.ne']; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right p0.le x1) (by positivity)
  have h1 := key 1 abs_one
  have h2 := key (-1) (by rw [abs_neg, abs_one])
  rw [abs_le]; constructor <;> linarith only [h1, h2, m]

/-- One piece of `x ≥ 1`: how the error changes. -/
theorem large_step {a ε c x z : ℝ} {C C' : ℝ → ℝ} (a0 : 0 < a) (c0 : 0 < c) (x0 : 0 < x) (hz : x ≤ z) (hd : ∀ y ∈ Icc x z, HasDerivAt C (C' y) y)
    (R : ∀ y ∈ Icc x z, |(1 + (1 - a) / y) * C y - C' y - c| ≤ ε * c) :
    |(dens a x * (C x / c) - igammac a x) - (dens a z * (C z / c) - igammac a z)| ≤ ε * (igammac a x - igammac a z) := by
  have dd : ∀ y, 0 < y → HasDerivAt (dens a) (dens a y * ((a - 1) / y - 1)) y := fun y y0 => by
    have := ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl y0.ne')).mul ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div_const (Real.Gamma a)
    refine this.congr_deriv ?_
    have e : y ^ (a - 1) = y ^ (a - 1 - 1) * y := by rw [← Real.rpow_add_one y0.ne']; ring_nf
    simp only [Function.comp, dens]; rw [e]; field_simp; ring
  have h := cmp (ε := ε) (F := fun y => 1 - dens a y * (C y / c)) (F' := fun y => -(dens a y * ((a - 1) / y - 1) * (C y / c) + dens a y * (C' y / c))) a0 x0 hz
    (fun y hy => (((dd y (x0.trans_le hy.1)).mul ((hd y hy).div_const c)).const_sub 1).continuousAt.continuousWithinAt)
    (fun y hy => ((dd y (x0.trans hy.1)).mul ((hd y ⟨hy.1.le, hy.2.le⟩).div_const c)).const_sub 1) (fun y hy => by
      have y0 := x0.trans hy.1
      have d := dens_pos a0 y0
      rw [show -(dens a y * ((a - 1) / y - 1) * (C y / c) + dens a y * (C' y / c)) - dens a y = dens a y * (((1 + (1 - a) / y) * C y - C' y - c) / c) by field_simp; ring,
        abs_mul, abs_of_pos d, abs_div, abs_of_pos c0, mul_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ c0).2 (R y ⟨hy.1.le, hy.2.le⟩)) d.le)
  unfold igammac
  rw [show (dens a x * (C x / c) - (1 - igamma a x)) - (dens a z * (C z / c) - (1 - igamma a z)) =
    (igamma a z - (1 - dens a z * (C z / c))) * (-1) + (igamma a x - (1 - dens a x * (C x / c))) by ring]
  rw [show ε * (1 - igamma a x - (1 - igamma a z)) = ε * (igamma a z - igamma a x) by ring, abs_sub_comm] at *
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

/-- The last piece, which reaches `∞`. -/
theorem large_top {a ε c x M : ℝ} {C C' : ℝ → ℝ} (a0 : 0 < a) (c0 : 0 < c) (x0 : 0 < x) (hd : ∀ y ∈ Ici x, HasDerivAt C (C' y) y)
    (R : ∀ y ∈ Ici x, |(1 + (1 - a) / y) * C y - C' y - c| ≤ ε * c) (hM : ∀ y ∈ Ici x, |C y| ≤ M) :
    |dens a x * (C x / c) - igammac a x| ≤ ε * igammac a x := by
  have lim : Tendsto (fun y => |dens a y * (C y / c)| + |igammac a y|) atTop (𝓝 0) := by
    have l1 : Tendsto (fun y => igammac a y) atTop (𝓝 0) := by
      have := (tendsto_igamma a0).const_sub 1; rw [sub_self] at this; exact this
    have l2 : Tendsto (fun y => |dens a y * (C y / c)|) atTop (𝓝 0) := by
      have b := ((tendsto_dens a).abs.mul_const (M / c)); rw [abs_zero, zero_mul] at b
      refine squeeze_zero' (Eventually.of_forall fun y => abs_nonneg _) ?_ b
      filter_upwards [eventually_ge_atTop x] with y hy
      rw [abs_mul, abs_div, abs_of_pos c0]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hM y hy) c0.le) (abs_nonneg _)
    simpa using l2.add l1.abs
  have b : ∀ᶠ z in atTop, |dens a x * (C x / c) - igammac a x| ≤ ε * igammac a x + (|dens a z * (C z / c)| + |igammac a z| + |ε| * |igammac a z|) := by
    filter_upwards [eventually_ge_atTop x] with z hz
    have s := large_step a0 c0 x0 hz (fun y hy => hd y hy.1) (fun y hy => R y hy.1)
    have t1 := abs_sub_abs_le_abs_sub (dens a x * (C x / c) - igammac a x) (dens a z * (C z / c) - igammac a z)
    have t2 := abs_sub (dens a z * (C z / c)) (igammac a z)
    have t3 := neg_abs_le (ε * igammac a z); rw [abs_mul] at t3
    linarith only [s, t1, t2, t3]
  have l3 : Tendsto (fun z => ε * igammac a x + (|dens a z * (C z / c)| + |igammac a z| + |ε| * |igammac a z|)) atTop (𝓝 (ε * igammac a x)) := by
    have l1 : Tendsto (fun y => igammac a y) atTop (𝓝 0) := by
      have := (tendsto_igamma a0).const_sub 1; rw [sub_self] at this; exact this
    have := (lim.add (l1.abs.const_mul |ε|)).const_add (ε * igammac a x)
    simpa using this
  exact ge_of_tendsto l3 b

/-- **The factor `k`**, from `P + Q = 1` at 1. -/
theorem small_k {a ε1 ε2 ε3 h1 k c P Q : ℝ} (a0 : 0 < a) (k0 : 0 < k) (Q0 : 0 < Q) (PQ : P + Q = 1) (e2 : ε2 ≤ 1 / 100) (e20 : 0 ≤ ε2)
    (hP : |1 + a * h1 - k * P| ≤ ε1 * a) (hQ : |a * c / k - Q| ≤ ε2 * Q) (_hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (h3 : |h1 + c| ≤ ε3) :
    |k - 1| ≤ (ε1 + ε2 + ε3) * a := by
  have b : |a * c - k * Q| ≤ ε2 * (k * Q) := by
    rw [show a * c - k * Q = k * (a * c / k - Q) by field_simp, abs_mul, abs_of_pos k0]
    linarith only [mul_le_mul_of_nonneg_left hQ k0.le]
  have b1 : k * Q ≤ a := by
    have := (abs_le.1 b).1
    have k1 := mul_le_mul_of_nonneg_right e2 (mul_pos k0 Q0).le
    have k2 := mul_le_mul_of_nonneg_left hc1 a0.le
    linarith only [this, k1, k2, a0]
  have b2 := mul_le_mul_of_nonneg_left b1 e20
  have b3 : |a * (h1 + c)| ≤ ε3 * a := by rw [abs_mul, abs_of_pos a0, mul_comm]; exact mul_le_mul_of_nonneg_right h3 a0.le
  have s : k * P + k * Q = k := by rw [← mul_add, PQ, mul_one]
  have u := abs_le.1 b; have v := abs_le.1 b3; have w := abs_le.1 hP
  rw [abs_le]; constructor <;> linarith only [u.1, u.2, v.1, v.2, w.1, w.2, s, b2]

end Mathri.Special.GammaInc
