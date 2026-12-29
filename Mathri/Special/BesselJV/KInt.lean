/-
`K_v` as the integral of `Mathri.Special.BesselJV.Lap`: for `v = p + 1/2 > -1/2` and `x > 0`

    √x·e^x·K_v(x)·Γ(p + 1) = √(π/2)·gP p (1/(2x))                                           (`kV_gP`).

`y = x^v·e^(-x)·N 0 x`, `N k x = ∫₀^∞ s^k·(s(s + 2))^p·e^(-xs) ds`, solves the equation of `K_v`, by `N_rec`. Both decrease to 0 at `∞`
with their derivatives, so the Wronskian is 0 and the quotient a constant, which is that of the limits at `∞`.
-/
module

public import Mathri.Special.BesselV.KReal
public import Mathri.Special.BesselJV.Lap
import Mathri.Special.BesselV.Lim
import Mathri.Special.Real.Laplace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open MeasureTheory Set Filter Topology Mathri.Special.Laplace Mathri.Special.BesselV

private noncomputable def wt (p s : ℝ) : ℝ := s ^ p * (s + 2) ^ p

private theorem grow2 (q : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → (s + 2) ^ q ≤ C * Real.exp (η * s) := by
  obtain ⟨C, hC, h⟩ := growth q (by norm_num : (0 : ℝ) ≤ 1 / 2) hη
  refine ⟨2 ^ q * C, by positivity, fun s hs => ?_⟩
  rw [show s + 2 = 2 * (1 + 1 / 2 * s) by ring, Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs) (by positivity)

private theorem wt_ok {p : ℝ} (hp : -1 < p) {x₀ : ℝ} (hx : 0 < x₀) : Ok (volume.restrict (Ioi (0 : ℝ))) (fun s => s) (wt p) x₀ := by
  have hm : Measurable (wt p) := by unfold wt; fun_prop
  refine ⟨measurable_id.aestronglyMeasurable, hm.aestronglyMeasurable, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using le_of_lt hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have : (0 : ℝ) < s := hs
    unfold wt; positivity
  · obtain ⟨C, -, h⟩ := grow2 p (half_pos hx)
    refine ((pe_int hp (half_pos hx)).const_mul C).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : (0 : ℝ) < s := hs
    rw [Real.norm_of_nonneg (by unfold wt; positivity), wt]
    have e : Real.exp (x₀ / 2 * s) * Real.exp (-x₀ * s) = Real.exp (-(x₀ / 2) * s) := by rw [← Real.exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_right (h s hs.le) (by positivity : 0 ≤ s ^ p * Real.exp (-x₀ * s))
    rw [← e]; linarith only [this]

private noncomputable def N (p : ℝ) (k : ℕ) (x : ℝ) : ℝ := mom (volume.restrict (Ioi (0 : ℝ))) (fun s => s) (wt p) k x

private theorem N_has {p : ℝ} (hp : -1 < p) (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (N p k) (-N p (k + 1) x) x :=
  hasDerivAt_mom (wt_ok hp (half_pos hx)) (half_lt_self hx) k

private theorem N_nonneg {p : ℝ} (hp : -1 < p) (k : ℕ) (x : ℝ) : 0 ≤ N p k x := mom_nonneg (wt_ok hp one_pos) k x

private theorem N_le {p : ℝ} (hp : -1 < p) (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : N p k x ≤ N p k 1 :=
  mom_anti (wt_ok hp (by norm_num : (0 : ℝ) < 1 / 2)) (by norm_num) hx k

/-- By parts. -/
private theorem N_rec {p : ℝ} (hp : -1 < p) {x : ℝ} (hx : 0 < x) :
    x * (N p 2 x + 2 * N p 1 x) = 2 * (p + 1) * (N p 1 x + N p 0 x) := by
  have hq : 0 < p + 1 := by linarith only [hp]
  have ok := wt_ok hp (half_pos hx)
  have i := fun k => ok.integrable (half_lt_self hx) k
  let F : ℝ → ℝ := fun s => s ^ (p + 1) * (s + 2) ^ (p + 1) * Real.exp (-x * s)
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (2 * (p + 1) * (s ^ 1 * wt p s * Real.exp (-x * s) + s ^ 0 * wt p s * Real.exp (-x * s)) -
      x * (s ^ 2 * wt p s * Real.exp (-x * s) + 2 * (s ^ 1 * wt p s * Real.exp (-x * s)))) s := fun s hs => by
    have hs : (0 : ℝ) < s := hs
    have h2 : (0 : ℝ) < s + 2 := by positivity
    have a := (hasDerivAt_id s).rpow_const (p := p + 1) (.inl hs.ne')
    have b := ((hasDerivAt_id s).add_const 2).rpow_const (p := p + 1) (.inl h2.ne')
    have c := ((hasDerivAt_id s).const_mul (-x)).exp
    refine ((a.mul b).mul c).congr_deriv ?_
    simp only [id, Pi.mul_apply, wt, add_sub_cancel_right]
    rw [Real.rpow_add_one hs.ne', Real.rpow_add_one h2.ne']; ring
  have j1 : IntegrableOn (fun s => 2 * (p + 1) * (s ^ 1 * wt p s * Real.exp (-x * s) + s ^ 0 * wt p s * Real.exp (-x * s))) (Ioi 0) :=
    ((i 1).add (i 0)).const_mul _
  have j2 : IntegrableOn (fun s => x * (s ^ 2 * wt p s * Real.exp (-x * s) + 2 * (s ^ 1 * wt p s * Real.exp (-x * s)))) (Ioi 0) :=
    ((i 2).add ((i 1).const_mul 2)).const_mul x
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Real.continuousAt_rpow_const _ _ (.inr hq.le)).mul ?_).mul (by fun_prop)
    exact ContinuousAt.rpow_const (by fun_prop) (.inl (by norm_num))
  have hl : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, -, h⟩ := grow2 (p + 1) (half_pos hx)
    have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1) (x / 2) (half_pos hx)).const_mul C
    rw [mul_zero] at t
    refine squeeze_zero' ?_ ?_ t
    · filter_upwards [eventually_gt_atTop 0] with s hs
      positivity
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have e : Real.exp (x / 2 * s) * Real.exp (-x * s) = Real.exp (-(x / 2) * s) := by rw [← Real.exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_right (h s hs.le) (by positivity : 0 ≤ s ^ (p + 1) * Real.exp (-x * s))
      simp only [F]
      rw [← e]; linarith only [this]
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hc hd (j1.sub j2) hl
  have F0 : F 0 = 0 := by simp only [F]; rw [Real.zero_rpow hq.ne']; ring
  rw [F0, sub_zero, integral_sub j1 j2, integral_const_mul,
    integral_const_mul, integral_add (i 1) (i 0), integral_add (i 2) ((i 1).const_mul 2), integral_const_mul] at key
  simp only [N, mom]
  linarith only [key]

private noncomputable def y (p x : ℝ) : ℝ := x ^ (p + 1 / 2) * Real.exp (-x) * N p 0 x
private noncomputable def d (p x : ℝ) : ℝ := (p + 1 / 2 - x) * y p x - x * (x ^ (p + 1 / 2) * Real.exp (-x) * N p 1 x)

private theorem m_has {p : ℝ} (hp : -1 < p) (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => x ^ (p + 1 / 2) * Real.exp (-x) * N p k x)
    (((p + 1 / 2) / x - 1) * (x ^ (p + 1 / 2) * Real.exp (-x) * N p k x) - x ^ (p + 1 / 2) * Real.exp (-x) * N p (k + 1) x) x := by
  have a := (hasDerivAt_id x).rpow_const (p := p + 1 / 2) (.inl hx.ne')
  refine ((a.mul (hasDerivAt_neg x).exp).mul (N_has hp k hx)).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  rw [Real.rpow_sub_one hx.ne']; field_simp; ring

private theorem y_has {p : ℝ} (hp : -1 < p) {x : ℝ} (hx : 0 < x) : HasDerivAt (y p) (d p x / x) x := by
  refine (m_has hp 0 hx).congr_deriv ?_
  rw [d, y]; field_simp

private theorem d_has {p : ℝ} (hp : -1 < p) {x : ℝ} (hx : 0 < x) : HasDerivAt (d p) ((x ^ 2 + (p + 1 / 2) ^ 2) / x * y p x) x := by
  have a := (((hasDerivAt_id x).const_sub (p + 1 / 2)).mul (y_has hp hx)).sub ((hasDerivAt_id x).mul (m_has hp 1 hx))
  refine a.congr_deriv ?_
  have h := N_rec hp hx
  have h2 : N p 2 x = 2 * (p + 1) * (N p 1 x + N p 0 x) / x - 2 * N p 1 x := by field_simp; linarith only [h]
  simp only [id]
  rw [show (1 + 1 : ℕ) = 2 from rfl, h2, d, y]; field_simp; ring

private theorem m_lim {p : ℝ} (hp : -1 < p) (k : ℕ) (r : ℝ) : Tendsto (fun x => x ^ r * (x ^ (p + 1 / 2) * Real.exp (-x) * N p k x)) atTop (𝓝 0) := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r + (p + 1 / 2)) 1 one_pos).mul_const (N p k 1)
  rw [zero_mul] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := N_nonneg hp k x
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h0 : 0 < x := one_pos.trans_le hx
    rw [Real.rpow_add h0 r, show -1 * x = -x by ring]
    have := mul_le_mul_of_nonneg_left (N_le hp k hx) (by positivity : 0 ≤ x ^ r * x ^ (p + 1 / 2) * Real.exp (-x))
    calc _ = x ^ r * x ^ (p + 1 / 2) * Real.exp (-x) * N p k x := by ring
      _ ≤ _ := this

/-- A function with derivative 0 is its limit at `∞`. -/
theorem const_inf {f : ℝ → ℝ} {l : ℝ} (h : ∀ x, 0 < x → HasDerivAt f 0 x) (hl : Tendsto f atTop (𝓝 l)) {x : ℝ} (hx : 0 < x) : f x = l := by
  have hc : ∀ y ∈ Ioi (0 : ℝ), f y = f x := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hz]
        ext; simp [(h z hz).deriv]) hy hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with y hy using (hc y hy).symm)) hl

private theorem wr_zero {p : ℝ} (hp : -1 < p) {x : ℝ} (hx : 0 < x) : d p x * kV (p + 1 / 2) x - y p x * kD (p + 1 / 2) x = 0 := by
  refine const_inf (f := fun x => d p x * kV (p + 1 / 2) x - y p x * kD (p + 1 / 2) x) (fun x hx => ?_) ?_ hx
  · refine (((d_has hp hx).mul (kV_hasD _ hx)).sub ((y_has hp hx).mul (kD_has _ hx))).congr_deriv ?_
    ring
  · have y0 := m_lim hp 0 0
    have y1 := m_lim hp 0 1
    have z1 := m_lim hp 1 1
    have k0 := kV_zero (p + 1 / 2) 0
    have k1 := kV_zero (p + 1 / 2 + 1) 1
    have dl := ((y0.const_mul (p + 1 / 2)).sub y1).sub z1
    have kl := (k0.const_mul (p + 1 / 2)).sub k1
    have t := (dl.mul k0).sub (y0.mul kl)
    simp only [mul_zero, sub_zero] at t
    refine t.congr fun x => ?_
    simp only [Real.rpow_zero, Real.rpow_one, pow_zero, pow_one, one_mul]
    rw [d, kD, y]; ring

/-- The integral on the real axis. -/
private theorem gP_real {p : ℝ} {x : ℝ} (hx : 0 < x) :
    gP p (1 / (2 * x) : ℝ) = ((x ^ (p + 1) * (2 ^ p)⁻¹ * N p 0 x : ℝ) : ℂ) := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => (1 + 1 / (2 * x) * t) ^ p * (t ^ p * Real.exp (-t))) 0 hx
  rw [mul_zero, smul_eq_mul] at h
  have e : gP p (1 / (2 * x) : ℝ) = ((∫ t in Ioi (0 : ℝ), (1 + 1 / (2 * x) * t) ^ p * (t ^ p * Real.exp (-t)) : ℝ) : ℂ) := by
    rw [gP, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h0 : (0 : ℝ) ≤ 1 + 1 / (2 * x) * t := by have : (0 : ℝ) < t := ht; positivity
    change (1 + ((1 / (2 * x) : ℝ) : ℂ) * (t : ℂ)) ^ (p : ℂ) * _ = _
    rw [show (1 : ℂ) + ((1 / (2 * x) : ℝ) : ℂ) * (t : ℂ) = ((1 + 1 / (2 * x) * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow h0]
    push_cast; ring
  rw [e]; congr 1
  have e2 : ∫ s in Ioi (0 : ℝ), (1 + 1 / (2 * x) * (x * s)) ^ p * ((x * s) ^ p * Real.exp (-(x * s))) = x ^ p * (2 ^ p)⁻¹ * N p 0 x := by
    rw [N, mom, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : (0 : ℝ) < s := hs
    change (1 + 1 / (2 * x) * (x * s)) ^ p * ((x * s) ^ p * Real.exp (-(x * s))) = x ^ p * (2 ^ p)⁻¹ * (s ^ 0 * wt p s * Real.exp (-x * s))
    rw [show 1 + 1 / (2 * x) * (x * s) = (s + 2) / 2 by field_simp; ring, Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow hx.le hs.le, wt, show -(x * s) = -x * s by ring]
    ring
  rw [e2] at h
  rw [Real.rpow_add_one hx.ne']
  field_simp at h ⊢
  linarith only [h]

/-- **`K_v` by the integral.** -/
theorem kV_gP {p : ℝ} (hp : -1 < p) {x : ℝ} (hx : 0 < x) :
    ((√x * (Real.exp x * kV (p + 1 / 2) x) * Real.Gamma (p + 1) : ℝ) : ℂ) = (√(Real.pi / 2) : ℝ) * gP p (1 / (2 * x) : ℝ) := by
  have hk := fun {x : ℝ} (hx : 0 < x) => (kV_pos (p + 1 / 2) hx).ne'
  have e : ∀ x : ℝ, 0 < x → √x * (Real.exp x * y p x) = x ^ (p + 1) * N p 0 x := fun x hx => by
    rw [y, Real.sqrt_eq_rpow, show p + 1 = 1 / 2 + (p + 1 / 2) by ring, Real.rpow_add hx (1 / 2)]
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (x ^ (1 / 2 : ℝ) * x ^ (p + 1 / 2) * N p 0 x) * this
  have l1 : Tendsto (fun x => x ^ (p + 1) * (2 ^ p)⁻¹ * N p 0 x) atTop (𝓝 (Real.Gamma (p + 1))) := by
    have hw : Tendsto (fun x : ℝ => ((1 / (2 * x) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => 1 / (2 * x)) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / 2)
        rw [mul_zero] at this
        exact this.congr fun x => by rw [one_div, one_div, mul_inv]
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      rwa [Complex.ofReal_zero] at this
    have h := gP_lim hp hw (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Complex.ofReal_re]; positivity)
    have := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.ofReal_re] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp, gP_real hx, Complex.ofReal_re]
  have q : y p x / kV (p + 1 / 2) x = 2 ^ p * Real.Gamma (p + 1) / √(Real.pi / 2) := by
    refine const_inf (f := fun x => y p x / kV (p + 1 / 2) x) (fun x hx => ?_) ?_ hx
    · refine ((y_has hp hx).div (kV_hasD _ hx) (hk hx)).congr_deriv ?_
      have := wr_zero hp hx
      have h0 := hk hx
      rw [show d p x / x * kV (p + 1 / 2) x - y p x * (kD (p + 1 / 2) x / x) =
        (d p x * kV (p + 1 / 2) x - y p x * kD (p + 1 / 2) x) / x by ring, this, zero_div, zero_div]
    · have t := (l1.const_mul (2 ^ p)).div (kV_inf (p + 1 / 2)) (Real.sqrt_pos.2 (half_pos Real.pi_pos)).ne'
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have h0 := hk hx
      have h1 := (Real.sqrt_pos.2 hx).ne'
      have h2 := (Real.exp_pos x).ne'
      simp only [Pi.div_apply]
      rw [show (2 : ℝ) ^ p * (x ^ (p + 1) * (2 ^ p)⁻¹ * N p 0 x) = x ^ (p + 1) * N p 0 x by field_simp, ← e x hx]
      field_simp
  rw [gP_real hx, ← Complex.ofReal_mul]; congr 1
  have h0 := hk hx
  have h3 := (Real.sqrt_pos.2 (half_pos Real.pi_pos)).ne'
  have h4 : (2 : ℝ) ^ p ≠ 0 := (by positivity : (0 : ℝ) < 2 ^ p).ne'
  have h5 := e x hx
  rw [div_eq_div_iff h0 h3] at q
  have : 2 ^ p * (√x * (Real.exp x * kV (p + 1 / 2) x) * Real.Gamma (p + 1)) = √(Real.pi / 2) * (x ^ (p + 1) * N p 0 x) := by
    rw [← h5]; linear_combination -(√x * Real.exp x) * q
  generalize kV (p + 1 / 2) x = K at *
  field_simp
  linarith only [this]

end Mathri.Special.BesselJV
