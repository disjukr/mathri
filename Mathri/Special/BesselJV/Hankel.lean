/-
**`J_v` and `Y_v` at `∞` for every real order `v ≥ 0`** (and `v > -1/2` if it is no integer):

    √x·J_v(x) - √(2/π)·cos(x - vπ/2 - π/4) → 0,   √x·Y_v(x) - √(2/π)·sin(x - vπ/2 - π/4) → 0      (`asy_jV`, `asy_yV`),

so `x·(J_v² + J_{v+1}²) → 2/π`, and the same for `Y` (`amp_jV`, `amp_yV`).

For an order that is no integer, `(π/2)·(I_{-v} - I_v)/sin(πv)` continues `K_v` to the complex plane off the negative axis, and so does the
integral of `Mathri.Special.BesselJV.KInt` (`cont`). At `-ix` the first is `J_v + iY_v` but for a factor (`hankel`), and the second goes to
`Γ(v + 1/2)`. The integer orders are those of `Mathri.Special.BesselN.Inf`.
-/
module

public import Mathri.Special.BesselJV.Real
public import Mathri.Special.BesselN.Inf
public import Mathri.Special.BesselN.Lim
public import Mathri.Special.BesselJV.Lap
import Mathri.Special.BesselJV.KInt
import Mathri.Special.BesselV.Refl
import Mathri.Special.BesselV.IReal
import Mathri.Special.BesselJ.Cont
import Mathri.Special.BesselN.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Complex Set Filter Topology Mathri.Special.BesselV Mathri.Special.BesselJ Mathri.Special.BesselN

private theorem eq_on {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane) (hg : DifferentiableOn ℂ h slitPlane)
    (e : ∀ x : ℝ, 0 < x → f x = h x) {z : ℂ} (hz : z ∈ slitPlane) : f z = h z := by
  refine (hf.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected one_mem_slitPlane ?_ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (ofReal_eq_one.1 h)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with x hx using e x hx

private theorem gc_diff (v : ℝ) : Differentiable ℂ (Ec (gc v)) := fun s => by
  have hs : Summable fun k => ‖gc v k * (‖s‖ + 1) ^ k‖ := (gc_summable v (‖s‖ + 1)).norm
  have k := differentiableOn_tsum_of_summable_norm (F := fun k (s : ℂ) => (gc v k : ℂ) * s ^ k) (U := Metric.ball 0 (‖s‖ + 1))
    hs (fun k => by fun_prop) Metric.isOpen_ball fun k w hw => by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul, norm_pow, norm_real, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ ‖s‖ + 1)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le k) (norm_nonneg _)
  exact (k s (by rw [mem_ball_zero_iff]; linarith only [])).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith only []))

private theorem half_slit {z : ℂ} (hz : z ∈ slitPlane) : z / 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with h | h
  · left; rw [show z / 2 = z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]; linarith only [h]
  · right; rw [show z / 2 = z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, im_mul_ofReal]; exact mul_ne_zero h (by norm_num)

private theorem inv_slit {z : ℂ} (hz : z ∈ slitPlane) : 1 / (2 * z) ∈ slitPlane := by
  have h2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero (slitPlane_ne_zero hz)
  have hn := normSq_pos.2 h2
  rw [mem_slitPlane_iff] at hz ⊢
  rw [one_div, inv_re, inv_im]
  rcases hz with h | h
  · left; exact div_pos (by simpa using h) hn
  · right; exact div_ne_zero (by simpa using h) hn.ne'

/-- `(z/2)^w·Σ (z²/4)^k/(k!·Γ(w+k+1))`. -/
private noncomputable def iC (w : ℝ) (z : ℂ) : ℂ := (z / 2) ^ (w : ℂ) * Ec (gc w) (z ^ 2 / 4)

private theorem iC_diff (w : ℝ) : DifferentiableOn ℂ (iC w) slitPlane := fun z hz => by
  have a : DifferentiableAt ℂ (fun z : ℂ => (z / 2) ^ (w : ℂ)) z :=
    (((hasDerivAt_id z).div_const 2).cpow_const (c := (w : ℂ)) (half_slit hz)).differentiableAt
  exact (a.mul ((gc_diff w).comp (by fun_prop : Differentiable ℂ fun z : ℂ => z ^ 2 / 4) z)).differentiableWithinAt

private theorem iC_real (w : ℝ) {x : ℝ} (hx : 0 < x) : iC w x = (iV w x : ℂ) := by
  rw [iC, iV_eq, show (x : ℂ) ^ 2 / 4 = ((x ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl, Ec_ofReal, ← gE_eq, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (half_pos hx).le]
  push_cast; rfl

/-- The factor. -/
private noncomputable def fac (p : ℝ) : ℝ := Real.Gamma (p + 1) / √(Real.pi / 2) * (Real.pi / (2 * Real.sin (Real.pi * (p + 1 / 2))))

private theorem cont {p : ℝ} (hp : -1 < p) (hs : Real.sin (Real.pi * (p + 1 / 2)) ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    gP p (1 / (2 * z)) = fac p * (z ^ (1 / 2 : ℂ) * exp z * (iC (-(p + 1 / 2)) z - iC (p + 1 / 2) z)) := by
  refine eq_on (f := fun z => gP p (1 / (2 * z))) (h := fun z => fac p * (z ^ (1 / 2 : ℂ) * exp z * (iC (-(p + 1 / 2)) z - iC (p + 1 / 2) z)))
    ?_ ?_ (fun x hx => ?_) hz
  · refine (gP_diff hp).comp ?_ fun z hz => inv_slit hz
    exact (differentiableOn_const _).div (by fun_prop) fun z hz => mul_ne_zero two_ne_zero (slitPlane_ne_zero hz)
  · refine DifferentiableOn.const_mul (DifferentiableOn.mul (fun z hz => ?_) ((iC_diff _).sub (iC_diff _))) _
    exact (((hasDerivAt_id z).cpow_const (c := (1 / 2 : ℂ)) hz).differentiableAt.mul differentiable_exp.differentiableAt).differentiableWithinAt
  · have h := kV_gP hp hx
    have hq := (Real.sqrt_pos.2 (half_pos Real.pi_pos)).ne'
    have r := iV_neg (p + 1 / 2) hx
    have e : kV (p + 1 / 2) x = Real.pi / (2 * Real.sin (Real.pi * (p + 1 / 2))) * (iV (-(p + 1 / 2)) x - iV (p + 1 / 2) x) := by
      rw [r]; have := Real.pi_ne_zero; generalize Real.sin (Real.pi * (p + 1 / 2)) = S at *; field_simp; ring
    have e2 : gP p (1 / (2 * x) : ℝ) = ((√x * (Real.exp x * kV (p + 1 / 2) x) * Real.Gamma (p + 1) / √(Real.pi / 2) : ℝ) : ℂ) := by
      rw [ofReal_div (_ * _), h, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hq)]
    change gP p (1 / (2 * (x : ℂ))) = _
    rw [show (1 : ℂ) / (2 * (x : ℂ)) = ((1 / (2 * x) : ℝ) : ℂ) by push_cast; rfl, e2, e]
    rw [iC_real _ hx, iC_real _ hx, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hx.le, ← Real.sqrt_eq_rpow, fac]
    push_cast; ring

private theorem slit_x {x : ℝ} (hx : 0 < x) : -I * (x : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hx.ne'

/-- Powers of `-ix`. -/
private theorem pow_x {x : ℝ} (hx : 0 < x) (w : ℝ) : (-I * (x : ℂ)) ^ (w : ℂ) = (x ^ w : ℝ) * exp (-(w * (Real.pi / 2) : ℝ) * I) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have l : log (-I * x) = Real.log x - Real.pi / 2 * I := by
    rw [mul_comm, log_ofReal_mul hx (by simp), log_neg_I]; ring
  rw [cpow_def_of_ne_zero (mul_ne_zero (by simp) hx'), l, sub_mul, sub_eq_add_neg, exp_add, Real.rpow_def_of_pos hx]
  push_cast; congr 2; ring

private theorem iC_x {x : ℝ} (hx : 0 < x) (w : ℝ) : iC w (-I * x) = exp (-(w * (Real.pi / 2) : ℝ) * I) * jV w x := by
  rw [iC, show -I * (x : ℂ) / 2 = -I * ((x / 2 : ℝ) : ℂ) by push_cast; ring, pow_x (half_pos hx),
    show (-I * (x : ℂ)) ^ 2 / 4 = ((-(x ^ 2 / 4) : ℝ) : ℂ) by rw [mul_pow, neg_sq, I_sq]; push_cast; ring, Ec_ofReal, ← gE_eq, jV]
  push_cast; ring

/-- **`J_v + iY_v` by the integral**, for an order that is no integer. -/
theorem hankel {v : ℝ} (hv : -1 / 2 < v) (hn : NI v) {x : ℝ} (hx : 0 < x) :
    (Real.Gamma (v + 1 / 2) : ℂ) * (√x * (jV v x + yV v x * I)) =
      √(2 / Real.pi) * exp ((x + (-(Real.pi / 4) - v * (Real.pi / 2)) : ℝ) * I) * gP (v - 1 / 2) (I * ((1 / (2 * x) : ℝ) : ℂ)) := by
  have hs := hn.sin
  have e1 : v - 1 / 2 + 1 / 2 = v := by ring
  have h := cont (p := v - 1 / 2) (by linarith only [hv]) (by rwa [e1]) (slit_x hx)
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hI := I_mul_I
  have w : 1 / (2 * (-I * (x : ℂ))) = I * ((1 / (2 * x) : ℝ) : ℂ) := by
    push_cast; field_simp; linear_combination -hI
  have r := pow_x hx (1 / 2)
  rw [show (((1 / 2 : ℝ)) : ℂ) = 1 / 2 by push_cast; rfl, ← Real.sqrt_eq_rpow] at r
  rw [w, e1, iC_x hx, iC_x hx, r, jV_refl hn, fac, e1, show v - 1 / 2 + 1 = v + 1 / 2 by ring] at h
  rw [ofReal_sub, ofReal_mul (Real.cos _), ofReal_mul (Real.sin _)] at h
  rw [h]
  set θ : ℝ := v * (Real.pi / 2) with hθ
  have t : Real.pi * v = 2 * θ := by rw [hθ]; ring
  rw [t] at hs ⊢
  -- the exponentials cancel
  have a1 : exp ((x + (-(Real.pi / 4) - θ) : ℝ) * I) * exp (-(1 / 2 * (Real.pi / 2) : ℝ) * I) * exp (-I * x) = -I * exp (-(θ : ℂ) * I) := by
    rw [← exp_add, ← exp_add, show ((x + (-(Real.pi / 4) - θ) : ℝ) : ℂ) * I + -((1 / 2 * (Real.pi / 2) : ℝ) : ℂ) * I + -I * x =
      -(Real.pi / 2 * I) + -(θ : ℂ) * I by push_cast; ring, exp_add, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have a2 : exp (-((-v * (Real.pi / 2) : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) := by rw [hθ]; push_cast; congr 1; ring
  have q : √(2 / Real.pi) * (Real.pi / 2) / √(Real.pi / 2) = 1 := by
    have p0 := half_pos Real.pi_pos
    rw [show 2 / Real.pi = (Real.pi / 2)⁻¹ by rw [inv_div], Real.sqrt_inv]
    have := Real.sq_sqrt p0.le
    have := (Real.sqrt_pos.2 p0).ne'
    field_simp; linarith only [Real.sq_sqrt p0.le]
  have q' : (√(2 / Real.pi) : ℂ) * (Real.pi / 2) / √(Real.pi / 2) = 1 := by exact_mod_cast q
  rw [a2]
  have c1 : (Real.cos (2 * θ) : ℂ) = (exp (θ * I) ^ 2 + exp (-(θ : ℂ) * I) ^ 2) / 2 := by
    rw [ofReal_cos, Complex.cos, ← exp_nat_mul, ← exp_nat_mul]; push_cast; congr 3 <;> ring
  have s1 : (Real.sin (2 * θ) : ℂ) = (exp (-(θ : ℂ) * I) ^ 2 - exp (θ * I) ^ 2) * I / 2 := by
    rw [ofReal_sin, Complex.sin, ← exp_nat_mul, ← exp_nat_mul]; push_cast; congr 4 <;> ring
  have u : exp (θ * I) * exp (-(θ : ℂ) * I) = 1 := by rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
  have hs' : (Real.sin (2 * θ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have key : exp (-(θ : ℂ) * I) * (exp (θ * I) * ((Real.cos (2 * θ) : ℂ) * jV v x - Real.sin (2 * θ) * yV v x) -
      exp (-(θ : ℂ) * I) * jV v x) * -I = Real.sin (2 * θ) * (jV v x + yV v x * I) := by
    have k1 : exp (-(θ : ℂ) * I) ^ 2 = Real.cos (2 * θ) - Real.sin (2 * θ) * I := by
      rw [c1, s1]; linear_combination ((exp (-(θ : ℂ) * I) ^ 2 - exp (θ * I) ^ 2) / 2) * hI
    linear_combination ((Real.cos (2 * θ) : ℂ) * jV v x - Real.sin (2 * θ) * yV v x) * (-I) * u + (jV v x * I) * k1 - (Real.sin (2 * θ) * jV v x) * hI
  generalize exp ((x + (-(Real.pi / 4) - θ) : ℝ) * I) = E1 at *
  generalize exp (-((1 / 2 * (Real.pi / 2) : ℝ) : ℂ) * I) = E2 at *
  generalize exp (-I * x) = E3 at *
  generalize exp (-(θ : ℂ) * I) = Em at *
  generalize exp ((θ : ℂ) * I) = Ep at *
  generalize (jV v x : ℂ) = J at *
  generalize (yV v x : ℂ) = Y at *
  push_cast
  push_cast at key hs' q'
  generalize Complex.sin (2 * (θ : ℂ)) = S at *
  generalize Complex.cos (2 * (θ : ℂ)) = C at *
  have f1 : (√(2 / Real.pi) : ℂ) * E1 * ((Real.Gamma (v + 1 / 2) : ℂ) / √(Real.pi / 2) * (Real.pi / (2 * S)) *
      (√x * E2 * E3 * (Ep * (C * J - S * Y) - Em * J))) =
      ((√(2 / Real.pi) : ℂ) * (Real.pi / 2) / √(Real.pi / 2)) * Real.Gamma (v + 1 / 2) * √x / S * ((E1 * E2 * E3) * (Ep * (C * J - S * Y) - Em * J)) := by
    ring
  refine Eq.trans ?_ f1.symm
  rw [q', a1, show -I * Em * (Ep * (C * J - S * Y) - Em * J) = Em * (Ep * (C * J - S * Y) - Em * J) * -I by ring, key]
  field_simp

private theorem asy_ni {v : ℝ} (hv : -1 / 2 < v) (hn : NI v) :
    Asy √(2 / Real.pi) (-(Real.pi / 4) - v * (Real.pi / 2)) (jV v) ∧ Asy √(2 / Real.pi) (-(Real.pi / 4) - v * (Real.pi / 2) - Real.pi / 2) (yV v) := by
  have hG := (Real.Gamma_pos_of_pos (by linarith only [hv] : 0 < v + 1 / 2)).ne'
  have hw : Tendsto (fun x : ℝ => I * ((1 / (2 * x) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 1 / (2 * x)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / 2)
      rw [mul_zero] at this
      exact this.congr fun x => by rw [one_div, one_div, mul_inv]
    have := ((continuous_ofReal.tendsto 0).comp this).const_mul I
    rwa [ofReal_zero, mul_zero] at this
  have g := gP_lim (p := v - 1 / 2) (by linarith only [hv]) hw (.of_forall fun x => by simp)
  rw [show v - 1 / 2 + 1 = v + 1 / 2 by ring] at g
  have g1 := (g.sub_const (Real.Gamma (v + 1 / 2) : ℂ)).norm.const_mul (√(2 / Real.pi) / Real.Gamma (v + 1 / 2))
  rw [sub_self, norm_zero, mul_zero] at g1
  have hG0 := (Real.Gamma_pos_of_pos (by linarith only [hv] : 0 < v + 1 / 2))
  -- the difference as a complex number
  have key : ∀ x : ℝ, 0 < x → ‖(√x * (jV v x + yV v x * I) - √(2 / Real.pi) * exp ((x + (-(Real.pi / 4) - v * (Real.pi / 2)) : ℝ) * I) : ℂ)‖ =
      √(2 / Real.pi) / Real.Gamma (v + 1 / 2) * ‖gP (v - 1 / 2) (I * ((1 / (2 * x) : ℝ) : ℂ)) - Real.Gamma (v + 1 / 2)‖ := fun x hx => by
    have h := hankel hv hn hx
    have hG' : (Real.Gamma (v + 1 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG
    have e : (√x * (jV v x + yV v x * I) - √(2 / Real.pi) * exp ((x + (-(Real.pi / 4) - v * (Real.pi / 2)) : ℝ) * I) : ℂ) =
        ((√(2 / Real.pi) / Real.Gamma (v + 1 / 2) : ℝ) : ℂ) * (exp ((x + (-(Real.pi / 4) - v * (Real.pi / 2)) : ℝ) * I) *
          (gP (v - 1 / 2) (I * ((1 / (2 * x) : ℝ) : ℂ)) - Real.Gamma (v + 1 / 2))) := by
      refine mul_left_cancel₀ hG' ?_
      rw [mul_sub, h, ofReal_div √(2 / Real.pi)]; generalize (Real.Gamma (v + 1 / 2) : ℂ) = G at *; field_simp
    rw [e, norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  constructor
  · refine squeeze_zero_norm' ?_ g1
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← key x hx]
    refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
    rw [Real.norm_eq_abs]; congr 1
    rw [sub_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re]; simp
  · refine squeeze_zero_norm' ?_ g1
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← key x hx]
    refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
    rw [Real.norm_eq_abs]; congr 1
    rw [sub_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im, ← add_sub_assoc, Real.cos_sub_pi_div_two]; simp

private theorem asy_nat (n : ℕ) :
    Asy √(2 / Real.pi) (-(Real.pi / 4) - n * (Real.pi / 2)) (jV n) ∧ Asy √(2 / Real.pi) (-(Real.pi / 4) - n * (Real.pi / 2) - Real.pi / 2) (yV n) := by
  have a := (asy_n asy_j0 asy_j1 n).1
  have b := (asy_n asy_y0 asy_y1 n).1
  rw [show -(Real.pi / 4) - Real.pi / 2 - (n : ℝ) * (Real.pi / 2) = -(Real.pi / 4) - n * (Real.pi / 2) - Real.pi / 2 by ring] at b
  constructor
  · refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [sN_jR n hx, jV_nat]
  · refine b.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [sN_yR n hx, yV_nat]

private theorem nat_of {v : ℝ} (h0 : 0 ≤ v) (h : ¬NI v) : ∃ n : ℕ, v = n := by
  have e := not_not.1 h
  have : 0 ≤ round v := by rw [← e] at h0; exact Int.cast_nonneg_iff.1 h0
  exact ⟨(round v).toNat, e.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg this).symm)⟩

/-- **`J_v` at `∞`.** -/
theorem asy_jV {v : ℝ} (hv : 0 ≤ v) : Asy √(2 / Real.pi) (-(Real.pi / 4) - v * (Real.pi / 2)) (jV v) := by
  by_cases h : NI v
  · exact (asy_ni (by linarith only [hv]) h).1
  · obtain ⟨n, rfl⟩ := nat_of hv h; exact (asy_nat n).1

/-- **`Y_v` at `∞`.** -/
theorem asy_yV {v : ℝ} (hv : 0 ≤ v) : Asy √(2 / Real.pi) (-(Real.pi / 4) - v * (Real.pi / 2) - Real.pi / 2) (yV v) := by
  by_cases h : NI v
  · exact (asy_ni (by linarith only [hv]) h).2
  · obtain ⟨n, rfl⟩ := nat_of hv h; exact (asy_nat n).2

/-- The amplitude from the asymptotic forms of two orders. -/
theorem amp_of {a φ : ℝ} {f g : ℝ → ℝ} (hf : Asy a φ f) (hg : Asy a (φ - Real.pi / 2) g) : Amp (a ^ 2) f g := by
  have b : ∀ {h : ℝ → ℝ} {ψ : ℝ}, Asy a ψ h → Tendsto (fun x => (√x * h x - a * Real.cos (x + ψ)) * (√x * h x + a * Real.cos (x + ψ))) atTop (𝓝 0) :=
    fun {h ψ} hh => by
      have m : Tendsto (fun x => |√x * h x - a * Real.cos (x + ψ)| * (|√x * h x - a * Real.cos (x + ψ)| + 2 * |a|)) atTop (𝓝 0) := by
        have := hh.abs.mul (hh.abs.add_const (2 * |a|)); simpa using this
      refine squeeze_zero_norm (fun x => ?_) m
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have c := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x + ψ)) (abs_nonneg a)
      rw [← abs_mul, mul_one] at c
      have t := abs_add_le (√x * h x - a * Real.cos (x + ψ)) (2 * (a * Real.cos (x + ψ)))
      rw [abs_mul 2, abs_two] at t
      rw [show √x * h x + a * Real.cos (x + ψ) = √x * h x - a * Real.cos (x + ψ) + 2 * (a * Real.cos (x + ψ)) by ring]
      linarith only [t, c]
  have s := ((b hf).add (b hg)).add_const (a ^ 2)
  rw [add_zero, zero_add] at s
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have q := Real.sq_sqrt hx.le
  have r := Real.sin_sq_add_cos_sq (x + φ)
  rw [show x + (φ - Real.pi / 2) = x + φ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  linear_combination (f x ^ 2 + g x ^ 2) * q - a ^ 2 * r

theorem a_sq : √(2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by have := Real.pi_pos; positivity)

theorem amp_jV {v : ℝ} (hv : 0 ≤ v) : Amp (2 / Real.pi) (jV v) (jV (v + 1)) := by
  have h := asy_jV (add_nonneg hv zero_le_one)
  rw [show -(Real.pi / 4) - (v + 1) * (Real.pi / 2) = -(Real.pi / 4) - v * (Real.pi / 2) - Real.pi / 2 by ring] at h
  rw [← a_sq]; exact amp_of (asy_jV hv) h

theorem amp_yV {v : ℝ} (hv : 0 ≤ v) : Amp (2 / Real.pi) (yV v) (yV (v + 1)) := by
  have h := asy_yV (add_nonneg hv zero_le_one)
  rw [show -(Real.pi / 4) - (v + 1) * (Real.pi / 2) - Real.pi / 2 = -(Real.pi / 4) - v * (Real.pi / 2) - Real.pi / 2 - Real.pi / 2 by ring] at h
  rw [← a_sq]; exact amp_of (asy_yV hv) h

end Mathri.Special.BesselJV
