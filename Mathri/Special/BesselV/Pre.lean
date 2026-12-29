/-
The variables of the scaled `I_v` and `K_v`, for `x > 0`, `v > -1/2`: `R = √(x² + (v+½)²)`, `s = 1/(1+R)`, `p = (v+½)/R`,
`h = (v+½)/(R+x)`, `c = x/R`, `E = R - v·ln((v+½+R)/x)`, and their derivatives:
`x·R' = c²·R`, `x·s' = -s(1-s)c²`, `x·p' = -p·c²`, `x·h' = -c·h`, `x·c' = c·p²`, `x·E' = R - p/2`.
-/
module

public import Mathri.Special.BesselV.Barrier
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set Filter Topology

noncomputable def aR (v x : ℝ) : ℝ := √(x ^ 2 + (v + 1 / 2) ^ 2)
noncomputable def aS (v x : ℝ) : ℝ := 1 / (1 + aR v x)
noncomputable def aP (v x : ℝ) : ℝ := (v + 1 / 2) / aR v x
noncomputable def aH (v x : ℝ) : ℝ := (v + 1 / 2) / (aR v x + x)
noncomputable def aC (v x : ℝ) : ℝ := x / aR v x
noncomputable def aE (v x : ℝ) : ℝ := aR v x - v * Real.log ((v + 1 / 2 + aR v x) / x)

variable {v x : ℝ}

theorem aR_sq (v x : ℝ) : aR v x ^ 2 = x ^ 2 + (v + 1 / 2) ^ 2 := Real.sq_sqrt (by positivity)

theorem aR_pos (v : ℝ) (hx : 0 < x) : 0 < aR v x := Real.sqrt_pos.2 (by positivity)

theorem x_eq (v : ℝ) (hx : 0 < x) : x = aC v x * aR v x := by rw [aC, div_mul_cancel₀ _ (aR_pos v hx).ne']

theorem v_eq (v : ℝ) (hx : 0 < x) : v = aP v x * aR v x - 1 / 2 := by rw [aP, div_mul_cancel₀ _ (aR_pos v hx).ne']; ring

theorem cp_sq (v : ℝ) (hx : 0 < x) : aC v x ^ 2 + aP v x ^ 2 = 1 := by
  have h := aR_sq v x
  have h0 := (aR_pos v hx).ne'
  rw [aC, aP, div_pow, div_pow, ← add_div, h, div_self (h ▸ pow_ne_zero 2 h0)]

theorem aC_pos (v : ℝ) (hx : 0 < x) : 0 < aC v x := div_pos hx (aR_pos v hx)

theorem aP_pos (hv : 0 ≤ v) (hx : 0 < x) : 0 < aP v x := div_pos (by linarith only [hv]) (aR_pos v hx)

theorem aH_pos (hv : 0 ≤ v) (hx : 0 < x) : 0 < aH v x := div_pos (by linarith only [hv]) (add_pos (aR_pos v hx) hx)

theorem aS_pos (v : ℝ) (hx : 0 < x) : 0 < aS v x := one_div_pos.2 (by linarith only [aR_pos v hx])

theorem aS_mul (v : ℝ) (hx : 0 < x) : aS v x * aR v x = 1 - aS v x := by
  have := aR_pos v hx
  rw [aS]; field_simp; ring

theorem aS_lt (v : ℝ) (hx : 0 < x) : aS v x < 1 := by
  have := mul_pos (aS_pos v hx) (aR_pos v hx)
  rw [aS_mul v hx] at this; linarith only [this]

theorem x_le_aR (v x : ℝ) : x ≤ aR v x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem b_lt_aR (v : ℝ) (hx : 0 < x) : v + 1 / 2 < aR v x := Real.lt_sqrt_of_sq_lt (lt_add_of_pos_left _ (pow_pos hx 2))

theorem aC_le (v : ℝ) (hx : 0 < x) : aC v x ≤ 1 := (div_le_one (aR_pos v hx)).2 (x_le_aR v x)

theorem aP_lt (v : ℝ) (hx : 0 < x) : aP v x < 1 := (div_lt_one (aR_pos v hx)).2 (b_lt_aR v hx)

theorem aH_lt (v : ℝ) (hx : 0 < x) : aH v x < 1 := (div_lt_one (add_pos (aR_pos v hx) hx)).2 (by linarith only [b_lt_aR v hx, hx])

private theorem aH_sq (v : ℝ) (hx : 0 < x) : 1 + aH v x ^ 2 = 2 * aR v x / (aR v x + x) := by
  have h := aR_sq v x
  have h0 := aR_pos v hx
  rw [aH]; field_simp; linear_combination -4 * h

theorem aC_eq (v : ℝ) (hx : 0 < x) : aC v x = (1 - aH v x ^ 2) / (1 + aH v x ^ 2) := by
  have h := aR_sq v x
  have h0 := aR_pos v hx
  rw [aH_sq v hx, aC, aH]; field_simp; linear_combination -4 * h

theorem aP_eq (v : ℝ) (hx : 0 < x) : aP v x = 2 * aH v x / (1 + aH v x ^ 2) := by
  have h0 := aR_pos v hx
  rw [aH_sq v hx, aP, aH]; field_simp

/-! ## Derivatives -/

theorem aR_has (v : ℝ) (hx : 0 < x) : HasDerivAt (aR v) (aC v x ^ 2 * aR v x / x) x := by
  have h := (((hasDerivAt_pow 2 x).add_const ((v + 1 / 2) ^ 2)).sqrt (by positivity))
  refine h.congr_deriv ?_
  have h0 := aR_pos v hx
  rw [show √(x ^ 2 + (v + 1 / 2) ^ 2) = aR v x from rfl, aC]
  push_cast; field_simp

theorem aS_has (v : ℝ) (hx : 0 < x) : HasDerivAt (aS v) (aS v x * (-((1 - aS v x) * aC v x ^ 2) / x)) x := by
  have h0 := aR_pos v hx
  have h := ((aR_has v hx).const_add 1).inv (by linarith only [h0] : 1 + aR v x ≠ 0)
  have e : aS v = fun x => (1 + aR v x)⁻¹ := funext fun x => one_div _
  rw [e]
  refine h.congr_deriv ?_
  simp only
  field_simp; ring

theorem aP_has (v : ℝ) (hx : 0 < x) : HasDerivAt (aP v) (aP v x * (-aC v x ^ 2 / x)) x := by
  have h0 := aR_pos v hx
  refine ((hasDerivAt_const x (v + 1 / 2)).div (aR_has v hx) h0.ne').congr_deriv ?_
  rw [aP]; field_simp; ring

theorem aH_has (v : ℝ) (hx : 0 < x) : HasDerivAt (aH v) (aH v x * (-aC v x / x)) x := by
  have h0 := aR_pos v hx
  refine ((hasDerivAt_const x (v + 1 / 2)).div ((aR_has v hx).add (hasDerivAt_id x)) (add_pos h0 hx).ne').congr_deriv ?_
  simp only [Pi.add_apply, id]
  rw [aH, aC]; field_simp; ring

theorem aC_has (v : ℝ) (hx : 0 < x) : HasDerivAt (aC v) (aC v x * aP v x ^ 2 / x) x := by
  have h0 := aR_pos v hx
  refine ((hasDerivAt_id x).div (aR_has v hx) h0.ne').congr_deriv ?_
  have h := cp_sq v hx
  have e := x_eq v hx
  simp only [id]
  rw [show aP v x ^ 2 = 1 - aC v x ^ 2 by linear_combination h, aC]
  field_simp

theorem aE_has (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (aE v) ((aR v x - aP v x / 2) / x) x := by
  have h0 := aR_pos v hx
  have hb : 0 < v + 1 / 2 + aR v x := by linarith only [h0, hv]
  have h := (((aR_has v hx).const_add (v + 1 / 2)).div (hasDerivAt_id x) hx.ne').log (div_pos hb hx).ne'
  refine ((aR_has v hx).sub (h.const_mul v)).congr_deriv ?_
  have e := aR_sq v x
  simp only [id, Pi.div_apply]
  rw [aC, aP]
  field_simp
  have e2 : x ^ 2 = aR v x ^ 2 - (v + 1 / 2) ^ 2 := by linear_combination -e
  rw [e2]; ring

/-! ## At infinity -/

theorem aR_inf (v : ℝ) : Tendsto (aR v) atTop atTop :=
  tendsto_atTop_mono' _ (by filter_upwards [eventually_gt_atTop 0] with x hx using x_le_aR v x) tendsto_id

theorem aS_inf (v : ℝ) : Tendsto (aS v) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (aR_inf v))

theorem aP_inf (v : ℝ) : Tendsto (aP v) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (aR_inf v)

theorem aH_inf (v : ℝ) : Tendsto (aH v) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((aR_inf v).atTop_add_atTop tendsto_id)

theorem aRx_inf (v : ℝ) : Tendsto (fun x => aR v x - x) atTop (𝓝 0) := by
  have h : Tendsto (fun x => (v + 1 / 2) ^ 2 / (aR v x + x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((aR_inf v).atTop_add_atTop tendsto_id)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h0 := aR_pos v hx
  rw [div_eq_iff (add_pos h0 hx).ne']; linear_combination -(aR_sq v x)

theorem aC_inf (v : ℝ) : Tendsto (aC v) atTop (𝓝 1) := by
  have h := ((aRx_inf v).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop (aR_inf v))).const_sub 1
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h0 := aR_pos v hx
  rw [aC]; field_simp; ring

theorem aE_inf (v : ℝ) : Tendsto (fun x => aE v x - x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => (v + 1 / 2 + aR v x) / x) atTop (𝓝 1) := by
    have a : Tendsto (fun x : ℝ => (v + 1 / 2) / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := a.add ((aC_inf v).inv₀ one_ne_zero)
    rw [zero_add, inv_one] at this
    refine this.congr fun x => ?_
    rw [aC, inv_div, ← add_div]
  have h2 := (h1.log one_ne_zero).const_mul v
  rw [Real.log_one, mul_zero] at h2
  have := (aRx_inf v).sub h2
  rw [sub_zero] at this
  refine this.congr fun x => ?_
  rw [aE]; ring

end Mathri.Special.BesselV
