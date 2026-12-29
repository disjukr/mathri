/-
`I_v` and `K_v` as `x → ∞`, and bounds of their logarithmic derivatives.

* `kD_sq`: `(x·K_v')² ≥ (x² + v²)·K_v²`, for `(x·K_v')² - (x² + v²)·K_v²` has the derivative `-2x·K_v²` and the limit 0 at `∞`;
* `iD_sq`: `(x·I_v')² ≤ (x² + v²)·I_v²`, for the same reason from 0;
* `iD_ge`: `x·I_v' ≥ (√(x² + (v+1)²) - 1)·I_v`: `(x·I_v' + I_v)² - (x² + (v+1)²)·I_v²` has the derivative `2(x·I_{v+1})²/x`;
* `kV_inf`: `√x·e^x·K_v → √(π/2)`: `K_0 ≤ K_v ≤ K_n` for `|v| ≤ n`, and the recurrence from `n = 0, 1`;
* `iV_inf`: `√x·e^(-x)·I_v → 1/√(2π)`, from the Wronskian and `I_{v+1}/I_v → 1`.
-/
module

public import Mathri.Special.BesselV.Wron
import Mathri.Special.BesselK.Far
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set Filter Topology Mathri.Special.BesselK Mathri.Special.SqrtSer

/-- A function with a derivative `≤ 0` on `x > 0` is at most its limit at 0. -/
theorem le_lim0 {f f' : ℝ → ℝ} {l : ℝ} (h : ∀ x, 0 < x → HasDerivAt f (f' x) x) (h0 : ∀ x, 0 < x → f' x ≤ 0)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) {x : ℝ} (hx : 0 < x) : f x ≤ l := by
  have a : AntitoneOn f (Ioi 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h y (by simpa using hy)).hasDerivWithinAt) fun y hy => h0 y (by simpa using hy)
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact a hy.1 hx hy.2.le

/-- A function with a derivative `≤ 0` from `x₀` on is at least its limit at `∞`. -/
theorem ge_limI {f f' : ℝ → ℝ} {l x₀ : ℝ} (h : ∀ x, x₀ ≤ x → HasDerivAt f (f' x) x) (h0 : ∀ x, x₀ ≤ x → f' x ≤ 0)
    (hl : Tendsto f atTop (𝓝 l)) {x : ℝ} (hx : x₀ ≤ x) : l ≤ f x := by
  have a : AntitoneOn f (Ici x₀) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀) (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h y (interior_subset hy)).hasDerivWithinAt) fun y hy => h0 y (interior_subset hy)
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact a hx (hx.trans hy) hy

/-! ## At infinity -/

private theorem inv_lim (c : ℝ) : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id

private theorem lap_lim0 : Tendsto (fun x => √x * lapK 0 0 x) atTop (𝓝 √(Real.pi / 2)) := by
  rw [← gM_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (inv_lim (bin 1 * gM 1 / 4))
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h := lapK_ser hx 0 one_pos
  rw [Finset.sum_range_one] at h
  simp only [pow_zero, div_one, one_mul, add_zero, pow_one] at h
  rw [Real.norm_eq_abs]
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · rw [bin, one_mul]
  · field_simp

private theorem lap_lim1 : Tendsto (fun x => √x * lapK 0 1 x) atTop (𝓝 0) := by
  have h2 := (inv_lim (gM 1 / 4 * 2)).add ((inv_lim (bin 1 * gM 2 / 16 * 2)).mul (inv_lim 1))
  rw [zero_mul, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg (Real.sqrt_nonneg x) (lapK_nonneg hx 1)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := (abs_le.1 (lapK_ser hx 1 one_pos)).2
    rw [Finset.sum_range_one] at h
    simp only [pow_zero, one_mul, zero_add, pow_one, bin.eq_1, show 1 + 1 = 2 from rfl] at h
    have e : gM 1 / 4 * 2 / x + bin 1 * gM 2 / 16 * 2 / x * (1 / x) = 2 * (gM 1 / (4 * x) + bin 1 * (gM 2 / (4 * x) ^ 2)) := by field_simp; ring
    rw [e]; linarith only [h]

private theorem nat_lim : ∀ n : ℕ, Tendsto (fun x => √x * (Real.exp x * kV n x)) atTop (𝓝 √(Real.pi / 2)) ∧
    Tendsto (fun x => √x * (Real.exp x * kV (n + 1) x)) atTop (𝓝 √(Real.pi / 2)) := fun n => by
  have e : ∀ (k : ℕ) (x : ℝ), √x * (Real.exp x * kV k x) = √x * lapK k 0 x := fun k x => by
    rw [kV_nat, kR_eq_lap, ← mul_assoc (Real.exp x), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  induction n with
  | zero =>
    refine ⟨lap_lim0.congr fun x => (e 0 x).symm, ?_⟩
    have := lap_lim0.add lap_lim1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h := e 1 x
    rw [Nat.cast_one] at h
    rw [Nat.cast_zero, zero_add, h, lapK_one hx]; ring
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.2, ?_⟩
    have := ih.1.add ((inv_lim (2 * (n + 1))).mul ih.2)
    rw [zero_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, kV_rec n hx]; ring

/-- **`K_v` at infinity.** -/
theorem kV_inf (v : ℝ) : Tendsto (fun x => √x * (Real.exp x * kV v x)) atTop (𝓝 √(Real.pi / 2)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge |v|
  have hm : ∀ {a b x : ℝ}, 0 < x → |a| ≤ |b| → √x * (Real.exp x * kV a x) ≤ √x * (Real.exp x * kV b x) := fun hx h =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kV_mono h hx) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (nat_lim 0).1 (nat_lim n).1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact hm hx (by rw [Nat.cast_zero, abs_zero]; exact abs_nonneg v)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact hm hx (by rw [abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]; exact hn)

/-- `x^k·K_v → 0`. -/
theorem kV_zero (v : ℝ) (k : ℕ) : Tendsto (fun x => x ^ k * kV v x) atTop (𝓝 0) := by
  have h := (kV_inf v).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg (pow_pos hx k).le (kV_pos v hx).le
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h0 : 0 < x := lt_of_lt_of_le one_pos hx
    have e : √x * (Real.exp x * kV v x) * (x ^ k * Real.exp (-x)) = √x * (x ^ k * kV v x) := by
      rw [Real.exp_neg]; field_simp
    rw [e]
    exact le_mul_of_one_le_left (mul_nonneg (pow_pos h0 k).le (kV_pos v h0).le) (Real.one_le_sqrt.2 hx)

/-! ## The logarithmic derivatives -/

theorem kD_sq (v : ℝ) {x : ℝ} (hx : 0 < x) : (x ^ 2 + v ^ 2) * kV v x ^ 2 ≤ kD v x ^ 2 := by
  have hd : ∀ y, x ≤ y → HasDerivAt (fun x => kD v x ^ 2 - (x ^ 2 + v ^ 2) * kV v x ^ 2) (-(2 * y * kV v y ^ 2)) y := fun y hy => by
    have hy := hx.trans_le hy
    refine (((kD_has v hy).pow 2).sub ((((hasDerivAt_pow 2 y).add_const (v ^ 2))).mul ((kV_hasD v hy).pow 2))).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; field_simp; ring
  have h1 := kV_zero (v + 1) 1
  have h2 := kV_zero v 0
  have h3 := kV_zero v 1
  simp only [pow_one, pow_zero, one_mul] at h1 h2 h3
  have hl := (((h2.const_mul v).sub h1).pow 2).sub ((h3.pow 2).add ((h2.pow 2).const_mul (v ^ 2)))
  rw [show (v * 0 - 0) ^ 2 - ((0 : ℝ) ^ 2 + v ^ 2 * 0 ^ 2) = 0 by ring] at hl
  have := ge_limI hd (fun y hy => by have := hx.trans_le hy; exact neg_nonpos.2 (by positivity))
    (hl.congr fun y => by rw [kD]; ring) le_rfl
  linarith only [this]

theorem kD_neg {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : kD v x < 0 := by
  have h := kV_has (v := -v) hx
  have e : kD v x = -(v * kV v x + x * kV (v - 1) x) := by
    have := kV_rec (v - 1) hx
    rw [show v - 1 + 2 = v + 1 by ring, show v - 1 + 1 = v by ring] at this
    rw [kD, this]; field_simp; ring
  rw [e, neg_lt_zero]
  have := mul_pos hx (kV_pos (v - 1) hx)
  have := mul_nonneg hv (kV_pos v hx).le
  linarith

/-- **`-x·K_v'/K_v ≥ √(x² + v²)`.** -/
theorem kD_le {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : kD v x ≤ -(√(x ^ 2 + v ^ 2) * kV v x) := by
  have h := Real.sqrt_le_sqrt (kD_sq v hx)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (kV_pos v hx).le, Real.sqrt_sq_eq_abs, abs_of_neg (kD_neg hv hx)] at h
  linarith only [h]

theorem iV_c0 {v : ℝ} (hv : 0 ≤ v) : ∃ c, Tendsto (iV v) (𝓝[>] 0) (𝓝 c) ∧ Tendsto (fun x => x * iV (v + 1) x) (𝓝[>] 0) (𝓝 0) := by
  have hc : ∀ {w : ℝ}, 0 ≤ w → Continuous (iV w) := fun {w} hw => by
    have e : iV w = fun x => (x / 2) ^ w * gE w (x ^ 2 / 4) := funext fun x => iV_eq w x
    rw [e]
    exact ((continuous_id.div_const 2).rpow_const fun _ => .inr hw).mul ((gE_cont w).comp (by fun_prop))
  refine ⟨_, ((hc hv).tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  have := (continuous_id.mul (hc (by linarith only [hv] : 0 ≤ v + 1))).tendsto 0
  simp only [id, zero_mul, Pi.mul_apply] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem iD_sq {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : iD v x ^ 2 ≤ (x ^ 2 + v ^ 2) * iV v x ^ 2 := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun x => iD v x ^ 2 - (x ^ 2 + v ^ 2) * iV v x ^ 2) (-(2 * y * iV v y ^ 2)) y := fun y hy => by
    refine (((iD_has v hy).pow 2).sub ((((hasDerivAt_pow 2 y).add_const (v ^ 2))).mul ((iV_hasD v hy).pow 2))).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; field_simp; ring
  obtain ⟨c, h1, h2⟩ := iV_c0 hv
  have hl := ((h2.pow 2).add ((h2.mul h1).const_mul (2 * v))).sub ((x_lim.pow 2).mul (h1.pow 2))
  rw [show (0 : ℝ) ^ 2 + 2 * v * (0 * c) - 0 ^ 2 * c ^ 2 = 0 by ring] at hl
  have := le_lim0 hd (fun y hy => neg_nonpos.2 (by positivity)) (hl.congr fun y => by rw [iD]; ring) hx
  linarith only [this]

theorem iD_nonneg {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : 0 ≤ iD v x :=
  add_nonneg (mul_nonneg hv (iV_pos (by linarith only [hv]) hx).le) (mul_nonneg hx.le (iV_pos (by linarith only [hv]) hx).le)

/-- **`x·I_v'/I_v ≥ √(x² + (v+1)²) - 1`.** -/
theorem iD_ge {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : (√(x ^ 2 + (v + 1) ^ 2) - 1) * iV v x ≤ iD v x := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun x => (x ^ 2 + (v + 1) ^ 2) * iV v x ^ 2 - (iD v x + iV v x) ^ 2)
      (-(2 * (y * iV (v + 1) y) ^ 2 / y)) y := fun y hy => by
    refine ((((hasDerivAt_pow 2 y).add_const ((v + 1) ^ 2)).mul ((iV_hasD v hy).pow 2)).sub
      (((iD_has v hy).add (iV_hasD v hy)).pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply]
    rw [show y * iV (v + 1) y = iD v y - v * iV v y by rw [iD]; ring]
    push_cast; field_simp; ring
  obtain ⟨c, h1, h2⟩ := iV_c0 hv
  have hl := ((x_lim.pow 2).mul (h1.pow 2)).sub ((h2.pow 2).add ((h2.mul h1).const_mul (2 * (v + 1))))
  rw [show (0 : ℝ) ^ 2 * c ^ 2 - (0 ^ 2 + 2 * (v + 1) * (0 * c)) = 0 by ring] at hl
  have h := le_lim0 hd (fun y hy => neg_nonpos.2 (by positivity)) (hl.congr fun y => by rw [iD]; ring) hx
  have hp := iV_pos (by linarith only [hv] : -1 < v) hx
  have h := Real.sqrt_le_sqrt (sub_nonpos.1 h)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le, Real.sqrt_sq (add_nonneg (iD_nonneg hv hx) hp.le)] at h
  linarith only [h]

/-- **`x·I_v'/I_v ≤ √(x² + v²)`.** -/
theorem iD_le {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : iD v x ≤ √(x ^ 2 + v ^ 2) * iV v x := by
  have hp := iV_pos (by linarith only [hv] : -1 < v) hx
  have h := Real.sqrt_le_sqrt (iD_sq hv hx)
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le, Real.sqrt_sq (iD_nonneg hv hx)] at h

private theorem rat_lim {v : ℝ} (hv : 0 ≤ v) : Tendsto (fun x => iV (v + 1) x / iV v x) atTop (𝓝 1) := by
  have hl := (inv_lim (v + 1)).const_sub 1
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hp := iV_pos (by linarith only [hv] : -1 < v) hx
    have h := iD_ge hv hx
    have h1 : x ≤ √(x ^ 2 + (v + 1) ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right h1 hp.le
    rw [iD] at h
    rw [le_div_iff₀ hp, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hx]
    linarith only [h, h2]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hp := iV_pos (by linarith only [hv] : -1 < v) hx
    have h := iD_le hv hx
    have h1 : √(x ^ 2 + v ^ 2) ≤ x + v := Real.sqrt_le_iff.2 ⟨by linarith only [hv, hx], by nlinarith only [mul_nonneg hx.le hv]⟩
    have h2 := mul_le_mul_of_nonneg_right h1 hp.le
    rw [iD] at h
    rw [div_le_one hp]
    exact le_of_mul_le_mul_left (by linarith only [h, h2]) hx

/-- **`I_v` at infinity.** -/
theorem iV_inf {v : ℝ} (hv : 0 ≤ v) : Tendsto (fun x => √x * (Real.exp (-x) * iV v x)) atTop (𝓝 (1 / √(2 * Real.pi))) := by
  have h := (kV_inf (v + 1)).add ((rat_lim hv).mul (kV_inf v))
  have p0 := Real.sqrt_pos.2 (half_pos Real.pi_pos)
  rw [one_mul] at h
  have h := h.inv₀ (add_pos p0 p0).ne'
  have e : (√(Real.pi / 2) + √(Real.pi / 2))⁻¹ = 1 / √(2 * Real.pi) := by
    rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), one_div, two_mul]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hp := iV_pos (by linarith only [hv] : -1 < v) hx
  have w := wr_ik v hx
  have s := Real.sqrt_pos.2 hx
  have s2 := Real.mul_self_sqrt hx.le
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Real.exp_neg]
  have := (Real.exp_pos x).ne'
  field_simp
  linear_combination w + (iV v x * kV (v + 1) x + iV (v + 1) x * kV v x) * s2

end Mathri.Special.BesselV
