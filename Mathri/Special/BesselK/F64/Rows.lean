/-
The function in the rows of the binary64 `K_n`: `kF n x = 8·e^x·K_n(x)` for `x > 0` (and 1 elsewhere, so that it is positive
everywhere), from its Taylor coefficients (`tayKF`), and for large `x` by the asymptotic series (`serKF`).
-/
module

public import Mathri.Special.BesselI.F64.Tay
public import Mathri.Special.BesselI.F64.FarSer
import Mathri.Special.BesselK.Int

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.Poly Mathri.Real Mathri.Special.Ball Mathri.Special.BesselI Mathri.Special.BesselI.F64 Mathri.Special.F64.TayRow

/-! ## Positivity -/

private theorem k1_pos {x : ℝ} (hx : 0 < x) : 0 < kR 1 x := by
  have h := (Real.exp_pos (-x)).trans_le (mul_kR_one_bounds hx).1
  exact pos_of_mul_pos_right h hx.le

private theorem k0_pos {x : ℝ} (hx : 0 < x) : 0 < kR 0 x := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (kR 0) (fun x => -kR 1 x) (by linarith only : x < x + 1)
    (fun y hy => (hasDerivAt_kR_zero (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_kR_zero (hx.trans hy.1))
  have h1 := k1_pos (hx.trans hc.1)
  have h2 := kR_zero_nonneg (x + 1)
  rw [add_sub_cancel_left, div_one] at e
  linarith only [e, h1, h2]

theorem lapK_pos {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 0 < x) : 0 < lapK n 0 x := by
  have h0 := k0_pos hx
  have h1 := k1_pos hx
  rw [kR_eq_lap] at h0 h1
  have p0 := pos_of_mul_pos_right h0 (Real.exp_pos _).le
  have p1 := pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have h01 := lapK_nonneg hx 1
  have h02 := lapK_nonneg hx 2
  interval_cases n
  · exact p0
  · exact p1
  · rw [lapK_two hx]; simp only [zero_add] at h01 h02 ⊢; linarith only [p0, h01, h02]

/-! ## The function of the rows -/

/-- `8·e^x·K_n(x)`. -/
noncomputable def kF (n : ℕ) (x : ℝ) : ℝ := if x ≤ 0 then 1 else 2 ^ 3 * lapK n 0 x

theorem kF_of_pos {n : ℕ} {x : ℝ} (hx : 0 < x) : kF n x = 2 ^ 3 * lapK n 0 x := ite_eq_right (not_le.2 hx)

theorem kF_pos {n : ℕ} (hn : n ≤ 2) (x : ℝ) : 0 < kF n x := by
  unfold kF
  split_ifs with h
  · exact one_pos
  · exact mul_pos (by positivity) (lapK_pos hn (not_le.1 h))

/-- **`Tay` of a row.** -/
theorem tayKF {P N Ne Ns Nl g e n j a en : ℕ} {G₀ : B} (hG : In P G₀ gK) {C : RowC}
    (h : tayKOK P 3 N Ne Ns Nl g e n j a en G₀ C = true) : Tay (kF n) ((a : ℝ) / 2 ^ j) C := by
  have t := tayK hG h
  simp only [tayKOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, h2⟩, h3⟩, h4⟩ := h
  have hv : C.v - C.u ≤ C.b := by
    unfold coefOK at h4; split at h4
    · exact absurd h4 Bool.false_ne_true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact h4.1.2
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have h3' : 8 * ((C.b : ℝ) + en) + 2 ^ C.s ≤ 8 * (a * 2 ^ (C.s - j)) := by exact_mod_cast h3
  have hv' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast hv
  have e : (a : ℝ) / 2 ^ j = a * 2 ^ (C.s - j) / 2 ^ C.s := by
    conv_rhs => rw [h2, pow_add, Nat.add_sub_cancel_left]
    field_simp
  have en0 : (0 : ℝ) ≤ en := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ C.b := Nat.cast_nonneg _
  have c0 : 0 < (a : ℝ) / 2 ^ j := by rw [e]; exact div_pos (by linarith only [h3', hs, en0, b0]) hs
  obtain ⟨t1, t2⟩ := t
  refine ⟨by rw [kF_of_pos c0]; exact t1, fun z h1 h2 => ?_⟩
  have z0 : 0 < (a : ℝ) / 2 ^ j + z := by
    have : 0 < (a : ℝ) / 2 ^ j + ((C.u : ℝ) - C.v) / 2 ^ C.s := by
      rw [e, ← add_div]; exact div_pos (by linarith only [h3', hs, en0, hv']) hs
    linarith only [this, h1]
  rw [kF_of_pos c0, kF_of_pos z0]
  exact t2 z h1 h2

/-! ## Large arguments -/

/-- The factor of `gK'`. -/
noncomputable def κK : ℝ := 2 ^ 3 * √(Real.pi / 2)
def qK : ℚ := 2 ^ 3 * (kK / 2 ^ 140)

theorem κK_pos : 0 < κK := by have := Real.pi_pos; unfold κK; positivity

theorem κK_ok : |κK - qK| ≤ ((1 / 2 ^ 122 : ℚ) : ℝ) := by
  have h := mul_le_mul_of_nonneg_left BesselI.F64.κK_ok (by positivity : (0 : ℝ) ≤ 2 ^ 67)
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 67), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 67)] at h
  have e : 2 ^ 67 * (BesselI.F64.κK - BesselI.F64.qK) = κK - qK := by
    unfold κK qK BesselI.F64.κK BesselI.F64.qK; push_cast; ring
  rw [e] at h
  exact h.trans (by push_cast; norm_num)

/-- **`8·√a·e^a·K_n(a)`.** -/
theorem serKF {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |2 ^ 3 * (√a * lapK n 0 a) - κK * pv (gK' 28 n) (1 / a)| ≤ ((1 / 2 ^ 68 : ℚ) : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (serK ha hn) (by positivity : (0 : ℝ) ≤ 2 ^ 67)
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 67), ← abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 67)] at h
  have e : 2 ^ 67 * (1 / 2 ^ 64 * (√a * lapK n 0 a) - BesselI.F64.κK * pv (gK' 28 n) (1 / a)) =
      2 ^ 3 * (√a * lapK n 0 a) - κK * pv (gK' 28 n) (1 / a) := by
    unfold κK BesselI.F64.κK; ring
  rw [e] at h
  exact h.trans (by push_cast; norm_num)

end Mathri.Special.BesselK.F64
