/-
Bounds of `I₀`, `I₁`, `I₂` for the ends of the binary64 programs: positive (`lapI_pos`), close to the first term of the series
near 0 (`iR_small`), beyond `2^1024` from 716 on (`iR_big`).
-/
module

public import Mathri.Special.BesselI.F64.FarSer
public import Mathri.Special.BesselI.Order
import Mathri.Special.BesselI.Anchor
import Mathri.Real.ListPoly
import Mathri.Real.Log2
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Finset Mathri.Real Mathri.Poly Mathri.Special.BesselI Mathri.Special.BesselI.F64

theorem lapI_pos (n : ℕ) (x : ℝ) : 0 < lapI n 0 x := by
  rw [lapI_zero_eq]
  have hs : 0 ≤ x ^ 2 / 4 := by positivity
  have h := ((ic_small n).summable (x ^ 2 / 4)).le_tsum 0 (fun k _ => mul_nonneg (ic_pos n k).le (pow_nonneg hs k))
  rw [pow_zero, mul_one] at h
  have : 0 < E (ic n) (x ^ 2 / 4) := (ic_pos n 0).trans_le h
  positivity

/-- **Near 0**: the first term, up to `a²/2` relatively. -/
theorem iR_small (n : ℕ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    a ^ n / 2 ^ n / n.factorial ≤ iR n a ∧ iR n a ≤ a ^ n / 2 ^ n / n.factorial * (1 + a ^ 2 / 2) := by
  have hs : 0 ≤ a ^ 2 / 4 := by positivity
  have h := ((ic_small n).summable (a ^ 2 / 4)).le_tsum 0 (fun k _ => mul_nonneg (ic_pos n k).le (pow_nonneg hs k))
  have a2 : a ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have t := (abs_le.1 (E_ic_tail hs (N := 1) (by push_cast; linarith only [a2]) n)).2
  rw [sum_range_one, pow_zero, mul_one] at t
  rw [pow_zero, mul_one] at h
  have e0 : ic n 0 = 1 / n.factorial := by simp [ic]
  have e1 : ic n 1 ≤ ic n 0 := by
    rw [ic_succ]; push_cast
    exact div_le_self (ic_pos n 0).le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; norm_num)
  have p := mul_le_mul_of_nonneg_right e1 hs
  have q : 0 ≤ a ^ n / 2 ^ n := by positivity
  rw [iR_eq, div_pow, div_eq_mul_one_div _ (n.factorial : ℝ), ← e0, mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left h q, mul_le_mul_of_nonneg_left ?_ q⟩
  change E (ic n) (a ^ 2 / 4) - ic n 0 ≤ _ at t
  linarith only [t, p, pow_one (a ^ 2 / 4) ▸ t]

private theorem tail_ok : ∀ n < 3, (4 : ℚ) / 5 * mI n + 1 / 31 * pabs (gI 46 n).tail (1 / 31) ≤ (gI 46 n).headD 0 := by decide +kernel

/-- `√a·e^(-a)·I_n(a)` is not small. -/
theorem lapI_low {n : ℕ} (hn : n ≤ 2) {a : ℝ} (ha : 31 ≤ a) : 1 / 4 ≤ √a * (a ^ n * lapI n 0 a) := by
  have a0 : 0 < a := by linarith only [ha]
  have t0 : 0 ≤ 1 / a := by positivity
  have t1 : 1 / a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) ha
  have m0 : (0 : ℝ) < mI n := by
    have : 0 < mI n := by unfold mI; split_ifs <;> norm_num
    exact_mod_cast this
  have hp : 4 / 5 * (mI n : ℝ) ≤ pv (gI 46 n) (1 / a) := by
    have h := (Rat.cast_le (K := ℝ)).2 (tail_ok n (by omega))
    push_cast at h
    have b := abs_pv_le (r := 1 / 31) (s := 1 / a) (by rw [abs_of_nonneg t0]; push_cast; exact t1) (gI 46 n).tail
    have e : pv (gI 46 n) (1 / a) = ((gI 46 n).headD 0 : ℚ) + 1 / a * pv (gI 46 n).tail (1 / a) := by
      cases gI 46 n <;> simp [pv]
    rw [e]
    have k0 := (abs_nonneg _).trans b
    have k1 := mul_le_mul t1 b (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg t0, ← abs_mul, abs_of_nonneg t0] at k1
    have k2 := (abs_le.1 k1).1
    linarith only [h, k2]
  have hs := (abs_le.1 (serI ha hn)).1
  have hk : 39 / 100 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity))]
    have : √(2 * Real.pi) ≤ 251 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by have := Real.pi_lt_d4; norm_num; linarith only [this]⟩
    linarith only [this]
  have k3 : 2 ^ 16 * (39 / 100) * (4 / 5) ≤ κI n * pv (gI 46 n) (1 / a) := by
    have e : 2 ^ 16 * (39 / 100) * (4 / 5) = 2 ^ 16 / (mI n : ℝ) * (39 / 100) * (4 / 5 * mI n) := by field_simp
    rw [e]
    unfold κI
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) hp (by positivity) (by positivity)
  push_cast at hs
  norm_num at hs k3 ⊢
  linarith only [hs, k3]

/-- **Beyond the finite numbers.** -/
theorem iR_big {n : ℕ} (hn : n ≤ 2) {a : ℝ} (ha : 716 ≤ a) : 2 ^ 1024 ≤ iR n a := by
  have a0 : 0 < a := by linarith only [ha]
  have h := lapI_low hn (by linarith only [ha] : 31 ≤ a)
  rw [iR_eq_lap]
  set L := a ^ n * lapI n 0 a
  have L0 : 0 < L := mul_pos (pow_pos a0 n) (lapI_pos n a)
  set d := Real.exp (a - 716)
  have d0 : 0 < d := Real.exp_pos _
  have r : √a ≤ 27 * d := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 := Real.add_one_le_exp (a - 716)
    have e2 : 1 ≤ d := Real.one_le_exp (by linarith only [ha])
    have e3 := mul_le_mul_of_nonneg_left e2 d0.le
    rw [mul_pow, sq d]
    linarith only [e1, e3, ha, e2]
  have e : 2 ^ 1031 * d ≤ Real.exp a := by
    have h2 : (2 : ℝ) ^ 1031 ≤ Real.exp 716 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 1031), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have := Mathri.Real.log2_lt
      push_cast; linarith only [this]
    have := mul_le_mul_of_nonneg_right h2 d0.le
    rwa [← Real.exp_add, add_sub_cancel] at this
  have k1 : 1 / 4 ≤ 27 * d * L := h.trans (mul_le_mul_of_nonneg_right r L0.le)
  have k2 := mul_le_mul_of_nonneg_right e L0.le
  rw [show a ^ n * (Real.exp a * lapI n 0 a) = Real.exp a * L by ring]
  refine le_trans ?_ k2
  have e7 : (2 : ℝ) ^ 1031 = 2 ^ 1024 * 128 := by rw [show (1031 : ℕ) = 1024 + 7 from rfl, pow_add]; norm_num
  have k3 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 2 ^ 1024)
  rw [e7]
  have p : (0 : ℝ) < 2 ^ 1024 := by positivity
  generalize (2 : ℝ) ^ 1024 = X at *
  have k4 := mul_pos (mul_pos p d0) L0
  linarith only [k3, k4]

end Mathri.Special.BesselIn.F64
