/-
The logarithm of the rows of `Y_n`: `lg` for every `x` of binary32 (`lg_all`) and its product with `2/π` (`kl_ok`).
-/
module

public import Mathri.Special.BesselN.F32.Rows
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem le_1023 {z : ℝ} {k : ℕ} (h : |z| ≤ 2 ^ k) (hk : k ≤ 1023) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hk)

private theorem ulp_le' (v : ℝ) : ulp v ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1021 := by
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) |v| with h | h
  · have hv : 0 < |v| := lt_of_lt_of_le (by positivity) h
    obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow (x := |v|) (y := 2) hv (by norm_num)
    have hE : -1021 ≤ E + 1 := by
      by_contra hc
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : E + 1 ≤ -1022)
      linarith only [this, h2, h]
    refine (ulp_le_of_lt (abs_pos.1 hv) hE h2).trans ?_
    rw [show E + 1 - 53 = -52 + E by ring, zpow_add₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
    linarith only [this, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1021)]
  · have h1 : ulp v ≤ ulp ((2 : ℝ) ^ (-1022 : ℤ)) := Model.ulpAt_mono fmt (by rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1022 : ℤ))]; exact h.le)
    have h2 := ulp_le_of_lt (v := (2 : ℝ) ^ (-1022 : ℤ)) (E := -1021) (by positivity) le_rfl (by
      rw [abs_of_pos (by positivity)]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
    have h3 : (2 : ℝ) ^ (-1021 - 53 : ℤ) ≤ 1 / 2 ^ 1021 := by
      rw [show (1 : ℝ) / 2 ^ 1021 = 2 ^ (-1021 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 / 2 ^ 52 * |v| := by positivity
    exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_left this)

/-- `lg` for every `x` of binary32. -/
theorem lg_all (fma : Bool) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 150 ≤ val x) :
    Fin64 (lg fma x) ∧ |val (lg fma x) - Real.log (val x)| ≤ 1 / 2 ^ 32 * |Real.log (val x)| + 1 / 2 ^ 1000 := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
    refine le_trans ?_ h0
    rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have key : Fin64 (lg fma x) ∧ |val (lg fma x) - Real.log (val x) / 1| ≤ 2 ^ ((20 : ℕ) : ℤ) * ulp (Real.log (val x) / 1) := by
    cases fma
    · exact Mathri.Log.lnFastN_spec Mathri.Log.F64.NoFma.PnData.inst20 Mathri.Log.F64.NoFma.PnData.one20 hx hn
    · exact Mathri.Log.lnFast_spec Mathri.Log.F64.P20.Data.inst Mathri.Log.F64.P20.Data.one hx hn
  rw [div_one, zpow_natCast] at key
  refine ⟨key.1, key.2.trans ?_⟩
  have u := mul_le_mul_of_nonneg_left (ulp_le' (Real.log (val x))) (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  refine u.trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) (by norm_num)
private theorem kd_ok : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883 : Binary64) ∧
    |val (ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883 : Binary64) - 2 / Real.pi| ≤ 1 / 2 ^ 53 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe45f306dc9c883) (q := 5734161139222659 / 9007199254740992) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]
  have p0 := Real.pi_pos
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  push_cast
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ p0]; norm_num at a ⊢; linarith only [a]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ p0]; norm_num at b ⊢; linarith only [b]

/-- `(2/π)·log x`. -/
theorem kl_ok (fma : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 150 ≤ val x) (h1 : val x ≤ 20) :
    let L := lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883
    Fin64 L ∧ |val L - 2 / Real.pi * Real.log (val x)| ≤ 33 / 2 ^ 37 * (2 / Real.pi * |Real.log (val x)|) + 1 / 2 ^ 190 ∧
      |Real.log (val x)| ≤ 128 ∧ 2 / Real.pi * |Real.log (val x)| ≤ 128 ∧ |val L| ≤ 2 ^ 8 := by
  intro L
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨f, e⟩ := lg_all fma fx h0
  obtain ⟨fk, ek⟩ := kd_ok
  have l1 : |Real.log (val x)| ≤ 128 := by
    have a := Real.log_le_log (by positivity) h0
    rw [one_div, Real.log_inv, Real.log_pow] at a
    have b := Real.log_two_lt_d9
    have c := Real.log_le_sub_one_of_pos hx0
    rw [abs_le]; push_cast at a; norm_num at b; constructor <;> linarith only [a, b, c, h1]
  have p0 := Real.pi_pos
  have k0 : 0 < 2 / Real.pi := by positivity
  have k1 : 2 / Real.pi ≤ 1 := by rw [div_le_one p0]; exact Real.two_le_pi
  have k2 : 1 / 2 ≤ 2 / Real.pi := by rw [le_div_iff₀ p0]; linarith only [Real.pi_le_four]
  set κ := 2 / Real.pi
  set l := Real.log (val x)
  have m1 := abs_le_of_sub e
  have m2 := abs_le_of_sub ek
  rw [abs_of_pos k0] at m2
  have e3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 195 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have a1 : |κ * (val (lg fma x) - l)| ≤ 1 / 2 ^ 32 * (κ * |l|) + 1 / 2 ^ 195 := by
    rw [abs_mul, abs_of_pos k0]
    have := mul_le_mul_of_nonneg_left (e.trans (add_le_add le_rfl e3)) k0.le
    have h : κ * (1 / 2 ^ 195) ≤ 1 / 2 ^ 195 := mul_le_of_le_one_left (by positivity) k1
    linarith only [this, h]
  have kl : 1 / 2 * |l| ≤ κ * |l| := mul_le_mul_of_nonneg_right k2 (abs_nonneg _)
  have kl' : κ * |l| ≤ |l| := mul_le_of_le_one_left (abs_nonneg _) k1
  have m1' : |val (lg fma x)| ≤ 2 * |l| + 1 / 2 ^ 195 := by
    refine m1.trans ?_
    have := abs_nonneg l
    have h : 1 / 2 ^ 32 * |l| ≤ 1 * |l| := mul_le_mul_of_nonneg_right (by norm_num) this
    linarith only [h, e3]
  have a2 : |val (lg fma x) * (val (ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883 : Binary64) - κ)| ≤
      (2 * |l| + 1 / 2 ^ 195) * (1 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul m1' ek (abs_nonneg _) (by positivity)
  set c := val (ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883 : Binary64)
  have a3 : |val (lg fma x) * c| ≤ (2 * |l| + 1 / 2 ^ 195) * 2 := by
    rw [abs_mul]
    refine mul_le_mul m1' (m2.trans ?_) (abs_nonneg _) (by positivity)
    have : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [this, k1]
  have a4 : (2 * |l| + 1 / 2 ^ 195) * 2 ≤ 2 ^ 10 := by norm_num; linarith only [l1]
  have fL : Fin64 L := mul_fin f fk (le_1023 (a3.trans a4) (by norm_num))
  have r := rn_err (val (lg fma x) * c)
  rw [← mul_val fL] at r
  change |val L - _| ≤ _ at r
  have t1 := abs_add_le (val L - val (lg fma x) * c) (val (lg fma x) * (c - κ) + κ * (val (lg fma x) - l))
  rw [show val L - val (lg fma x) * c + (val (lg fma x) * (c - κ) + κ * (val (lg fma x) - l)) = val L - κ * l by ring] at t1
  have t2 := abs_add_le (val (lg fma x) * (c - κ)) (κ * (val (lg fma x) - l))
  have fin : |val L - κ * l| ≤ 33 / 2 ^ 37 * (κ * |l|) + 1 / 2 ^ 190 := by
    norm_num [-abs_mul] at r t1 t2 a1 a2 a3 kl ⊢
    linarith only [r, t1, t2, a1, a2, a3, kl, abs_nonneg l]
  refine ⟨fL, fin, l1, kl'.trans l1, ?_⟩
  have := abs_le_of_sub fin
  rw [abs_mul, abs_of_pos k0] at this
  norm_num at this ⊢; linarith only [this, kl', l1]

end Mathri.Special.BesselN.F32
