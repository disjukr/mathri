/-
The tails and `-707 ≤ x < -40` of `Mathri.Special.Logistic.F64.AnyMode.lgF`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaFn
public import Mathri.Special.Logistic.Spec
import Mathri.Special.F64.QuotMaskM.Spec
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.Exact
import Mathri.Special.F64.TrigQuotM
import Mathri.Special.F64.NearU
import Mathri.Special.F64.UlpRel
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Real.Exp2
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.FastSum
import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem of1 : Fin64 (ExecFloat.Binary.ofNatBits wOne : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wOne : Binary64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at v
  exact ⟨f, v⟩

theorem two_pow {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

theorem m3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by
  rw [zpow_neg, one_div]; norm_cast

theorem exp_le_two (t : ℝ) (k : ℤ) (h : t / Real.log 2 ≤ k) : Real.exp t ≤ 2 ^ k := by
  rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_le_exp (t : ℝ) (k : ℤ) (h : (k : ℝ) ≤ t / Real.log 2) : 2 ^ k ≤ Real.exp t := by
  rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem l2 : (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

/-- `logistic x` is `e^x/(1 + e^x)`. -/
theorem lg_alt (x : ℝ) : logistic x = Real.exp x / (1 + Real.exp x) := by
  unfold logistic
  rw [Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  ring

theorem ulp_low {v : ℝ} (hv : 0 < v) : 1 / 2 ^ 53 * v ≤ ulp v := by
  have u := ulp_ge v
  rwa [abs_of_pos hv, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u

/-- **From `40` up.** -/
theorem one_arm {t : ℝ} (ht : 40 ≤ t) : |1 - logistic t| ≤ ulp (logistic t) := by
  have p := logistic_pos t
  have q := logistic_lt_one t
  have e : 1 - logistic t ≤ Real.exp (-t) := by
    have h := Real.exp_pos (-t)
    have : 1 - logistic t = Real.exp (-t) * logistic t := by
      unfold logistic; field_simp; ring
    rw [this]; exact mul_le_of_le_one_right h.le q.le
  have s : Real.exp (-t) ≤ 2 ^ (-57 : ℤ) := by
    refine exp_le_two _ _ ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    push_cast
    linarith only [ht, l2.2]
  have h57 : (2 : ℝ) ^ (-57 : ℤ) = 1 / 2 ^ 57 := by rw [zpow_neg, one_div]; norm_cast
  rw [h57] at s
  have half : 1 / 2 ≤ logistic t := by
    have : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 := by norm_num
    linarith only [e, s, this]
  have u := ulp_low p
  have h4 := mul_le_mul_of_nonneg_left half (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h5 : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 ^ 53 * (1 / 2) := by norm_num
  rw [abs_of_nonneg (by linarith only [q])]
  linarith only [e, s, h4, h5, u]

/-- **Below `-707`**: the faithful `exp`. -/
theorem far_arm {t f : ℝ} (ht : t ≤ -707) (hf : |f - Real.exp t| ≤ ulp (Real.exp t)) :
    |f - logistic t| ≤ 4 * ulp (logistic t) := by
  have p := logistic_pos t
  have hE := Real.exp_pos t
  have E1 : Real.exp t ≤ 2 ^ (-60 : ℤ) := by
    refine exp_le_two _ _ ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    push_cast
    linarith only [ht, l2.2]
  have E2 : Real.exp t ≤ 1 / 2 ^ 60 := E1.trans (le_of_eq (by rw [zpow_neg, one_div]; norm_cast))
  have ev : Real.exp t - logistic t = logistic t * Real.exp t := by
    rw [lg_alt]; field_simp; ring
  have vle : logistic t ≤ Real.exp t := by
    have := mul_nonneg p.le hE.le
    linarith only [ev, this]
  have le2 : Real.exp t ≤ 2 * logistic t := by
    have : logistic t * Real.exp t ≤ logistic t * 1 :=
      mul_le_mul_of_nonneg_left (E2.trans (by norm_num)) p.le
    linarith only [ev, this]
  have u2 : ulp (Real.exp t) ≤ 2 * ulp (logistic t) :=
    ulp_le_two (by rw [abs_of_pos hE, abs_of_pos p]; exact le2)
  have d : |Real.exp t - logistic t| ≤ ulp (logistic t) := by
    rw [ev, abs_of_nonneg (mul_nonneg p.le hE.le)]
    refine (mul_le_mul_of_nonneg_left (E2.trans (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53)) p.le).trans ?_
    rw [mul_comm]; exact ulp_low p
  have h := abs_sub_le f (Real.exp t) (logistic t)
  have u0 : 0 ≤ ulp (logistic t) := le_trans (mul_nonneg (by positivity) p.le) (ulp_low p)
  linarith only [h, hf, d, u2, u0]

/-- The kernel's value at `z`: `th + fl` near `T = e^z·2^-ie`. -/
theorem ker {m : Mode} {z : Binary64} (hz : Fin64 z) (ha : |val z| < 708) :
    ∃ (ie : ℤ) (T : ℝ), -1022 ≤ ie ∧ ie ≤ 1021 ∧ expW (acKerNf m z).2.2 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (acKerNf m z).1 ∧ Fin64 (acKerNf m z).2.1 ∧
      1 ≤ val (acKerNf m z).1 ∧ val (acKerNf m z).1 ≤ 2 ∧
      |val (acKerNf m z).2.1| ≤ val (acKerNf m z).1 / 2 ^ 12 ∧
      |val (acKerNf m z).1 + val (acKerNf m z).2.1 - T| ≤ T / 2 ^ 60 ∧
      99 / 100 ≤ T ∧ T ≤ 3 ∧ Real.exp (val z) = T * 2 ^ ie := by
  obtain ⟨ie, h1, h2, h3, f1, f2, a1, a2, a3, a4⟩ := acKerNf_spec m hz ha
  refine ⟨ie, (2 : ℝ) ^ (val z / Real.log 2 - ie), h1, h2, h3, f1, f2, a1, a2, a3, ?_⟩
  generalize hT : (2 : ℝ) ^ (val z / Real.log 2 - ie) = T at a4 ⊢
  have b := abs_le.1 a3
  have d := abs_le.1 a4
  have S1 : (99 : ℝ) / 100 ≤ T := by
    linarith only [a1, b.1, d.2, show (0 : ℝ) < 13 / 2 ^ 65 by positivity,
      show (13 : ℝ) / 2 ^ 65 ≤ 1 / 1000 by norm_num]
  have S2 : T ≤ 3 := by
    linarith only [a1, a2, b.2, d.1, show (13 : ℝ) / 2 ^ 65 ≤ 1 / 1000 by norm_num]
  refine ⟨a4.trans ?_, S1, S2, ?_⟩
  · have h : (13 : ℝ) / 2 ^ 65 * 2 ≤ 1 / 2 ^ 60 * (99 / 100) := by norm_num
    have h' := mul_le_mul_of_nonneg_left S1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 60)
    linarith only [a2, h, h', show (0 : ℝ) ≤ 13 / 2 ^ 65 by positivity]
  · rw [← hT, Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    congr 1; ring

/-- **`-707 ≤ x < -40`**: `e^x`. -/
theorem near_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hlo : -707 ≤ val x) (hhi : val x < -40) :
    let t := acKerNf m x
    Fin64 (lgE m t.1 t.2.1 t.2.2) ∧
      |val (lgE m t.1 t.2.1 t.2.2) - logistic (val x)| ≤ ulp (logistic (val x)) := by
  have ha : |val x| < 708 := by
    rw [abs_of_neg (by linarith only [hhi])]; linarith only [hlo]
  obtain ⟨ie, T, i1, i2, eW, fth, ffl, a1, a2, a3, a4, T1, T2, eT⟩ := ker (m := m) hx ha
  intro t
  set th := t.1 with hth
  set fl := t.2.1 with hfl
  have p := logistic_pos (val x)
  have hE := Real.exp_pos (val x)
  have E1 : Real.exp (val x) ≤ 2 ^ (-57 : ℤ) := by
    refine exp_le_two _ _ ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    push_cast
    linarith only [hhi, l2.2]
  have E2 : Real.exp (val x) ≤ 1 / 2 ^ 57 := E1.trans (le_of_eq (by rw [zpow_neg, one_div]; norm_cast))
  have pk := two_zpow_pos ie
  have pk' := two_zpow_pos (-ie)
  set v := logistic (val x) with hv
  set w := v * 2 ^ (-ie) with hw
  have wv : w * 2 ^ ie = v := by
    rw [hw, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have wp : 0 < w := mul_pos p pk'
  have ev : Real.exp (val x) - v = v * Real.exp (val x) := by
    rw [hv, lg_alt]; field_simp; ring
  have Tw : T - w = w * Real.exp (val x) := by
    have e : T = Real.exp (val x) * 2 ^ (-ie) := by
      rw [eT, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    calc T - w = (Real.exp (val x) - v) * 2 ^ (-ie) := by rw [e, hw]; ring
      _ = w * Real.exp (val x) := by rw [ev, hw]; ring
  have wT : w ≤ T := by
    have := mul_nonneg wp.le hE.le
    linarith only [Tw, this]
  have Tw2 : T ≤ 2 * w := by
    have : w * Real.exp (val x) ≤ w * 1 := mul_le_mul_of_nonneg_left (E2.trans (by norm_num)) wp.le
    linarith only [Tw, this]
  have w0 : 99 / 200 ≤ w := by linarith only [T1, Tw2]
  have err : |w - (val th + val fl)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |w| := by
    rw [abs_of_pos wp]
    have h1 := abs_sub_le w T (val th + val fl)
    have h2 : |w - T| ≤ w * (1 / 2 ^ 57) := by
      rw [abs_sub_comm, Tw, abs_of_nonneg (mul_nonneg wp.le hE.le)]
      exact mul_le_mul_of_nonneg_left E2 wp.le
    have h3 : |T - (val th + val fl)| ≤ 2 * w / 2 ^ 60 := by
      rw [abs_sub_comm]; exact a4.trans (div_le_div_of_nonneg_right Tw2 (by positivity))
    have h4 : (1 : ℝ) / 2 ^ 57 + 2 / 2 ^ 60 ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60 := by norm_num
    have := mul_le_mul_of_nonneg_right h4 wp.le
    linarith only [h1, h2, h3, this]
  have big : (2 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    (zpow_one (2 : ℝ)).symm.le.trans (two_pow (by norm_num))
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 99 / 200 := by
    refine (two_pow (by norm_num : (-1000 : ℤ) ≤ -3)).trans ?_
    rw [m3]; norm_num
  have thp : 0 ≤ val th := le_trans zero_le_one a1
  obtain ⟨fy, ey⟩ := fixDD_faithful hm fth ffl
    (by rw [abs_of_nonneg thp]; exact (small.trans (by norm_num)).trans a1)
    (by rw [abs_of_nonneg thp]; exact a2.trans big)
    (by
      rw [abs_of_nonneg thp]
      exact a3.trans (div_le_div_of_nonneg_left thp (by norm_num) (by norm_num)))
    (v := w) (by rw [abs_of_pos wp]; exact small.trans w0) (by rwa [abs_sub_comm])
  set y := fixDD m th fl with hy
  have uw : ulp w ≤ 1 / 2 ^ 52 * w := by
    have := ulp_le_rel_mul (v := w) (by rw [abs_of_pos wp]; exact small.trans w0)
    rwa [abs_of_pos wp] at this
  have yb := abs_le.1 (ey.trans uw)
  have yw : w / 2 ≤ val y := by
    have : (1 : ℝ) / 2 ^ 52 * w ≤ w / 2 := by
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2) wp.le
      linarith only [this]
    linarith only [yb.1, this]
  have y0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := (two_pow (by norm_num : (-1022 : ℤ) ≤ -3)).trans_eq m3
    exact h.trans (by linarith only [w0, yw])
  have vlo : (2 : ℝ) ^ (-1021 : ℤ) ≤ v := by
    have h : (2 : ℝ) ^ (-1020 : ℤ) ≤ Real.exp (val x) := by
      refine two_le_exp _ _ ?_
      rw [le_div_iff₀ Mathri.Real.log2_pos]
      push_cast
      linarith only [hlo, l2.1]
    have h2 : (2 : ℝ) ^ (-1020 : ℤ) = 2 * 2 ^ (-1021 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num
    have : v * Real.exp (val x) ≤ v * 1 := mul_le_mul_of_nonneg_left (E2.trans (by norm_num)) p.le
    linarith only [h, h2, ev, this]
  have yv : v / 2 ≤ val y * 2 ^ ie := by
    have := mul_le_mul_of_nonneg_right yw pk.le
    rw [div_mul_eq_mul_div, wv] at this
    exact this
  have y1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y * 2 ^ ie := by
    refine le_trans ?_ yv
    rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]
    exact vlo
  have y2 : val y * 2 ^ ie < 2 ^ (1024 : ℤ) := by
    have h1 : val y * 2 ^ ie ≤ 2 * v := by
      have h2 : val y ≤ 2 * w := by
        have : (1 : ℝ) / 2 ^ 52 * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by norm_num) wp.le
        linarith only [yb.2, this]
      have := mul_le_mul_of_nonneg_right h2 pk.le
      rwa [mul_assoc, wv] at this
    have h3 : v < 1 := logistic_lt_one _
    refine (h1.trans (by linarith only [h3] : 2 * v ≤ 2)).trans_lt ?_
    exact (zpow_one (2 : ℝ)).symm.le.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have sw := scale_word fy ie y0 y1 y2
  have e : lgE m th fl t.2.2 = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold lgE; rw [← hy, show expW t.2.2 = _ from eW]
  rw [e]
  refine ⟨sw.1, ?_⟩
  rw [sw.2]
  have v1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ v := (two_pow (by norm_num)).trans vlo
  have uv : ulp w * 2 ^ ie = ulp v := by
    have h := ulp_mul_two_zpow (v := w) ie
      (by rw [abs_of_pos wp]; refine le_trans ?_ w0
          refine (two_pow (by norm_num : (-1022 : ℤ) ≤ -3)).trans ?_
          rw [m3]; norm_num)
      (by rw [wv, abs_of_pos p]; exact v1022)
    rw [wv] at h; exact h.symm
  rw [← wv, ← sub_mul, abs_mul, abs_of_pos pk, wv, ← uv]
  exact mul_le_mul_of_nonneg_right ey pk.le

end Mathri.Special.Logistic.F64.AnyMode
