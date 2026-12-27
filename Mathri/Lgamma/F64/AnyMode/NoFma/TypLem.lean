/-
What `typ_spec` needs of the logarithms of the double-double, of the sum of the errors, and of the
double-double at the end.
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.F64.Class
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem log1p_near {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 48) : |Real.log (1 + r) - r| ≤ 1 / 2 ^ 95 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have n : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 := by norm_num
  have p : 0 < 1 + r := by linarith only [r1, n]
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  have q : r - 2 * r ^ 2 ≤ 1 - (1 + r)⁻¹ := by
    rw [show 1 - (1 + r)⁻¹ = r / (1 + r) by field_simp; ring, le_div_iff₀ p]
    have : 0 ≤ r ^ 2 * (1 + 2 * r) := mul_nonneg (sq_nonneg _) (by linarith only [r1, n])
    nlinarith only [this]
  have s : r ^ 2 ≤ (1 / 2 ^ 48) ^ 2 := sq_le_sq' r1 r2
  have k : 2 * ((1 : ℝ) / 2 ^ 48) ^ 2 ≤ 1 / 2 ^ 95 := by norm_num
  have z : (0 : ℝ) ≤ 1 / 2 ^ 95 := by positivity
  rw [abs_le]
  exact ⟨by linarith only [lo, q, s, k], by linarith only [up, z]⟩

theorem log_near {S V B : ℝ} (v0 : 0 < |V|) (B54 : B ≤ 1 / 2 ^ 54) (hv : |S - V| ≤ B * |V|) :
    |Real.log (|S|) - Real.log (|V|)| ≤ B + 1 / 2 ^ 105 := by
  set r := S / V - 1 with hr
  have V0 : V ≠ 0 := abs_pos.1 v0
  have rb : |r| ≤ B := by
    have e1 : r = (S - V) / V := by rw [hr]; field_simp
    rw [e1, abs_div, div_le_iff₀ v0]; exact hv
  have rb' : |r| ≤ 1 / 2 ^ 54 := rb.trans B54
  have p : 0 < 1 + r := by
    have := (abs_le.1 rb').1
    have n : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 := by norm_num
    linarith only [this, n]
  have e2 : |S| = |V| * (1 + r) := by
    have : S = V * (1 + r) := by rw [hr]; field_simp; ring
    rw [this, abs_mul, abs_of_pos p]
  rw [e2, Real.log_mul v0.ne' p.ne', add_sub_cancel_left]
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  have q : r - 2 * r ^ 2 ≤ 1 - (1 + r)⁻¹ := by
    obtain ⟨r1, -⟩ := abs_le.1 rb'
    have n : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 := by norm_num
    rw [show 1 - (1 + r)⁻¹ = r / (1 + r) by field_simp; ring, le_div_iff₀ p]
    have : 0 ≤ r ^ 2 * (1 + 2 * r) := mul_nonneg (sq_nonneg _) (by linarith only [r1, n])
    nlinarith only [this]
  have s2 : r ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := sq_le_sq' (abs_le.1 rb').1 (abs_le.1 rb').2
  have k : 2 * ((1 : ℝ) / 2 ^ 54) ^ 2 ≤ 1 / 2 ^ 105 := by norm_num
  obtain ⟨c1, c2⟩ := abs_le.1 rb
  have z : (0 : ℝ) ≤ 1 / 2 ^ 105 := by positivity
  rw [abs_le]
  exact ⟨by linarith only [lo, q, s2, k, c1], by linarith only [up, c2, z]⟩

theorem err_sum {H L W Y h a2 l c w e B : ℝ} (lc : |l + c| ≤ |l| + |c|)
    (cb : |c| ≤ 1 / 2 ^ 47) (sum : |H + L - (h + a2)| ≤ 1 / 2 ^ 96)
    (main : |h + a2 - Y| ≤ w - (|l| + w) / 2 ^ 52 + 1 / 2 ^ 52 * |l + c| + B + 1 / 2 ^ 94)
    (W1 : -(1 / 2 ^ 104) ≤ W - (w + e)) (Be : B ≤ e - 1 / 2 ^ 90) (w0 : 0 ≤ w)
    (L1b : |L| ≤ 1 / 2 ^ 45) (Wu : W ≤ 1 / 2 ^ 52) :
    |H + L - Y| + (|L| + W) / 2 ^ 52 + 1 / 2 ^ 199 ≤ W := by
  have t1 := abs_sub_le (H + L) (h + a2) Y
  have lc' := mul_le_mul_of_nonneg_left lc (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  have cb' := mul_le_mul_of_nonneg_left cb (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  have w0' : (0 : ℝ) ≤ w / 2 ^ 52 := div_nonneg w0 (by positivity)
  have L1' := div_le_div_of_nonneg_right L1b (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
  have W2 := div_le_div_of_nonneg_right Wu (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
  have n : (1 : ℝ) / 2 ^ 96 + 1 / 2 ^ 94 + 1 / 2 ^ 52 * (1 / 2 ^ 47) + 1 / 2 ^ 45 / 2 ^ 52 +
      1 / 2 ^ 52 / 2 ^ 52 + 1 / 2 ^ 199 + 1 / 2 ^ 104 ≤ 1 / 2 ^ 90 := by norm_num
  rw [add_div]
  have el0 : |l| / 2 ^ 52 = 1 / 2 ^ 52 * |l| := by ring
  rw [add_div, el0] at main
  linarith only [t1, sum, main, lc', cb', W1, Be, w0', L1', W2, n]

theorem typ_end {H1 L1 W : Binary64} {Y : ℝ} (fr1 : Fin64 H1) (fr2 : Fin64 L1)
    (fW : Fin64 W) (W0 : 0 ≤ val W) (Wu : val W ≤ 1 / 2 ^ 52) (H1l : 1 / 2 ^ 8 ≤ |val H1|)
    (H1b : |val H1| ≤ 49) (L1b : |val L1| ≤ 1 / 2 ^ 45)
    (Lr : |val L1| ≤ |val H1| * (1 / 2 ^ 49))
    (WH : val W ≤ |val H1| * (31 / 2 ^ 59) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000)
    (key : |val H1 + val L1 - Y| + (|val L1| + val W) / 2 ^ 52 + 1 / 2 ^ 199 ≤ val W) :
    (∃ M, LNAEnd H1 L1 W Y M) ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val H1| ∧ |val H1| ≤ 2 ^ (1000 : ℤ) ∧
      |val L1| ≤ |val H1| / 4 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |Y| ∧
      |val H1 + val L1 - Y| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Y| := by
  have WH' : val W ≤ |val H1| * (125 / 128 / 2 ^ 54) := by
    refine WH.trans ?_
    have m1 := mul_le_mul_of_nonneg_right H1l
      (show (0 : ℝ) ≤ 125 / 128 / 2 ^ 54 - 31 / 2 ^ 59 * (1 + 1 / 2 ^ 52) by norm_num)
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 8 * (125 / 128 / 2 ^ 54 - 31 / 2 ^ 59 * (1 + 1 / 2 ^ 52)) := by
      norm_num
    linarith only [m1, n]
  have dY : |val H1 + val L1 - Y| ≤ val W := by
    have a1' : (0 : ℝ) ≤ (|val L1| + val W) / 2 ^ 52 :=
      div_nonneg (add_nonneg (abs_nonneg _) W0) (by positivity)
    have : (0 : ℝ) ≤ 1 / 2 ^ 199 := by positivity
    linarith only [key, a1', this]
  have WH2 : val W ≤ |val H1| * (1 / 2 ^ 53) :=
    WH'.trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
  have Yl : |val H1| * (1 - 1 / 2 ^ 40) ≤ |Y| := by
    have c1 := abs_sub_abs_le_abs_sub (val H1) Y
    have c2 : |val H1 - Y| ≤ |val H1 + val L1 - Y| + |val L1| := by
      have := abs_sub (val H1 + val L1 - Y) (val L1)
      rwa [show val H1 + val L1 - Y - val L1 = val H1 - Y by ring] at this
    have c3 : |val L1| ≤ |val H1| * (1 / 2 ^ 41) :=
      Lr.trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
    
    have m2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 41 ≤ 1 / 2 ^ 40 by norm_num)
      (abs_nonneg (val H1))
    linarith only [c1, c2, c3, dY, WH2, m2]
  have Yh : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y| := by
    have m1 := mul_le_mul_of_nonneg_right H1l (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 40 by norm_num)
    refine le_trans ?_ (m1.trans Yl)
    refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -9)).trans ?_
    norm_num
  have Y0 : Y ≠ 0 := abs_pos.1 (lt_of_lt_of_le (two_zpow_pos _) Yh)
  have Yu : |Y| ≤ 50 := by
    have c2 : |Y| ≤ |val H1 + val L1| + |val H1 + val L1 - Y| := by
      have := abs_sub (val H1 + val L1) (val H1 + val L1 - Y); rwa [sub_sub_cancel] at this
    have c3 := abs_add_le (val H1) (val L1)
    have n : (1 : ℝ) / 2 ^ 45 + 1 / 2 ^ 52 ≤ 1 := by norm_num
    linarith only [c2, c3, L1b, dY, Wu, H1b, n]
  have HL : |val L1| ≤ |val H1| / 4 := by
    have m1 := mul_le_mul_of_nonneg_right H1l (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have n : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 8 * (1 / 4) := by norm_num
    linarith only [L1b, m1, n]
  have H10 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val H1| := by
    refine le_trans ?_ H1l
    refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ -8)).trans ?_
    norm_num
  have pow11 : (50 : ℝ) ≤ 2 ^ (11 : ℤ) := by norm_num
  have E : LNAEnd H1 L1 W Y |val H1| := by
    refine
      { fh := fr1, fl := fr2, fe := fW, e0 := W0, e1 := Wu.trans (by norm_num)
        hl := L1b.trans (by norm_num), hH := H1b.trans (le_trans (by norm_num) pow11)
        hm := key, hδ := ?_, hM0 := le_trans (by norm_num) H1l, hM1 := H1b.trans (by norm_num)
        hlh := HL
        hh := ?_, hY := ?_, hY1 := ?_, hY2 := ?_, hew := ?_ }
    · refine dY.trans (WH2.trans ?_)
      have m1 := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) / 2 ^ 53 ≤ 30 / 2 ^ 53 / 21 + 1 / 2 ^ 67 by norm_num) (abs_nonneg (val H1))
      linear_combination m1
    · have m1 := abs_nonneg (val H1); linarith only [m1]
    · refine le_trans ?_ Yl
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
    · exact Yh
    · exact Yu.trans (le_trans pow11 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    · refine WH2.trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have hV' : |val H1 + val L1 - Y| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Y| := by
    refine dY.trans (WH'.trans ?_)
    have m1 := mul_le_mul_of_nonneg_left Yl
      (show (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60 by norm_num)
    have m2 := mul_le_mul_of_nonneg_left
      (show (125 : ℝ) / 128 / 2 ^ 54 ≤ (1 - 1 / 2 ^ 40) * (1 / 2 ^ 54 - 1 / 2 ^ 60) by norm_num)
      (abs_nonneg (val H1))
    linear_combination m1 + m2
  refine ⟨⟨_, E⟩, H10, ?_, HL, ?_, hV'⟩
  · exact H1b.trans (le_trans (by norm_num : (49 : ℝ) ≤ 2 ^ (11 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  · exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Yh

end Mathri.Lgamma.F64.AnyMode.NoFma
