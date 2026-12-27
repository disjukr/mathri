/-
The numerator of the remainder in `Mathri.Special.F64.qmF`.
-/
module

public import Mathri.Special.F64.QuotMaskM
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The rounding of a product or quotient away from the subnormals, relatively. -/
theorem qm_rel (m : Mode) {z : ℝ} (hz : (2 : ℝ) ^ (-1000 : ℤ) ≤ |z|) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| := by
  have h := roundAtM_relErr m (z := z)
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1000)).trans hz)
  rwa [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at h

/-- A rounding of any value, with an absolute floor. -/
theorem qm_err (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAtM_err m z
  rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at h
  have h2 : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  linarith only [h, h2]

private theorem pw {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

set_option maxRecDepth 20000 in
/-- The numerator: `N - qh·D + e1 - qh·e2`, computed within `|N|/2^69`. -/
theorem qm_num (m : Mode) {N e1 D e2 qh dh : Binary64} (fN : Fin64 N) (f1 : Fin64 e1)
    (fD : Fin64 D) (f2 : Fin64 e2) (fqh : Fin64 qh) (fdh : Fin64 dh)
    (N0 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val N|) (N1 : |val N| ≤ 2 ^ (100 : ℤ))
    (D1 : |val D| ≤ 2 ^ (390 : ℤ)) (aN : 0 < |val N|) (aD : 0 < |val D|)
    (he1 : |val e1| ≤ |val N| / 2 ^ 45) (he2 : |val e2| ≤ |val D| / 2 ^ 45)
    (gdl : OnGrid (val D - val dh)) (dd : |val D - val dh| ≤ 1 / 2 ^ 25 * |val D|)
    (gP : OnGrid (val qh * val dh)) (qD : |val qh * val D - val N| ≤ |val N| / 2 ^ 24)
    (bqD : |val qh * val D| ≤ 2 * |val N|) (eP : |val qh * val dh - val N| ≤ |val N| / 2 ^ 23) :
    let n := ExecFloat.Binary.sub (ExecFloat.Binary.add (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub N (ExecFloat.Binary.mul qh dh m) m)
      (ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m) m) e1 m)
      (ExecFloat.Binary.mul qh e2 m) m
    Fin64 n ∧ |val n - (val N + val e1 - val qh * (val D + val e2))| ≤ |val N| / 2 ^ 69 ∧
      |val n| ≤ |val N| / 2 ^ 21 := by
  intro n' 
  have big : (2 : ℝ) ^ (600 : ℤ) ≤ 2 ^ (1023 : ℤ) := pw (by norm_num)
  have big1 : |val N| * 8 ≤ 2 ^ (600 : ℤ) := by
    refine (mul_le_mul N1 (show (8 : ℝ) ≤ 2 ^ (500 : ℤ) by
      rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]; exact pw (by norm_num)) (by norm_num)
      (two_zpow_pos _).le).trans (le_of_eq ?_)
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have bP : |val qh * val dh| ≤ 2 * |val N| := by
    have := abs_sub_abs_le_abs_sub (val qh * val dh) (val N)
    have h4 : |val N| / 2 ^ 23 ≤ |val N| := div_le_self aN.le (by norm_num)
    linarith only [this, eP, h4]
  obtain ⟨fP, vP⟩ := mulM_exact m fqh fdh (by linarith only [bP, big1, big, aN]) gP
  have gNP : OnGrid (val N - val qh * val dh) := by
    have h := abs_le.1 eP
    have gN := onGrid_val fN
    have key : (val N ≤ 2 * (val qh * val dh) ∧ val qh * val dh ≤ 2 * val N) ∨
        (-val N ≤ 2 * -(val qh * val dh) ∧ -(val qh * val dh) ≤ 2 * -val N) := by
      have h4 : |val N| / 2 ^ 23 ≤ |val N| / 2 := div_le_div_of_nonneg_left aN.le (by norm_num) (by norm_num)
      rcases le_total 0 (val N) with h0 | h0
      · rw [abs_of_nonneg h0] at h h4
        exact .inl ⟨by linarith only [h.1, h4, h0], by linarith only [h.2, h4, h0]⟩
      · rw [abs_of_nonpos h0] at h h4
        exact .inr ⟨by linarith only [h.2, h4, h0], by linarith only [h.1, h4, h0]⟩
    rcases key with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← sterbenz gN gP a b]; exact onGrid_roundAt _
    · have h' : OnGrid (-val N - -(val qh * val dh)) := by
        rw [← sterbenz (onGrid_neg gN) (onGrid_neg gP) a b]; exact onGrid_roundAt _
      have := onGrid_neg h'
      rwa [show -(-val N - -(val qh * val dh)) = val N - val qh * val dh by ring] at this
  have bNP : |val N - val qh * val dh| ≤ |val N| := by
    rw [abs_sub_comm]; exact eP.trans (div_le_self aN.le (by norm_num))
  obtain ⟨fa, va⟩ := subM_exact m fN fP (by rw [vP]; linarith only [bNP, big1, big, aN])
    (by rw [vP]; exact gNP)
  rw [vP] at va
  obtain ⟨fdl, vdl⟩ := subM_exact m fD fdh (by
      have h := dd.trans (mul_le_of_le_one_left aD.le (by norm_num))
      exact h.trans (D1.trans (pw (by norm_num)))) gdl
  -- the other terms
  have bqdl : |val qh * (val D - val dh)| ≤ |val N| / 2 ^ 23 := by
    have h1 : |val qh * (val D - val dh)| ≤ 1 / 2 ^ 25 * |val qh * val D| := by
      rw [abs_mul, abs_mul, ← mul_assoc, mul_comm (1 / 2 ^ 25 : ℝ) |val qh|, mul_assoc]
      exact mul_le_mul_of_nonneg_left dd (abs_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left bqD (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 25)
    have h5 : 1 / 2 ^ 25 * (2 * |val N|) ≤ |val N| / 2 ^ 23 := by
      have : (1 : ℝ) / 2 ^ 25 * 2 ≤ 1 / 2 ^ 23 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h4, h5]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ |val N| / 2 ^ 90 := by
    have h1 : (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
    have h2 : (2 : ℝ) ^ (-100 : ℤ) / 2 ^ 90 = 2 ^ (-190 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_natCast (2 : ℝ) 90, ← zpow_neg, ← zpow_add₀ (by norm_num)]; norm_num
    rw [h1]
    exact (pw (by norm_num : (-1000 : ℤ) ≤ -190)).trans
      (h2 ▸ div_le_div_of_nonneg_right N0 (by positivity))
  obtain ⟨fm, vm⟩ := mulM_spec m fqh fdl (by
    rw [vdl]; linarith only [bqdl, big1, big, aN, div_le_self aN.le (by norm_num : (1 : ℝ) ≤ 2 ^ 23)])
  have em : |val (ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m) -
      val qh * (val D - val dh)| ≤ |val N| / 2 ^ 74 := by
    rw [vm, vdl]
    refine (qm_err m _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left bqdl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h2 : 1 / 2 ^ 52 * (|val N| / 2 ^ 23) + |val N| / 2 ^ 90 ≤ |val N| / 2 ^ 74 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 23) + 1 / 2 ^ 90 ≤ 1 / 2 ^ 74 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, tiny]
  generalize hw : ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m = w at *
  have bw : |val w| ≤ |val N| / 2 ^ 22 := by
    have h := abs_sub_abs_le_abs_sub (val w) (val qh * (val D - val dh))
    have h2 : |val N| / 2 ^ 74 + |val N| / 2 ^ 23 ≤ |val N| / 2 ^ 22 := by
      have : (1 : ℝ) / 2 ^ 74 + 1 / 2 ^ 23 ≤ 1 / 2 ^ 22 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h, h2, em, bqdl]
  -- `r = N - qh·D`
  generalize hAd : ExecFloat.Binary.sub N (ExecFloat.Binary.mul qh dh m) m = a at *
  have eaw : val a - val w = (val N - val qh * val D) - (val w - val qh * (val D - val dh)) := by
    rw [va]; ring
  have baw : |val a - val w| ≤ |val N| / 2 ^ 23 := by
    rw [eaw]
    have h := abs_sub (val N - val qh * val D) (val w - val qh * (val D - val dh))
    rw [abs_sub_comm (val N)] at h
    have h2 : |val N| / 2 ^ 24 + |val N| / 2 ^ 74 ≤ |val N| / 2 ^ 23 := by
      have : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 74 ≤ 1 / 2 ^ 23 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h, h2, em, qD]
  obtain ⟨fb, vb⟩ := subM_spec m fa fm (by
    linarith only [baw, big1, big, aN, div_le_self aN.le (by norm_num : (1 : ℝ) ≤ 2 ^ 23)])
  have eb : |val (ExecFloat.Binary.sub a w m) - (val a - val w)| ≤ |val N| / 2 ^ 74 := by
    rw [vb]
    refine (qm_err m _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left baw (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h2 : 1 / 2 ^ 52 * (|val N| / 2 ^ 23) + |val N| / 2 ^ 90 ≤ |val N| / 2 ^ 74 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 23) + 1 / 2 ^ 90 ≤ 1 / 2 ^ 74 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, tiny]
  generalize hb : ExecFloat.Binary.sub a w m = b at *
  have bbe : |val b + val e1| ≤ |val N| / 2 ^ 22 := by
    have h1 := abs_add_le (val b) (val e1)
    have h2 := abs_sub_abs_le_abs_sub (val b) (val a - val w)
    have h3 : |val N| / 2 ^ 45 + |val N| / 2 ^ 23 + |val N| / 2 ^ 74 ≤ |val N| / 2 ^ 22 := by
      have : (1 : ℝ) / 2 ^ 45 + 1 / 2 ^ 23 + 1 / 2 ^ 74 ≤ 1 / 2 ^ 22 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, h3, eb, baw, he1]
  obtain ⟨fc, vc⟩ := addM_spec m fb f1 (by
    linarith only [bbe, big1, big, aN, div_le_self aN.le (by norm_num : (1 : ℝ) ≤ 2 ^ 22)])
  have ec : |val (ExecFloat.Binary.add b e1 m) - (val b + val e1)| ≤ |val N| / 2 ^ 73 := by
    rw [vc]
    refine (qm_err m _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left bbe (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h2 : 1 / 2 ^ 52 * (|val N| / 2 ^ 22) + |val N| / 2 ^ 90 ≤ |val N| / 2 ^ 73 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 22) + 1 / 2 ^ 90 ≤ 1 / 2 ^ 73 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, tiny]
  generalize hc : ExecFloat.Binary.add b e1 m = c at *
  have bqe : |val qh * val e2| ≤ |val N| / 2 ^ 44 := by
    have h1 : |val qh * val e2| ≤ |val qh * val D| / 2 ^ 45 := by
      rw [abs_mul, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left he2 (abs_nonneg _)
    refine h1.trans ((div_le_div_of_nonneg_right bqD (by positivity)).trans (le_of_eq (by ring)))
  obtain ⟨fe, ve⟩ := mulM_spec m fqh f2 (by
    linarith only [bqe, big1, big, aN, div_le_self aN.le (by norm_num : (1 : ℝ) ≤ 2 ^ 44)])
  have ee : |val (ExecFloat.Binary.mul qh e2 m) - val qh * val e2| ≤ |val N| / 2 ^ 89 := by
    rw [ve]
    refine (qm_err m _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left bqe (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h2 : 1 / 2 ^ 52 * (|val N| / 2 ^ 44) + |val N| / 2 ^ 90 ≤ |val N| / 2 ^ 89 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 44) + 1 / 2 ^ 90 ≤ 1 / 2 ^ 89 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, tiny]
  generalize hg : ExecFloat.Binary.mul qh e2 m = g at *
  -- the numerator
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = val N + val e1 - val qh * (val D + val e2) := ⟨_, rfl⟩
  have ecg : val c - val g - R = (val c - (val b + val e1)) + (val b - (val a - val w)) -
      (val w - val qh * (val D - val dh)) - (val g - val qh * val e2) := by
    rw [va, hR]; ring
  have ecg' : |val c - val g - R| ≤ |val N| / 2 ^ 71 := by
    rw [ecg]
    have h1 := abs_sub ((val c - (val b + val e1)) + (val b - (val a - val w)) -
      (val w - val qh * (val D - val dh))) (val g - val qh * val e2)
    have h2 := abs_sub ((val c - (val b + val e1)) + (val b - (val a - val w)))
      (val w - val qh * (val D - val dh))
    have h3 := abs_add_le (val c - (val b + val e1)) (val b - (val a - val w))
    have h4 : |val N| / 2 ^ 73 + |val N| / 2 ^ 74 + |val N| / 2 ^ 74 + |val N| / 2 ^ 89 ≤
        |val N| / 2 ^ 71 := by
      have : (1 : ℝ) / 2 ^ 73 + 1 / 2 ^ 74 + 1 / 2 ^ 74 + 1 / 2 ^ 89 ≤ 1 / 2 ^ 71 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, h3, h4, ec, eb, em, ee]
  have bR : |R| ≤ |val N| / 2 ^ 22 := by
    have e : R = (val N - val qh * val D) + val e1 - val qh * val e2 := by rw [hR]; ring
    have h1 := abs_sub ((val N - val qh * val D) + val e1) (val qh * val e2)
    have h2 := abs_add_le (val N - val qh * val D) (val e1)
    rw [abs_sub_comm (val N)] at h2
    have h3 : |val N| / 2 ^ 24 + |val N| / 2 ^ 45 + |val N| / 2 ^ 44 ≤ |val N| / 2 ^ 22 := by
      have : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 45 + 1 / 2 ^ 44 ≤ 1 / 2 ^ 22 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    rw [e]; linarith only [h1, h2, h3, qD, he1, bqe]
  have bcg : |val c - val g| ≤ |val N| / 2 ^ 21 := by
    have h := abs_sub_abs_le_abs_sub (val c - val g) R
    have h2 : |val N| / 2 ^ 71 + |val N| / 2 ^ 22 ≤ |val N| / 2 ^ 21 := by
      have : (1 : ℝ) / 2 ^ 71 + 1 / 2 ^ 22 ≤ 1 / 2 ^ 21 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h, h2, ecg', bR]
  obtain ⟨fn, vn⟩ := subM_spec m fc fe (by
    linarith only [bcg, big1, big, aN, div_le_self aN.le (by norm_num : (1 : ℝ) ≤ 2 ^ 21)])
  have en : |val (ExecFloat.Binary.sub c g m) - R| ≤ |val N| / 2 ^ 69 := by
    have h0 : |val (ExecFloat.Binary.sub c g m) - (val c - val g)| ≤ |val N| / 2 ^ 72 := by
      rw [vn]
      refine (qm_err m _).trans ?_
      have h1 := mul_le_mul_of_nonneg_left bcg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have h2 : 1 / 2 ^ 52 * (|val N| / 2 ^ 21) + |val N| / 2 ^ 90 ≤ |val N| / 2 ^ 72 := by
        have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 21) + 1 / 2 ^ 90 ≤ 1 / 2 ^ 72 := by norm_num
        have := mul_le_mul_of_nonneg_right this aN.le
        linarith only [this]
      linarith only [h1, h2, tiny]
    have h1 := abs_sub_le (val (ExecFloat.Binary.sub c g m)) (val c - val g) R
    have h2 : |val N| / 2 ^ 72 + |val N| / 2 ^ 71 ≤ |val N| / 2 ^ 69 := by
      have : (1 : ℝ) / 2 ^ 72 + 1 / 2 ^ 71 ≤ 1 / 2 ^ 69 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h1, h2, h0, ecg']
  generalize hn : ExecFloat.Binary.sub c g m = n at *
  have bn : |val n| ≤ |val N| / 2 ^ 21 := by
    have h := abs_sub_abs_le_abs_sub (val n) R
    have h2 : |val N| / 2 ^ 69 + |val N| / 2 ^ 22 ≤ |val N| / 2 ^ 21 := by
      have : (1 : ℝ) / 2 ^ 69 + 1 / 2 ^ 22 ≤ 1 / 2 ^ 21 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    linarith only [h, h2, en, bR]
  have e' : n' = n := by
    show ExecFloat.Binary.sub (ExecFloat.Binary.add (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub N (ExecFloat.Binary.mul qh dh m) m)
      (ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m) m) e1 m)
      (ExecFloat.Binary.mul qh e2 m) m = n
    rw [hAd, hw, hb, hc, hg, hn]
  rw [e', ← hR]
  exact ⟨fn, en, bn⟩

end Mathri.Special.F64
