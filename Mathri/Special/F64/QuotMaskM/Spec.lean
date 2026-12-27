/-
`Mathri.Special.F64.qmF` rounds `(N + e1)/(D + e2)` faithfully in the directed modes.
-/
module

public import Mathri.Special.F64.QuotMaskM
import Mathri.Special.F64.QuotMaskM.Num
public import Mathri.Special.F64.QuotMaskM.Real
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the quotient needs of its arguments. -/
structure QmOK (N e1 D e2 : Binary64) : Prop where
  fN : Fin64 N
  f1 : Fin64 e1
  fD : Fin64 D
  f2 : Fin64 e2
  N0 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val N|
  N1 : |val N| ≤ 2 ^ (100 : ℤ)
  D0 : (2 : ℝ) ^ (-390 : ℤ) ≤ |val D|
  D1 : |val D| ≤ 2 ^ (390 : ℤ)
  e1 : |val e1| ≤ |val N| / 2 ^ 45
  e2 : |val e2| ≤ |val D| / 2 ^ 45

private theorem pw {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`qh + t`** is within `2^-62` of the quotient. -/
theorem qm_pair (m : Mode) {N e1 D e2 : Binary64} (H : QmOK N e1 D e2) :
    Fin64 (qmH m N D) ∧ Fin64 (qmT m N e1 D e2) ∧
      |val (qmH m N D) + val (qmT m N e1 D e2) - (val N + val e1) / (val D + val e2)| ≤
        |(val N + val e1) / (val D + val e2)| / 2 ^ 62 ∧
      |val (qmT m N e1 D e2)| ≤ |val (qmH m N D)| / 4 ∧
      (2 : ℝ) ^ (-492 : ℤ) ≤ |val (qmH m N D)| ∧ |val (qmH m N D)| ≤ 2 ^ (492 : ℤ) ∧
      (2 : ℝ) ^ (-491 : ℤ) ≤ |(val N + val e1) / (val D + val e2)| := by
  obtain ⟨fN, f1, fD, f2, N0, N1, D0, D1, he1, he2⟩ := H
  have aN : 0 < |val N| := (two_zpow_pos _).trans_le N0
  have aD : 0 < |val D| := (two_zpow_pos _).trans_le D0
  have hN : val N ≠ 0 := abs_pos.1 aN
  have hD : val D ≠ 0 := abs_pos.1 aD
  have W0 : (2 : ℝ) ^ (-490 : ℤ) ≤ |val N / val D| := by
    rw [abs_div, le_div_iff₀ aD]
    calc (2 : ℝ) ^ (-490 : ℤ) * |val D| ≤ 2 ^ (-490 : ℤ) * 2 ^ (390 : ℤ) := by gcongr
      _ = 2 ^ (-100 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ |val N| := N0
  have W1 : |val N / val D| ≤ 2 ^ (490 : ℤ) := by
    rw [abs_div, div_le_iff₀ aD]
    calc |val N| ≤ 2 ^ (100 : ℤ) := N1
      _ = 2 ^ (490 : ℤ) * 2 ^ (-390 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 2 ^ (490 : ℤ) * |val D| := by gcongr
  have aW : 0 < |val N / val D| := (two_zpow_pos _).trans_le W0
  -- the reciprocal
  obtain ⟨fo, vo⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at vo
  have iD : (2 : ℝ) ^ (-1000 : ℤ) ≤ |1 / val D| ∧ |1 / val D| ≤ 2 ^ (390 : ℤ) := by
    rw [abs_div, abs_one]
    constructor
    · rw [le_div_iff₀ aD]
      calc (2 : ℝ) ^ (-1000 : ℤ) * |val D| ≤ 2 ^ (-1000 : ℤ) * 2 ^ (390 : ℤ) := by gcongr
        _ ≤ 1 := by rw [← zpow_add₀ (by norm_num)]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    · rw [div_le_iff₀ aD]
      calc (1 : ℝ) = 2 ^ (390 : ℤ) * 2 ^ (-390 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (390 : ℤ) * |val D| := by gcongr
  obtain ⟨fri, vri⟩ := divM_spec m fo fD hD (by rw [vo]; exact iD.2.trans (pw (by norm_num)))
  rw [vo] at vri
  generalize hri : ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m = ri at fri vri
  have eri : |val ri - 1 / val D| ≤ 1 / 2 ^ 52 * |1 / val D| := by rw [vri]; exact qm_rel m iD.1
  have ri1 : |val ri| ≤ 2 ^ (391 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val ri) (1 / val D)
    have h2 : 1 / 2 ^ 52 * |1 / val D| ≤ 1 * |1 / val D| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h3 : (2 : ℝ) ^ (391 : ℤ) = 2 * 2 ^ (390 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num
    linarith only [this, h2, eri, iD.2, h3]
  -- `ri·D` is 1
  have riD : |val ri * val D - 1| ≤ 1 / 2 ^ 52 := by
    have e : val ri * val D - 1 = (val ri - 1 / val D) * val D := by
      rw [sub_mul, div_mul_cancel₀ 1 hD]
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right eri aD.le).trans (le_of_eq ?_)
    rw [mul_assoc, ← abs_mul, div_mul_cancel₀ 1 hD, abs_one, mul_one]
  -- the product `N·ri`
  have eNri : |val N * val ri - val N / val D| ≤ 1 / 2 ^ 52 * |val N / val D| := by
    have e : val N * val ri - val N / val D = val N / val D * (val ri * val D - 1) := by
      field_simp
    rw [e, abs_mul, mul_comm (1 / 2 ^ 52)]
    exact mul_le_mul_of_nonneg_left riD (abs_nonneg _)
  have Nri0 : (2 : ℝ) ^ (-491 : ℤ) ≤ |val N * val ri| := by
    have := abs_sub_abs_le_abs_sub (val N / val D) (val N * val ri)
    rw [abs_sub_comm (val N / val D)] at this
    have h2 : 1 / 2 ^ 52 * |val N / val D| ≤ 1 / 2 * |val N / val D| :=
      mul_le_mul_of_nonneg_right (by norm_num) aW.le
    have h3 : (2 : ℝ) ^ (-491 : ℤ) = 1 / 2 * 2 ^ (-490 : ℤ) := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    generalize (2 : ℝ) ^ (-490 : ℤ) = A at W0 h3
    generalize (2 : ℝ) ^ (-491 : ℤ) = B at h3 ⊢
    linarith only [this, h2, h3, eNri, W0]
  have Nri1 : |val N * val ri| ≤ 2 ^ (491 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val N * val ri) (val N / val D)
    have h2 : 1 / 2 ^ 52 * |val N / val D| ≤ 1 * |val N / val D| :=
      mul_le_mul_of_nonneg_right (by norm_num) aW.le
    have h3 : (2 : ℝ) ^ (491 : ℤ) = 2 * 2 ^ (490 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num
    linarith only [this, h2, h3, eNri, W1]
  obtain ⟨fq, vq⟩ := mulM_spec m fN fri (Nri1.trans (pw (by norm_num)))
  generalize hq0 : ExecFloat.Binary.mul N ri m = q0 at fq vq
  have eq0 : |val q0 - val N * val ri| ≤ 1 / 2 ^ 52 * |val N * val ri| := by
    rw [vq]; exact qm_rel m ((pw (by norm_num)).trans Nri0)
  have q00 : (2 : ℝ) ^ (-492 : ℤ) ≤ |val q0| := by
    have := abs_sub_abs_le_abs_sub (val N * val ri) (val q0)
    rw [abs_sub_comm (val N * val ri)] at this
    have h2 : 1 / 2 ^ 52 * |val N * val ri| ≤ 1 / 2 * |val N * val ri| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h3 : (2 : ℝ) ^ (-492 : ℤ) = 1 / 2 * 2 ^ (-491 : ℤ) := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    generalize (2 : ℝ) ^ (-491 : ℤ) = A at Nri0 h3
    generalize (2 : ℝ) ^ (-492 : ℤ) = B at h3 ⊢
    linarith only [this, h2, h3, eq0, Nri0]
  -- the halves
  obtain ⟨fqh, ⟨M1, E1, vM1, bM1, -⟩, -, dq, hqle⟩ := hi_spec fq
    (.inr ((pw (by norm_num)).trans q00)) 27 (by norm_num)
  obtain ⟨fdh, ⟨M2, E2, vM2, bM2, -⟩, gdl, dd, hdle⟩ := hi_spec fD
    (.inr ((pw (by norm_num)).trans D0)) 27 (by norm_num)
  have h27 : (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 := by norm_num
  rw [h27] at dq dd
  have eH : qmH m N D = hi q0 27 := by unfold qmH; rw [hri, hq0]
  rw [eH]
  generalize hqh : hi q0 27 = qh at *
  generalize hdh : hi D 27 = dh at *
  replace eH : qmH m N D = qh := eH
  -- `qh·D` near `N`
  have qD : |val qh * val D - val N| ≤ |val N| / 2 ^ 24 := by
    have e1' : |val q0 * val D - val N| ≤ 1 / 2 ^ 50 * |val N| := by
      have e : val q0 * val D - val N =
          (val q0 - val N * val ri) * val D + val N * (val ri * val D - 1) := by ring
      have h1 : |(val q0 - val N * val ri) * val D| ≤ 1 / 2 ^ 52 * (|val N| * |val ri * val D|) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right eq0 aD.le).trans (le_of_eq ?_)
        rw [mul_assoc, abs_mul (val N), abs_mul (val ri), mul_assoc]
      have h2 : |val ri * val D| ≤ 2 := by
        have := abs_sub_abs_le_abs_sub (val ri * val D) 1; rw [abs_one] at this
        have : (1 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
        linarith only [‹|val ri * val D| - 1 ≤ |val ri * val D - 1|›, riD, this]
      have h3 := mul_le_mul_of_nonneg_left h2 aN.le
      have h4 : |val N * (val ri * val D - 1)| ≤ |val N| * (1 / 2 ^ 52) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left riD aN.le
      rw [e]; refine (abs_add_le _ _).trans ?_
      linarith only [h1, h3, h4, aN]
    have h2 : |val qh * val D - val q0 * val D| ≤ 1 / 2 ^ 25 * |val q0 * val D| := by
      rw [← sub_mul, abs_mul, abs_mul, abs_sub_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right dq aD.le
    have h3 : |val q0 * val D| ≤ 3 / 2 * |val N| := by
      have := abs_sub_abs_le_abs_sub (val q0 * val D) (val N)
      have h4 : 1 / 2 ^ 50 * |val N| ≤ 1 / 2 * |val N| :=
        mul_le_mul_of_nonneg_right (by norm_num) aN.le
      linarith only [this, h4, e1']
    have h4 := abs_sub_le (val qh * val D) (val q0 * val D) (val N)
    have h5 : 1 / 2 ^ 25 * (3 / 2 * |val N|) + 1 / 2 ^ 50 * |val N| ≤ |val N| / 2 ^ 24 := by
      have : (1 : ℝ) / 2 ^ 25 * (3 / 2) + 1 / 2 ^ 50 ≤ 1 / 2 ^ 24 := by norm_num
      have := mul_le_mul_of_nonneg_right this aN.le
      linarith only [this]
    have h6 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 25)
    linarith only [h4, h2, h6, e1', h5]
  have bqD : |val qh * val D| ≤ 2 * |val N| := by
    have := abs_sub_abs_le_abs_sub (val qh * val D) (val N)
    have h4 : |val N| / 2 ^ 24 ≤ |val N| := div_le_self aN.le (by norm_num)
    linarith only [this, qD, h4]
  have qh0 : (2 : ℝ) ^ (-492 : ℤ) ≤ |val qh| := by
    have h1 : |val N / val D| / 2 ≤ |val qh| := by
      rw [abs_div, div_div, div_le_iff₀ (by positivity)]
      have := abs_sub_abs_le_abs_sub (val N) (val qh * val D)
      rw [abs_sub_comm, abs_mul] at this
      have h4 : |val N| / 2 ^ 24 ≤ |val N| / 2 := div_le_div_of_nonneg_left aN.le (by norm_num) (by norm_num)
      linarith only [this, qD, h4]
    have h3 : (2 : ℝ) ^ (-492 : ℤ) ≤ 2 ^ (-490 : ℤ) / 2 := by
      rw [show (2 : ℝ) ^ (-490 : ℤ) / 2 = 2 ^ (-491 : ℤ) by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]; norm_num]
      exact pw (by norm_num)
    exact h3.trans ((div_le_div_of_nonneg_right W0 (by norm_num)).trans h1)
  have qh1 : |val qh| ≤ 2 ^ (492 : ℤ) := by
    refine hqle.trans ?_
    have := abs_sub_abs_le_abs_sub (val q0) (val N * val ri)
    have h2 : 1 / 2 ^ 52 * |val N * val ri| ≤ 1 * |val N * val ri| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h3 : (2 : ℝ) ^ (492 : ℤ) = 2 * 2 ^ (491 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num
    linarith only [this, h2, h3, eq0, Nri1]
  have dh0 : |val D| / 2 ≤ |val dh| := by
    have := abs_sub_abs_le_abs_sub (val D) (val dh)
    have h2 : 1 / 2 ^ 25 * |val D| ≤ 1 / 2 * |val D| := mul_le_mul_of_nonneg_right (by norm_num) aD.le
    linarith only [this, dd, h2]
  -- `qh·dh` is exact and near `N`
  have gP : OnGrid (val qh * val dh) := by
    refine onGrid_mul_split vM1 vM2 (lt_of_lt_of_le bM1 (by norm_num)) (lt_of_lt_of_le bM2 (by norm_num))
      ?_ ?_
    · exact (pw (by norm_num : (-500 : ℤ) ≤ -492)).trans qh0
    · exact (pw (by norm_num : (-500 : ℤ) ≤ -391)).trans (by
        have h3 : (2 : ℝ) ^ (-391 : ℤ) = 2 ^ (-390 : ℤ) / 2 := by
          rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]; norm_num
        rw [h3]; exact (div_le_div_of_nonneg_right D0 (by norm_num)).trans dh0)
  have eP : |val qh * val dh - val N| ≤ |val N| / 2 ^ 23 := by
    have h1 : |val qh * val dh - val qh * val D| ≤ 1 / 2 ^ 25 * |val qh * val D| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_sub_comm, ← mul_assoc, mul_comm (1 / 2 ^ 25 : ℝ) |val qh|,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left dd (abs_nonneg _)
    have h2 := abs_sub_le (val qh * val dh) (val qh * val D) (val N)
    have h3 : 1 / 2 ^ 25 * (2 * |val N|) + |val N| / 2 ^ 24 = |val N| / 2 ^ 23 := by ring
    have h4 := mul_le_mul_of_nonneg_left bqD (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 25)
    linarith only [h1, h2, h3, h4, qD]
  obtain ⟨fn, en, bn⟩ := qm_num m fN f1 fD f2 fqh fdh N0 N1 D1 aN aD he1 he2 gdl dd gP qD bqD eP
  have eT0 : qmT m N e1 D e2 = ExecFloat.Binary.mul (ExecFloat.Binary.sub (ExecFloat.Binary.add
      (ExecFloat.Binary.sub (ExecFloat.Binary.sub N (ExecFloat.Binary.mul qh dh m) m)
        (ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m) m) e1 m)
      (ExecFloat.Binary.mul qh e2 m) m) ri m := by
    unfold qmT
    dsimp only
    rw [hri, hdh, eH]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = val N + val e1 - val qh * (val D + val e2) := ⟨_, rfl⟩
  rw [← hR] at en
  generalize hn : ExecFloat.Binary.sub (ExecFloat.Binary.add (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub N (ExecFloat.Binary.mul qh dh m) m)
      (ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m) m) e1 m)
      (ExecFloat.Binary.mul qh e2 m) m = n at fn en bn eT0
  -- the quotient of the numerator
  have enri : |val n * val ri - val n / val D| ≤ |val N / val D| / 2 ^ 73 := by
    have e : val n * val ri - val n / val D = val n / val D * (val ri * val D - 1) := by field_simp
    have h1 : |val n / val D| ≤ |val N / val D| / 2 ^ 21 := by
      rw [abs_div, abs_div, div_div, mul_comm |val D|, ← div_div]
      exact div_le_div_of_nonneg_right bn aD.le
    rw [e, abs_mul]
    exact (mul_le_mul h1 riD (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have bnD : |val n / val D| ≤ |val N / val D| / 2 ^ 21 := by
    rw [abs_div, abs_div, div_div, mul_comm |val D|, ← div_div]
    exact div_le_div_of_nonneg_right bn aD.le
  have bnri : |val n * val ri| ≤ |val N / val D| / 2 ^ 20 := by
    have h := abs_sub_abs_le_abs_sub (val n * val ri) (val n / val D)
    have h2 : |val N / val D| / 2 ^ 73 + |val N / val D| / 2 ^ 21 ≤ |val N / val D| / 2 ^ 20 := by
      have : (1 : ℝ) / 2 ^ 73 + 1 / 2 ^ 21 ≤ 1 / 2 ^ 20 := by norm_num
      have := mul_le_mul_of_nonneg_right this aW.le
      linarith only [this]
    linarith only [h, h2, enri, bnD]
  obtain ⟨ft, vt⟩ := mulM_spec m fn fri (bnri.trans ((div_le_self aW.le (by norm_num)).trans
    (W1.trans (pw (by norm_num)))))
  have tinyW : (1 : ℝ) / 2 ^ 1000 ≤ |val N / val D| / 2 ^ 90 := by
    have h1 : (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
    have h2 : (2 : ℝ) ^ (-490 : ℤ) / 2 ^ 90 = 2 ^ (-580 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_natCast (2 : ℝ) 90, ← zpow_neg, ← zpow_add₀ (by norm_num)]; norm_num
    rw [h1]
    exact (pw (by norm_num : (-1000 : ℤ) ≤ -580)).trans
      (h2 ▸ div_le_div_of_nonneg_right W0 (by positivity))
  have et : |val (ExecFloat.Binary.mul n ri m) - R / val D| ≤ |val N / val D| / 2 ^ 68 := by
    have h0 : |val (ExecFloat.Binary.mul n ri m) - val n * val ri| ≤ |val N / val D| / 2 ^ 71 := by
      rw [vt]
      refine (qm_err m _).trans ?_
      have h1 := mul_le_mul_of_nonneg_left bnri (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have h2 : 1 / 2 ^ 52 * (|val N / val D| / 2 ^ 20) + |val N / val D| / 2 ^ 90 ≤
          |val N / val D| / 2 ^ 71 := by
        have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 20) + 1 / 2 ^ 90 ≤ 1 / 2 ^ 71 := by norm_num
        have := mul_le_mul_of_nonneg_right this aW.le
        linarith only [this]
      linarith only [h1, h2, tinyW]
    have h3 : |val n / val D - R / val D| ≤ |val N / val D| / 2 ^ 69 := by
      rw [← sub_div, abs_div, abs_div, div_le_iff₀ aD]
      refine en.trans (le_of_eq ?_)
      field_simp
    have h1 := abs_sub_le (val (ExecFloat.Binary.mul n ri m)) (val n * val ri) (val n / val D)
    have h2 := abs_sub_le (val (ExecFloat.Binary.mul n ri m)) (val n / val D) (R / val D)
    have h4 : |val N / val D| / 2 ^ 71 + |val N / val D| / 2 ^ 73 + |val N / val D| / 2 ^ 69 ≤
        |val N / val D| / 2 ^ 68 := by
      have : (1 : ℝ) / 2 ^ 71 + 1 / 2 ^ 73 + 1 / 2 ^ 69 ≤ 1 / 2 ^ 68 := by norm_num
      have := mul_le_mul_of_nonneg_right this aW.le
      linarith only [this]
    linarith only [h0, h1, h2, h3, h4, enri]
  rw [eT0]
  rw [hR] at et
  obtain ⟨r1, r2, r3, -, r4, -⟩ := qm_real (N := val N) (e1 := val e1) (D := val D) (e2 := val e2)
    (qh := val qh) (t := val (ExecFloat.Binary.mul n ri m)) hD hN he1 he2
    (qD.trans (div_le_div_of_nonneg_left aN.le (by norm_num) (by norm_num))) et
  refine ⟨fqh, ft, r1, r2, qh0, qh1, ?_⟩
  have h3 : (2 : ℝ) ^ (-491 : ℤ) = 2 ^ (-490 : ℤ) / 2 := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]; norm_num
  rw [h3]
  exact (div_le_div_of_nonneg_right W0 (by norm_num)).trans r4

/-- **Faithful in the directed modes**, for a value within `2^-55` of the quotient. -/
theorem qm_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {N e1 D e2 : Binary64}
    (H : QmOK N e1 D e2) {v : ℝ} (hv : (2 : ℝ) ^ (-600 : ℤ) ≤ |v|)
    (he : |(val N + val e1) / (val D + val e2) - v| ≤ |v| / 2 ^ 55) :
    Fin64 (qmF m N e1 D e2) ∧ |val (qmF m N e1 D e2) - v| ≤ ulp v := by
  obtain ⟨fh, ft, e, et, h0, h1, h2⟩ := qm_pair m H
  unfold qmF
  refine fixDD_faithful hm fh ft ((pw (by norm_num)).trans h0) (h1.trans (pw (by norm_num))) et
    ((pw (by norm_num)).trans hv) ?_
  set V := (val N + val e1) / (val D + val e2)
  have av : 0 ≤ |v| := abs_nonneg v
  have bV : |V| ≤ 2 * |v| := by
    have := abs_sub_abs_le_abs_sub V v
    have h3 : |v| / 2 ^ 55 ≤ |v| := div_le_self av (by norm_num)
    linarith only [this, he, h3]
  have h3 := abs_sub_le (val (qmH m N D) + val (qmT m N e1 D e2)) V v
  have h4 : |V| / 2 ^ 62 ≤ 2 * |v| / 2 ^ 62 := div_le_div_of_nonneg_right bV (by positivity)
  have h5 : 2 * |v| / 2 ^ 62 + |v| / 2 ^ 55 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |v| := by
    have : (2 : ℝ) / 2 ^ 62 + 1 / 2 ^ 55 ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60 := by norm_num
    have := mul_le_mul_of_nonneg_right this av
    linarith only [this]
  linarith only [h3, h4, h5, e, he]

end Mathri.Special.F64
