/-
The 21st convergent of the fraction where a parameter is at most 1 and `R = 2(A + (B-1)/2)(1-x)/(1+x) ≥ 34/5`: within `2^-53` of `I_x(A, B)`
relatively (`fr1_trunc`).
-/
module

public import Mathri.Special.BetaincReg.Near
public import Mathri.Special.BetaincReg.F64.Mid
import Mathri.Special.BetaincReg.F64.FrBox
import Mathri.Special.BetaincReg.F64.Cert.Fr1M
import Mathri.Special.BetaincReg.F64.Cert.Fr1C
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Set FloatLib.Numerics Mathri.Special.BetaincReg PE

variable {A B x : ℝ}

theorem fr1_trunc (hA : 8 ≤ A) (hB : 0 < B) (hB1 : B ≤ 1) (h0 : 0 < x) (h1 : x < 1) (hR : 34 / 5 * (1 + x) ≤ 2 * lm A B * (1 - x)) :
    0 < qn A B x 21 ∧ |betainc A B x - dn A B x * (pn A B x 21 / qn A B x 21)| ≤ 1 / 2 ^ 53 * betainc A B x := by
  have hA0 : 0 < A := by linarith only [hA]
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - B) / B := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [hB1]) hB.le
  have eB : 1 = B * (1 + v) := by rw [hv]; field_simp; ring
  have w0 : 0 ≤ A - 8 := by linarith only [hA]
  unfold lm at hR
  have Kp : 0 < fr1X.K.r (A - 8) v := by simp only [fr1X, fr1B, frR, o1, lin, PE.r]; push_cast; linarith only [v0]
  have eA : fr1X.A.r (A - 8) v = A * fr1X.K.r (A - 8) v := by simp only [fr1X, fr1B, frR, o1, lin, PE.r]; push_cast; ring
  have eB' : fr1X.B.r (A - 8) v = B * fr1X.K.r (A - 8) v := by simp only [fr1X, fr1B, frR, o1, lin, PE.r]; push_cast; linarith only [eB]
  have eZ : fr1X.Z.r (A - 8) v = (10 * A + 5 * B + 29) * fr1X.K.r (A - 8) v := by
    simp only [fr1X, fr1B, frR, o1, lin, PE.r] at eA eB' ⊢; push_cast at eA eB' ⊢; linear_combination 10 * eA + 5 * eB'
  have eX : fr1X.X.r (A - 8) v = (10 * A + 5 * B - 39) * fr1X.K.r (A - 8) v := by
    simp only [fr1X, fr1B, frR, o1, lin, PE.r] at eA eB' ⊢; push_cast at eA eB' ⊢; linear_combination 10 * eA + 5 * eB'
  have z0 : 0 < 10 * A + 5 * B + 29 := by linarith only [hA, hB]
  have z1 : 0 < 10 * A + 5 * B - 39 := by linarith only [hA, hB]
  have hx : x ≤ (10 * A + 5 * B - 39) / (10 * A + 5 * B + 29) := by rw [le_div_iff₀ z0]; linarith only [hR]
  have key : ∀ t, 0 < t → t ≤ x → 0 < qn A B t 21 ∧ |cn A B t 21| ≤ 1 / 2 ^ 53 * qn A B t 21 ^ 2 := fun t t0 tx =>
    fr_tail (by norm_num) (by norm_num) (by norm_num) kFr1M kFr1C w0 v0 hA0 Kp (by rw [eZ]; exact mul_pos z0 Kp) (div_pos z1 z0) eA eB'
      (by rw [eX, eZ]; field_simp) t0 (tx.trans hx)
  refine ⟨(key x h0 le_rfl).1, frac_near hA0 hB h0 h1 21 (fun t ht => ?_) fun t ht => (key t ht.1 ht.2.le).2⟩
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]; exact (qn_at0 hA0 B 21).ne'
  · exact (key t e ht.2).1.ne'

end Mathri.Special.BetaincReg.F64
