/-
The last step of `P` and `Q`: a factor in two words, at least `2^-480`, times `e^(-W)`, `W ≤ 745`, scaled by `2^200` until the last product
(`tailE`), within 8 ulp if the factor's error, the exponent's and that of `e^x` come to at most `6.999·2^-53` (`tailE_near`).
-/
module

public import Mathri.Special.GammaInc.ExpLast
public import Mathri.Special.GammaInc.ExpAll
import Mathri.F64.Exact
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(p + q)·e^(-(E + El))`, scaled by `2^200` until the last product. -/
def tailE (b : Bool) (K : Ker64) (E El p q : Binary64) : Binary64 :=
  expM b K p q (-E) (-El) * scaleF (d64 5507902344274116608) (K (-E)).2.2 * d64 3706462493325918208

private theorem consts : (Fin64 (d64 5507902344274116608) ∧ val (d64 5507902344274116608) = 2 ^ 200) ∧
    Fin64 (d64 3706462493325918208) ∧ val (d64 3706462493325918208) = 1 / 2 ^ 200 := by
  refine ⟨?_, ?_⟩
  · have := of_decodes (w := 5507902344274116608) (q := 2 ^ 200) (by decide +kernel); push_cast at this; exact this
  · have := of_decodes (w := 3706462493325918208) (q := 1 / 2 ^ 200) (by decide +kernel); push_cast at this; exact this

theorem tailE_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El p q : Binary64} {W Φ C : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (hE : val E ≤ 745)
    (fp : Fin64 p) (fq : Fin64 q) (hΦ : 1 / 2 ^ 480 ≤ Φ) (hΦ' : Φ ≤ 2) (hq : |val q| ≤ 1 / 2 ^ 39 * Φ) (e : |val p + val q - Φ| ≤ C / 2 ^ 53 * Φ)
    (hC : C + W * (33 / 16384) + 1 / 2 ≤ 6999 / 1000) :
    Close64 (tailE b K E El p q) (Φ * Real.exp (-W)) 3 ∧
      (1 / 2 ^ 900 ≤ Φ * Real.exp (-W) → |val (tailE b K E El p q) - Φ * Real.exp (-W)| ≤ (C + W * (33 / 16384) + 151 / 100) / 2 ^ 53 * (Φ * Real.exp (-W))) := by
  have Φ0 : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have E1 := abs_le.1 H.hi
  have W1 : W ≤ 7451 / 10 := by
    have n : (1 - 101 / 100 * (1 / 2 ^ 53)) * (7451 / 10 : ℝ) > 745 := by norm_num
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_le.1 h).le (by norm_num : (0 : ℝ) ≤ 1 - 101 / 100 * (1 / 2 ^ 53))
    linarith only [this, n, E1.1, hE]
  have m1 : 101 / 100 * (1 / 2 ^ 53) * W ≤ 101 / 100 * (1 / 2 ^ 53) * (7451 / 10) := mul_le_mul_of_nonneg_left W1 (by positivity)
  have c1 : (101 : ℝ) / 100 * (1 / 2 ^ 53) * (7451 / 10) ≤ 1 / 2 ^ 43 := by norm_num
  have c2 : (1 : ℝ) / 2 ^ 43 ≤ 1 / 100 := by norm_num
  have El1 : |val El| ≤ 1 / 2 ^ 43 := H.lo.trans (m1.trans c1)
  obtain ⟨⟨u1, u2⟩, d1, d2⟩ := consts
  have vE : val (-E) = -val E := val_neg H.fE
  have vl : val (-El) = -val El := val_neg H.fl
  have C0 : 0 ≤ C := by
    by_contra h
    have := mul_pos_of_neg_of_neg (not_le.1 h) (by linarith only [Φ0] : -(Φ / 2 ^ 53) < 0)
    have k := (abs_nonneg _).trans e
    linarith only [this, k]
  have κ : (1 / 2 ^ 62 + 1 / 2 ^ 67) * W = W * (33 / 16384) / 2 ^ 53 := by ring
  obtain ⟨j, z, z1, z2, z3, z4, z5, z6, z7⟩ := expM_spec b hK (c := d64 5507902344274116608) (p := p) (q := q) (x := -E) (d := -El) (n := 200) (Φ := Φ) (y := -W)
    (ε := C / 2 ^ 53) (κ := (1 / 2 ^ 62 + 1 / 2 ^ 67) * W) u1 u2 (by norm_num) fp fq (neg_fin H.fE) (neg_fin H.fl) (by rw [vE]; linarith only [hE, l1])
    (by rw [vE]; linarith only [E1.1, m1, c1, c2, W0]) (by
      rw [vE]; push_cast; linarith only [hE, l1]) hΦ (hΦ'.trans (by norm_num)) e (by
      rw [div_le_iff₀ (by positivity)]; have : (1 : ℝ) / 2 ^ 50 * 2 ^ 53 = 8 := by norm_num
      rw [this]; linarith only [hC, W0]) (by
      refine hq.trans ?_
      rw [div_eq_mul_one_div Φ, mul_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) Φ0.le) (by rw [vl, abs_neg]; exact El1) (by
      rw [vE, vl, show -val E + -val El - -W = -(val E + val El - W) by ring, abs_neg]; exact H.sum) (by
      rw [κ, div_le_iff₀ (by positivity)]; have : (1 : ℝ) / 2 ^ 52 * 2 ^ 53 = 2 := by norm_num
      rw [this]; linarith only [W1])
  have X0 := Real.exp_pos (-W)
  have X1 : Real.exp (-W) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [W0])
  have δ : C / 2 ^ 53 + (1 / 2 ^ 62 + 1 / 2 ^ 67) * W + 1 / 2 ^ 54 = (C + W * (33 / 16384) + 1 / 2) / 2 ^ 53 := by ring
  rw [δ] at z7
  have V1 : 1 / 2 ^ 490 ≤ Φ * Real.exp (-W) / 2 ^ j := by
    have := mul_le_mul_of_nonneg_left hΦ (by norm_num : (0 : ℝ) ≤ 49 / 100); exact le_trans (by norm_num) (this.trans z5)
  have δ7 : (C + W * (33 / 16384) + 1 / 2) / 2 ^ 53 ≤ 6999 / 1000 * (1 / 2 ^ 53) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hC (by positivity)
  rcases le_or_gt (Φ * Real.exp (-W)) (1 / 2 ^ 1200) with tn | tn
  · refine ⟨expS_tiny (V := Φ * Real.exp (-W) / 2 ^ j) z1 z3 d1 z2 (by rw [z4]; norm_num) d2 rfl V1 tn z7 δ7, fun h => ?_⟩
    have n : (1 : ℝ) / 2 ^ 1200 < 1 / 2 ^ 900 := by norm_num
    linarith only [h, tn, n]
  obtain ⟨r1, r2⟩ := expS_spec (V := Φ * Real.exp (-W) / 2 ^ j) (Y := Φ * Real.exp (-W)) z1 z3 d1 z2 z4 d2 rfl V1
    ((mul_le_mul hΦ' X1 X0.le zero_le_two).trans (by norm_num)) (le_trans (by norm_num) (mul_le_mul_of_nonneg_right tn.le (by positivity))) (by norm_num) z7 δ7
  refine ⟨r1, fun h => (r2 h).trans (mul_le_mul_of_nonneg_right ?_ (mul_pos Φ0 X0).le)⟩
  rw [mul_one_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only []) (by positivity)

end Mathri.Special.GammaInc
