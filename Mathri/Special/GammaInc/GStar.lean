/-
`1/G(a)` for `a ≥ 8`, by a polynomial in `1/a` (`gOK`): the exponential of Stirling's corrections.
-/
module

public import Mathri.Special.GammaInc.Piece
import Mathri.Real.TaylorModel
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.Real Finset

/-- The coefficients of `1/G(a)` in `1/a` after the first. -/
def gamT : List ℚ := [-1 / 12, 1 / 288, 139 / 51840, -571 / 2488320, -163879 / 209018880, 5246819 / 75246796800]

/-- The bound of the error, `a ≥ 8`. -/
def gamE : ℚ := 7 / 2 ^ 34

/-- `-Σ_{i<5} stirA i·u^(2i+1)`. -/
def stL : List ℚ := [0, -1 / 12, 0, 1 / 360, 0, -1 / 1260, 0, 1 / 1680, 0, -1 / 1188]

/-- Stirling's corrections, as a polynomial. -/
theorem corr5 {a : ℝ} : stirCorrK 5 a = -pv stL (1 / a) := by
  have b : ∀ j, j < 11 → j ≠ 1 → (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 11).getD j 0 : ℚ) := fun j hj h1 => by
    rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]
  have t : FloatLib.Numerics.bernoulliTable 11 = [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66] := by
    decide +kernel
  unfold stirCorrK stirA
  simp only [sum_range_succ, sum_range_zero, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, zero_add]
  rw [b 2 (by norm_num) (by norm_num), b 4 (by norm_num) (by norm_num), b 6 (by norm_num) (by norm_num),
    b 8 (by norm_num) (by norm_num), b 10 (by norm_num) (by norm_num), t]
  simp only [List.getD_cons_succ, List.getD_cons_zero, stL, pv_cons, pv_nil]
  push_cast
  ring

private theorem chk : pabs (padd (tmExp (1 / 8) 14 60 8 ⟨stL, 0⟩).p (psmul (-1) (1 :: gamT))) (1 / 8) +
    (tmExp (1 / 8) 14 60 8 ⟨stL, 0⟩).e ≤ 7 / 2 ^ 34 - 1 / 2 ^ 34 ∧ pabs stL (1 / 8) + 0 ≤ 1 ∧
    1 / 8 * pabs gamT (1 / 8) ≤ 1 / 90 := by decide +kernel

theorem gOK {a : ℝ} (ha : 8 ≤ a) : GOK gamT gamE a := by
  have a0 : 0 < a := by linarith only [ha]
  have u0 : 0 ≤ 1 / a := by positivity
  have u1 : 1 / a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) ha
  have hu : |1 / a| ≤ ((1 / 8 : ℚ) : ℝ) := by rw [abs_of_nonneg u0]; push_cast; exact u1
  obtain ⟨c1, c2, c3⟩ := chk
  have h1 := tm_exp (f := pv stL) (A := ⟨stL, 0⟩) (r := 1 / 8) (fun x _ => by simp) 14 60 8 (by norm_num) c2 (1 / a) hu
  have h2 := abs_pv_le hu (padd (tmExp (1 / 8) 14 60 8 ⟨stL, 0⟩).p (psmul (-1) (1 :: gamT)))
  have h3 := abs_pv_le hu gamT
  have c1' : (pabs (padd (tmExp (1 / 8) 14 60 8 ⟨stL, 0⟩).p (psmul (-1) (1 :: gamT))) (1 / 8) : ℝ) +
    (tmExp (1 / 8) 14 60 8 ⟨stL, 0⟩).e ≤ 7 / 2 ^ 34 - 1 / 2 ^ 34 := by
    have h := (Rat.cast_le (K := ℝ)).2 c1; push_cast at h ⊢; exact h
  have c3' : 1 / 8 * (pabs gamT (1 / 8) : ℝ) ≤ 1 / 90 := by
    have h := (Rat.cast_le (K := ℝ)).2 c3; push_cast at h ⊢; exact h
  rw [pv_padd, pv_psmul, pv_cons] at h2
  push_cast at h2
  -- the remainder of Stirling's series
  have hE : |stirEK 5 a| ≤ 1 / 2 ^ 36 := by
    refine (abs_stirEK_le (K := 5) (by norm_num) a0).trans ?_
    have hD : stirDK 5 ≤ 1 / 60 := by
      unfold stirDK
      rw [div_le_iff₀ (by positivity)]
      have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
      have := pow_le_pow_left₀ (by norm_num) h6 (2 * 5)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
      norm_num [Nat.factorial]
    have h9 := pow_le_pow_left₀ (by norm_num) ha 9
    norm_num at h9 ⊢
    rw [div_le_iff₀ (by positivity)]
    linarith only [hD, h9]
  have hl : -lnG a = pv stL (1 / a) + -stirEK 5 a := by
    have : stirEK 5 a = lnG a - stirCorrK 5 a := by unfold stirEK lnG; ring
    rw [this, corr5]; ring
  set X := Real.exp (pv stL (1 / a))
  have hx : Real.exp (-lnG a) = X * Real.exp (-stirEK 5 a) := by rw [hl, Real.exp_add]
  set P := 1 + 1 / a * pv gamT (1 / a)
  have k0 : |1 / a * pv gamT (1 / a)| ≤ 1 / 90 := by
    rw [abs_mul]
    refine le_trans (mul_le_mul hu h3 (abs_nonneg _) (by norm_num)) ?_
    push_cast; exact c3'
  have k1 : |X - P| ≤ 7 / 2 ^ 34 - 1 / 2 ^ 34 := by
    set Y := pv (tmExp (1 / 8) 14 60 8 ⟨stL, 0⟩).p (1 / a)
    have h4 := abs_add_le (X - Y) (Y + -1 * (1 + 1 / a * pv gamT (1 / a)))
    have e : X - Y + (Y + -1 * (1 + 1 / a * pv gamT (1 / a))) = X - P := by simp only [P]; ring
    rw [e] at h4
    exact h4.trans ((add_le_add h1 h2).trans (by linarith only [c1']))
  have k2 : |Real.exp (-stirEK 5 a) - 1| ≤ 2 * (1 / 2 ^ 36) := by
    have := Real.abs_exp_sub_one_le (x := -stirEK 5 a) (by rw [abs_neg]; exact hE.trans (by norm_num))
    rw [abs_neg] at this
    linarith only [this, hE]
  have hP := abs_le.1 k0
  have hX := abs_le.1 k1
  have X0 : 0 < X := Real.exp_pos _
  have X1 : X ≤ 1.02 := by norm_num at hX ⊢; linarith only [hX.2, hP.2]
  have k3 : |X * Real.exp (-stirEK 5 a) - X| ≤ 1.02 * (2 * (1 / 2 ^ 36)) := by
    rw [show X * Real.exp (-stirEK 5 a) - X = X * (Real.exp (-stirEK 5 a) - 1) by ring, abs_mul, abs_of_pos X0]
    exact mul_le_mul X1 k2 (abs_nonneg _) (by norm_num)
  unfold GOK gamE
  rw [hx]
  have k4 := abs_sub_le (X * Real.exp (-stirEK 5 a)) X P
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · change |X * Real.exp (-stirEK 5 a) - P| ≤ 7 / 2 ^ 34
    linarith only [k1, k3, k4]
  · have := abs_le.1 k3
    norm_num at this hX ⊢
    linarith only [this.1, hX.1, hP.1]
  · have := abs_le.1 k3
    norm_num at this hX ⊢
    linarith only [this.2, hX.2, hP.2]

end Mathri.Special.GammaInc
