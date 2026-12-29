/-
The polynomial of `Mathri.Special.GammaInc.GStar` for `1/G(a)` is closer for `a ≥ 16` (`g16`), as used after a shift of `a` by 16.
-/
module

public import Mathri.Special.GammaInc.GStar
import Mathri.Real.TaylorModel

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.Real

private theorem chk16 : pabs (padd (tmExp (1 / 16) 14 60 8 ⟨stL, 0⟩).p (psmul (-1) (1 :: gamT))) (1 / 16) +
    (tmExp (1 / 16) 14 60 8 ⟨stL, 0⟩).e ≤ 1 / 2 ^ 38 - 1 / 2 ^ 42 ∧ pabs stL (1 / 16) + 0 ≤ 1 := by decide +kernel

/-- The same polynomial for `a ≥ 16`. -/
theorem g16 {a : ℝ} (ha : 16 ≤ a) : |Real.exp (-lnG a) - (1 + 1 / a * pv gamT (1 / a))| ≤ 1 / 2 ^ 38 := by
  have a0 : 0 < a := by linarith only [ha]
  have hu : |1 / a| ≤ ((1 / 16 : ℚ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]; push_cast; exact one_div_le_one_div_of_le (by norm_num) ha
  obtain ⟨c1, c2⟩ := chk16
  have h1 := tm_exp (f := pv stL) (A := ⟨stL, 0⟩) (r := 1 / 16) (fun x _ => by simp) 14 60 8 (by norm_num) c2 (1 / a) hu
  have h2 := abs_pv_le hu (padd (tmExp (1 / 16) 14 60 8 ⟨stL, 0⟩).p (psmul (-1) (1 :: gamT)))
  have c1' : (pabs (padd (tmExp (1 / 16) 14 60 8 ⟨stL, 0⟩).p (psmul (-1) (1 :: gamT))) (1 / 16) : ℝ) +
    (tmExp (1 / 16) 14 60 8 ⟨stL, 0⟩).e ≤ 1 / 2 ^ 38 - 1 / 2 ^ 42 := by
    have h := (Rat.cast_le (K := ℝ)).2 c1; push_cast at h ⊢; exact h
  rw [pv_padd, pv_psmul, pv_cons] at h2
  push_cast at h2
  have hE : |stirEK 5 a| ≤ 1 / 2 ^ 44 := by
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
  have hl : pv stL (1 / a) = -lnG a + stirEK 5 a := by
    have : stirEK 5 a = lnG a - stirCorrK 5 a := by unfold stirEK lnG; ring
    rw [this, corr5]; ring
  have g3 := (gOK (by linarith only [ha] : 8 ≤ a)).2.2
  have k2 := Real.abs_exp_sub_one_le (x := stirEK 5 a) (hE.trans (by norm_num))
  have k3 : |Real.exp (-lnG a) - Real.exp (pv stL (1 / a))| ≤ 102 / 100 * (2 * (1 / 2 ^ 44)) := by
    rw [hl, Real.exp_add, abs_sub_comm, show Real.exp (-lnG a) * Real.exp (stirEK 5 a) - Real.exp (-lnG a) =
      Real.exp (-lnG a) * (Real.exp (stirEK 5 a) - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul g3 (k2.trans (by linarith only [hE])) (abs_nonneg _) (by norm_num)
  set Y := pv (tmExp (1 / 16) 14 60 8 ⟨stL, 0⟩).p (1 / a)
  have s1 := abs_sub_le (Real.exp (-lnG a)) (Real.exp (pv stL (1 / a))) Y
  have s2 := abs_sub_le (Real.exp (-lnG a)) Y (1 + 1 / a * pv gamT (1 / a))
  rw [show Y + -1 * (1 + 1 / a * pv gamT (1 / a)) = Y - (1 + 1 / a * pv gamT (1 / a)) by ring] at h2
  norm_num at c1' k3 h1 h2 s1 s2 ⊢
  linarith only [s1, s2, k3, h1, h2, c1']

end Mathri.Special.GammaInc
