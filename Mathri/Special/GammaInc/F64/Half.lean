/-
`Q(a, a)` beyond `2^498`: `1/2` to `2^-58` (`half_near`), by Temme's form for `a ≥ 16`.
-/
module

public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.F64.Cert.Cell4
import Mathri.Special.GammaInc.Large
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Numerics

set_option exponentiation.threshold 2000

private theorem sBound : Cheb.pmag (Cheb.pE Cell4.cell.s) ≤ 2 ^ 86 := by decide +kernel

theorem half_near {a : ℝ} (h : 2 ^ 498 ≤ a) : |igammac a a - 1 / 2| ≤ 1 / 2 ^ 58 := by
  have a16 : (16 : ℝ) ≤ a := le_trans (by norm_num) h
  have a0 : 0 < a := by linarith only [a16]
  have u1 := one_div_le_one_div_of_le (by norm_num) a16
  obtain ⟨t, ht, hu⟩ : ∃ t : ℝ, |t| ≤ 2 ∧ 1 / a = (Cell4.cell.A + Cell4.cell.B * t) / 2 ^ Cell4.cell.i := by
    refine AC.param (by decide) ?_ ?_ <;> simp only [Cell4.cell] <;> push_cast <;> norm_num at u1 ⊢ <;> first | linarith only [u1] | positivity
  obtain ⟨hI, hJ⟩ := Cell4.isOn.near (by linarith only [a16]) ht hu
  have k := Cell4.isOn.ok.right hI hJ le_rfl (by
    have : ((Cell4.cell.cH : ℕ) : ℝ) = 4 := by norm_num [Cell4.cell]
    rw [this]; linarith only [a0])
  have p1 : phi 1 = 0 := by unfold phi; rw [Real.log_one]; ring
  rw [div_self a0.ne', p1, mul_zero, Real.sqrt_zero] at k
  have e0 : erfc 0 = 1 := by unfold erfc; simp
  have hz : |wz Cell4.cell.α Cell4.cell.β Cell4.cell.N 1| ≤ 2 := by unfold wz cw; simp only [Cell4.cell]; norm_num [abs_le]
  have S1 : |Cell4.cell.S t 1| ≤ 1 := by
    unfold AC.S
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_one (by positivity)]
    exact (Cheb.abs_ev_le ht hz _).trans (by exact_mod_cast sBound)
  have E1 : ee a 1 ≤ 1 / 2 ^ 249 := by
    unfold ee
    rw [p1, mul_zero, neg_zero, Real.exp_zero]
    refine one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_)
    have := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi) a0.le
    refine le_trans (le_of_eq ?_) (h.trans (by linarith only [this])); rw [← pow_mul]
  have T : |ee a 1 * Cell4.cell.S t 1| ≤ 1 / 2 ^ 249 := by
    rw [abs_mul, abs_of_pos (ee_pos a0 1)]
    have := mul_le_mul E1 S1 (abs_nonneg _) (by positivity); rwa [mul_one] at this
  rw [e0] at k
  have q0 : igammac a a ≤ 1 := by unfold igammac; linarith only [igamma_nonneg a0 a0.le]
  have k := abs_le.1 k
  have T := abs_le.1 T
  have n : (1 : ℝ) / 2 ^ 60 * igammac a a ≤ 1 / 2 ^ 60 := mul_le_of_le_one_right (by positivity) q0
  have m : (1 : ℝ) / 2 ^ 249 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 58 := by norm_num
  rw [abs_le]; constructor <;> linarith only [k.1, k.2, T.1, T.2, n, m]

end Mathri.Special.GammaInc.F64
