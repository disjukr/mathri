/-
The parts of `NoFmaLogit.Far`: the splits, the residual `x - q*d`, and `log(1 + ρ)`.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Main
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.CR.NoFma.Data
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Ends
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic
public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Resid

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Exprel.F64.AnyMode Mathri.Log
  Mathri.Log.LFN Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `log(1 + ρ)` for the rest `ρ = N/(q(1 - x))`, to within `2^-68` of `c`. -/
theorem tail_log {x q c N' : ℝ} (x0 : 0 < x) (x1 : x < 1) (q0 : 0 < q) (hN : N' = x - q * (1 - x))
    (Nb : |N'| ≤ x / 2 ^ 49) (cN : |c - N' / x| ≤ 1 / 2 ^ 69 + 1 / 2 ^ 90 + 1 / 2 ^ 99) :
    |logit x - Real.log q - c| ≤ 1 / 2 ^ 68 := by
  have x10 : 0 < 1 - x := by linarith only [x1]
  have Nx : |N' / x| ≤ 1 / 2 ^ 49 := by
    rw [abs_div, abs_of_pos x0, div_le_iff₀ x0, one_div_mul_eq_div]; exact Nb
  -- `ρ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = N' / (q * (1 - x)) := ⟨_, rfl⟩
  have q1x : 0 < q * (1 - x) := mul_pos q0 x10
  have q1xlo : x / 2 ≤ q * (1 - x) := by
    have a := (abs_le.1 Nb).2
    have s : x / 2 ^ 49 ≤ x / 2 :=
      div_le_div_of_nonneg_left x0.le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
    linarith only [a, s, hN]
  have ρb : |ρ| ≤ 1 / 2 ^ 48 := by
    rw [hρ, abs_div, abs_of_pos q1x, div_le_iff₀ q1x]
    have a := mul_le_mul_of_nonneg_left q1xlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    have e1 : 1 / 2 ^ 48 * (x / 2) = x / 2 ^ 49 := by ring
    linarith only [a, e1, Nb]
  have ρN : |ρ - N' / x| ≤ 1 / 2 ^ 97 := by
    have e1 : ρ - N' / x = N' / x * ρ := by
      rw [hρ]
      have a : q ≠ 0 := q0.ne'
      have b : (1 : ℝ) - x ≠ 0 := x10.ne'
      have c' : x ≠ 0 := x0.ne'
      field_simp
      rw [hN]; ring
    rw [e1, abs_mul]
    refine (mul_le_mul Nx ρb (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have ρhalf : |ρ| ≤ 1 / 2 := by
    refine ρb.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    exact le_self_pow₀ (by norm_num) (by norm_num)
  have lg : |Real.log (1 + ρ) - ρ| ≤ 1 / 2 ^ 95 := by
    have a := Real.abs_log_sub_add_sum_range_le (x := -ρ)
      (by rw [abs_neg]; exact lt_of_le_of_lt ρhalf (by norm_num)) 1
    rw [abs_neg, sub_neg_eq_add] at a
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at a
    rw [show -ρ + Real.log (1 + ρ) = Real.log (1 + ρ) - ρ by ring] at a
    refine a.trans ?_
    rw [div_le_iff₀ (by linarith only [ρhalf])]
    have s : |ρ| ^ (1 + 1) ≤ 1 / 2 ^ 96 := by
      have := mul_le_mul ρb ρb (abs_nonneg _) (by positivity)
      rw [show 1 + 1 = 2 from rfl, sq]
      refine this.trans (le_of_eq ?_)
      rw [div_mul_div_comm, one_mul, ← pow_add]
    have e1 : (1 : ℝ) / 2 ^ 96 = 1 / 2 ^ 95 * (1 / 2) := by ring
    have m1 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - |ρ| by linarith only [ρhalf])
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 95)
    linarith only [s, e1, m1]
  have ρ1 : 0 < 1 + ρ := by
    have := (abs_le.1 ρhalf).1
    linarith only [this]
  have ev : logit (x) = Real.log (q) + Real.log (1 + ρ) := by
    unfold logit
    rw [← Real.log_mul q0.ne' ρ1.ne']
    congr 1
    rw [hρ, hN]
    have a : q ≠ 0 := q0.ne'
    have b : (1 : ℝ) - x ≠ 0 := x10.ne'
    field_simp
    ring
  rw [ev, show Real.log (q) + Real.log (1 + ρ) - Real.log (q) - c =
    (Real.log (1 + ρ) - ρ) + (ρ - N' / x) - (c - N' / x) by ring]
  have a := abs_sub ((Real.log (1 + ρ) - ρ) + (ρ - N' / x)) (c - N' / x)
  have b := abs_add_le (Real.log (1 + ρ) - ρ) (ρ - N' / x)
  have c1 : (1 : ℝ) / 2 ^ 95 + 1 / 2 ^ 97 + (1 / 2 ^ 69 + 1 / 2 ^ 90 + 1 / 2 ^ 99) ≤ 1 / 2 ^ 68 := by
    norm_num
  linarith only [a, b, c1, lg, ρN, cN]

end Mathri.Special.Logistic.F64.AnyMode
