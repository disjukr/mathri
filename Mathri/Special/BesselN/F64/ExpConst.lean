/-
`e^z` for a rational `z`, `|z| ≤ 8` or so, in units of `2^-100` (`expK_ok`): 28 terms of the series at `z/16` and four squarings.
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpConst

/-- `1 + y/k·(1 + y/(k+1)·(…))`. -/
def ser (y : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | m + 1, k => 1 + y / k * ser y m (k + 1)

private theorem ser_eq (y : ℚ) : ∀ m k : ℕ, 0 < k → ser y m k = ∑ i ∈ Finset.range (m + 1), y ^ i * ((k - 1).factorial / ((k - 1 + i).factorial : ℚ))
  | 0, k, _ => by simp [ser, div_self (show ((k - 1).factorial : ℚ) ≠ 0 by positivity)]
  | m + 1, k, hk => by
    rw [Finset.sum_range_succ', ser, ser_eq y m (k + 1) (by omega), Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, show k + (i + 1) = k + 1 + i by omega, Nat.factorial_succ k]
      push_cast; field_simp; ring
    · simp [div_self (show ((k - 1).factorial : ℚ) ≠ 0 by positivity)]

/-- The check. -/
def expK (z : ℚ) (G : ℤ) (e : ℕ) : Bool :=
  let s := ser (z / 16) 27 1
  let d := 1 / 2 ^ 108
  decide (-1 ≤ z / 16) && decide (z / 16 ≤ 1) && decide ((z / 16) ^ 28 * (29 / ((28).factorial * 28)) ≤ d) && decide (0 ≤ s - d) &&
    decide ((G - e : ℚ) ≤ (s - d) ^ 16 * 2 ^ 100) && decide ((s + d) ^ 16 * 2 ^ 100 ≤ G + e)

theorem expK_ok {z : ℚ} {G : ℤ} {e : ℕ} (h : expK z G e = true) : |Real.exp z - (G : ℝ) / 2 ^ 100| ≤ (e : ℝ) / 2 ^ 100 := by
  simp only [expK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h1 := abs_le.2 ⟨h0, h1⟩
  rw [← Even.pow_abs (by decide : Even 28)] at h2
  have a := Real.exp_bound (x := ((z / 16 : ℚ) : ℝ)) (n := 28) (by exact_mod_cast h1) (by norm_num)
  have b : ∑ m ∈ Finset.range 28, ((z / 16 : ℚ) : ℝ) ^ m / m.factorial = (ser (z / 16) 27 1 : ℚ) := by
    rw [ser_eq _ _ _ one_pos, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; simp [div_eq_mul_inv]
  rw [b] at a
  have h2 : |((z / 16 : ℚ) : ℝ)| ^ 28 * ((28 : ℕ).succ / ((28 : ℕ).factorial * (28 : ℕ))) ≤ ((1 / 2 ^ 108 : ℚ) : ℝ) := by
    refine le_trans (le_of_eq ?_) ((Rat.cast_le (K := ℝ)).2 h2)
    push_cast; norm_num
  have a := abs_le.1 (a.trans h2)
  have h3 := (Rat.cast_le (K := ℝ)).2 h3
  have h4 := (Rat.cast_le (K := ℝ)).2 h4
  have h5 := (Rat.cast_le (K := ℝ)).2 h5
  have x : Real.exp z = Real.exp ((z / 16 : ℚ) : ℝ) ^ 16 := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  generalize ser (z / 16) 27 1 = s at *
  have l := pow_le_pow_left₀ (by push_cast at h3 ⊢; exact h3) (by push_cast at a ⊢; linarith only [a.1] : ((s - 1 / 2 ^ 108 : ℚ) : ℝ) ≤ Real.exp ((z / 16 : ℚ) : ℝ)) 16
  have u := pow_le_pow_left₀ (Real.exp_pos _).le (by push_cast at a ⊢; linarith only [a.2] : Real.exp ((z / 16 : ℚ) : ℝ) ≤ ((s + 1 / 2 ^ 108 : ℚ) : ℝ)) 16
  rw [← x] at l u
  have k : (0 : ℝ) < 2 ^ 100 := by positivity
  rw [show Real.exp z - (G : ℝ) / 2 ^ 100 = (Real.exp z * 2 ^ 100 - G) / 2 ^ 100 by field_simp, abs_div, abs_of_pos k]
  refine div_le_div_of_nonneg_right (abs_le.2 ?_) k.le
  have l := mul_le_mul_of_nonneg_right l k.le
  have u := mul_le_mul_of_nonneg_right u k.le
  push_cast at l u h4 h5
  exact ⟨by linarith only [l, h4], by linarith only [u, h5]⟩

end Mathri.Special.BesselN.F64.ExpConst
