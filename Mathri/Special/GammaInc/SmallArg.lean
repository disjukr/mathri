/-
The arguments of the polynomials for `a ≤ 1`: `s = σ·a + τ` for `σ = 1`, `2` (`sA_val`) and `y = x - 3/4` (`yA_val`) are rounded once; what that
costs on each range (`sub_err`, `sub_exact`, `sub_tiny`), and their last place (`sub_grid`).
-/
module

public import Mathri.Special.GammaInc.FCAll
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.EFT
import Mathri.Special.F64.RootFaithful
import Mathri.Special.F64.Dq
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `u·v + w` with an exact product is rounded once. -/
theorem fmaB_val (b : Bool) {u v w : Binary64} (fu : Fin64 u) (fv : Fin64 v) (fw : Fin64 w) (h : OnGrid (val u * val v)) (h1 : |val u * val v| ≤ 2 ^ 600)
    (h2 : |val u * val v + val w| ≤ 2 ^ 600) : Fin64 (fmaB b u v w) ∧ val (fmaB b u v w) = Model.roundAt fmt (val u * val v + val w) := by
  have n : (2 : ℝ) ^ 600 ≤ 2 ^ 1000 := by norm_num
  cases b
  · obtain ⟨f, e, -⟩ := op_mul fu fv (h1.trans n)
    rw [roundAt_of_onGrid h] at e
    obtain ⟨f', e', -⟩ := op_add f fw (by rw [e]; exact h2.trans n)
    rw [e] at e'
    exact ⟨f', e'⟩
  · have f := (op_fma fu fv fw (h2.trans n)).1
    exact ⟨f, fma_val f⟩

theorem sA_val (b : Bool) {a σ τ : Binary64} (fa : Fin64 a) (fσ : Fin64 σ) (fτ : Fin64 τ) (hσ : val σ = 1 ∨ val σ = 2) (hτ : |val τ| ≤ 1) (a0 : 0 ≤ val a) (a1 : val a ≤ 1) :
    Fin64 (sArg b σ τ a) ∧ val (sArg b σ τ a) = Model.roundAt fmt (val σ * val a + val τ) := by
  have h : |val σ * val a| ≤ 2 := by
    rcases hσ with h | h <;> rw [h, abs_of_nonneg (by positivity)] <;> linarith only [a1]
  refine fmaB_val b fσ fa fτ ?_ (h.trans (by norm_num)) ((abs_add_le _ _).trans ((add_le_add h hτ).trans (by norm_num)))
  rcases hσ with h | h <;> rw [h]
  · rw [one_mul]; exact onGrid_val fa
  · exact onGrid_two_mul (onGrid_val fa)

theorem yA_val (b : Bool) {q0 q1 q2 q3 x o : Binary64} (f0 : Fin64 q0) (f1 : Fin64 q1) (f2 : Fin64 q2) (f3 : Fin64 q3) (fx : Fin64 x) (fo : Fin64 o)
    (v0 : val q0 = 1) (v1 : val q1 = -3 / 4) (v2 : val q2 = 0) (v3 : val q3 = 1) (vo : val o = 1) (x0 : 0 ≤ val x) (x1 : val x ≤ 1) :
    Fin64 (mArg b q0 q1 q2 q3 x o) ∧ val (mArg b q0 q1 q2 q3 x o) = Model.roundAt fmt (val x - 3 / 4) := by
  obtain ⟨g1, e1, -⟩ := op_mul f1 fo (by rw [v1, vo]; norm_num [abs_le])
  obtain ⟨g3, e3, -⟩ := op_mul f3 fo (by rw [v3, vo]; norm_num)
  rw [v1, vo, mul_one, ← v1, roundAt_of_onGrid (onGrid_val f1), v1] at e1
  rw [v3, vo, mul_one, ← vo, roundAt_of_onGrid (onGrid_val fo), vo] at e3
  have ax : |val x| ≤ 1 := by rw [abs_of_nonneg x0]; exact x1
  obtain ⟨n1, n2⟩ := fmaB_val b f0 fx g1 (by rw [v0, one_mul]; exact onGrid_val fx) (by rw [v0, one_mul]; exact ax.trans (by norm_num))
    (by rw [v0, one_mul, e1]; exact (abs_add_le _ _).trans ((add_le_add ax (by norm_num [abs_le] : |(-3 / 4 : ℝ)| ≤ 1)).trans (by norm_num)))
  obtain ⟨d1, d2⟩ := fmaB_val b f2 fx g3 (by rw [v2, zero_mul]; exact onGrid_zero) (by rw [v2, zero_mul, abs_zero]; positivity) (by rw [v2, zero_mul, zero_add, e3, abs_one]; norm_num)
  rw [v2, zero_mul, zero_add, e3, ← vo, roundAt_of_onGrid (onGrid_val fo), vo] at d2
  rw [v0, one_mul, e1, show val x + -3 / 4 = val x - 3 / 4 by ring] at n2
  unfold mArg
  have B : |val x - 3 / 4| ≤ 1 := abs_le.2 ⟨by linarith only [x0], by linarith only [x1]⟩
  have B2 := abs_le_of_sub (roundAt_err (val x - 3 / 4))
  have h1 := div_fin n1 d1 (by rw [d2]; exact one_ne_zero) (by
    rw [d2, div_one, n2]; refine B2.trans ?_
    have u1 : u ≤ 1 := by norm_num [u]
    have η1 : η ≤ 1 := by norm_num [η]
    have := mul_le_mul u1 B (abs_nonneg _) zero_le_one
    linarith only [this, B, η1, (by norm_num : (3 : ℝ) ≤ 2 ^ (1023 : ℤ))])
  have h2 := div_val d1 h1
  refine ⟨h1, ?_⟩
  rw [h2, d2, div_one, roundAt_of_onGrid (onGrid_val n1), n2]

/-- One rounding of a number below `2^E`. -/
theorem sub_err {z : ℝ} {E : ℤ} (hE : -1021 ≤ E) (h : |z| < 2 ^ E) : |Model.roundAt fmt z - z| ≤ 2 ^ (E - 54) := by
  by_cases hz : z = 0
  · rw [hz, roundAt_of_onGrid onGrid_zero, sub_self, abs_zero]; positivity
  · exact Mathri.Special.RootFaithful.roundAt_sub_le_half_ulp hz hE h

/-- `w - n/4` is exact for `2^E ≤ w`, if it is not above `2^(E + 1)`. -/
theorem sub_exact {w : ℝ} {n E : ℤ} (hw : OnGrid w) (E0 : -10 ≤ E) (E1 : E ≤ 50) (h : 2 ^ E ≤ w) (h1 : |w - n / 4| ≤ 2 ^ (E + 1)) :
    Model.roundAt fmt (w - n / 4) = w - n / 4 := by
  obtain ⟨m, hm⟩ := exists_int_of_le hw E (h.trans (le_abs_self _))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 50 - E := ⟨(50 - E).toNat, by omega⟩
  have e : w - n / 4 = ((m - n * 2 ^ j : ℤ) : ℝ) * 2 ^ (E - 52) := by
    push_cast
    rw [sub_mul, ← hm, mul_assoc, ← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num), show (j : ℤ) + (E - 52) = -2 by omega]; norm_num; ring
  refine roundAt_of_onGrid ?_
  rw [e]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (E - 52)), show E + 1 = 53 + (E - 52) by ring, zpow_add₀ (by norm_num)] at h1
  have := le_of_mul_le_mul_right h1 (by positivity : (0 : ℝ) < 2 ^ (E - 52))
  exact_mod_cast this

/-- The last place of `w - n/4`, rounded. -/
theorem sub_grid {w : ℝ} {n : ℤ} (hw : OnGrid w) (w0 : 0 ≤ w) (n1 : 1 ≤ n) : ∃ k : ℤ, Model.roundAt fmt (w - n / 4) * 2 ^ 200 = k := by
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  rcases le_or_gt (1 / 1024) |Model.roundAt fmt (w - n / 4)| with h | h
  · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_roundAt _) (-10) (by rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num]; exact h)
    exact ⟨m * 2 ^ 138, by rw [hm, show (2 : ℝ) ^ ((-10 : ℤ) - 52) = 1 / 2 ^ 62 by norm_num]; push_cast; ring⟩
  · have e := roundAt_err (w - n / 4)
    have t := abs_sub_abs_le_abs_sub (w - n / 4) (Model.roundAt fmt (w - n / 4))
    rw [abs_sub_comm (w - n / 4) (Model.roundAt fmt (w - n / 4))] at t
    have u1 : u ≤ 1 / 2 := by norm_num [u]
    have η1 : η ≤ 1 / 1024 := by norm_num [η]
    have := mul_le_mul_of_nonneg_right u1 (abs_nonneg (w - n / 4))
    have z1 : |w - n / 4| ≤ 1 / 128 := by linarith only [h, e, t, this, η1]
    have w1 : 1 / 8 ≤ w := by linarith only [(abs_le.1 z1).1, n1']
    have ex := sub_exact (E := -3) hw (by norm_num) (by norm_num) (by norm_num; exact w1) (z1.trans (by norm_num))
    obtain ⟨m, hm⟩ := exists_int_of_le hw (-3) (by rw [abs_of_nonneg w0]; norm_num; exact w1)
    exact ⟨m * 2 ^ 145 - n * 2 ^ 198, by rw [ex, hm, show (2 : ℝ) ^ ((-3 : ℤ) - 52) = 1 / 2 ^ 55 by norm_num]; push_cast; ring⟩

/-- `x - 3/4` for a tiny `x`. -/
theorem sub_tiny {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2 ^ 63) : Model.roundAt fmt (x - 3 / 4) = -3 / 4 := by
  have n : (1 : ℝ) / 2 ^ 63 ≤ 1 / 1000 := by norm_num
  have e := sub_err (z := x - 3 / 4) (E := 0) (by norm_num) (by rw [zpow_zero]; exact abs_lt.2 ⟨by linarith only [x0], by linarith only [x1, n]⟩)
  have e' := abs_le.1 e
  have n2 : (2 : ℝ) ^ ((0 : ℤ) - 54) = 1 / 2 ^ 54 := by norm_num
  rw [n2] at e'
  have n3 : (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 := by norm_num
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_roundAt (x - 3 / 4)) (-1) (by
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact le_abs.2 (.inr (by linarith only [e'.2, x1, n, n3])))
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hm
  rw [hm] at e' ⊢
  have c : (1 : ℝ) / 2 ^ 63 + 1 / 2 ^ 54 < 1 / 2 ^ 53 := by norm_num
  have h1 : (m : ℝ) + 3 * 2 ^ 51 < 1 := by
    have : ((m : ℝ) + 3 * 2 ^ 51) * (1 / 2 ^ 53) < 1 * (1 / 2 ^ 53) := by linarith only [e'.2, x1, c]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have h2 : (-1 : ℝ) < m + 3 * 2 ^ 51 := by
    have : (-1 : ℝ) * (1 / 2 ^ 53) < ((m : ℝ) + 3 * 2 ^ 51) * (1 / 2 ^ 53) := by linarith only [e'.1, x0, c]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have h1' : m + 3 * 2 ^ 51 < 1 := by exact_mod_cast h1
  have h2' : -1 < m + 3 * 2 ^ 51 := by exact_mod_cast h2
  have : m = -(3 * 2 ^ 51) := by omega
  rw [this]; push_cast; norm_num

end Mathri.Special.GammaInc
