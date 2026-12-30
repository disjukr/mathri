/-
`turn_ok`: `J_n(x)` and `Y_n(x)` about `x = n`, `n ≥ 16`, by `turnE`.
-/
module

public import Mathri.Special.BesselN.F64.TurnFn
public import Mathri.Special.BesselN.F64.Border
public import Mathri.Special.BesselN.Order
public import Mathri.Promise.Cond
import Mathri.Special.BesselN.F64.TurnEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Border (Ph)

theorem turn_ok (b y : Bool) {n : ℕ} (hn : 16 ≤ n) (hn1 : n ≤ 2 ^ 31) {m x : Binary64} (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x)
    (h0 : val x < n → Ph n (val x) < n ^ 6 * (1023 / 2)) (h1 : (val x ^ 2 - n ^ 2) ^ 3 < n ^ 4 * ((if n = 16 then 2201 else 1737 : ℚ) : ℝ))
    {Γ : List Ty} {en ex : Exp Γ .f64} {ρ : Env Γ} (hm : en.evalP rw32 ρ = m) (hx : ex.evalP rw32 ρ = x) :
    F64.CondClose ((turnE b y en ex).evalP rw32 ρ) ((if y then yR else jR) n (val x)) |val x * deriv ((if y then yR else jR) n) (val x)| 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨t, t0, t1, ht⟩ := Border.between hn x0 (fun h => (h0 h).trans (mul_lt_mul_of_pos_left (by norm_num) (by positivity))) h1
  have Y0 : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos n0 _
  have hY : ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 * n = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, show (-(1 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ n0.ne']
  have G := geo hn hn1 t0 t1 ht Y0 hY h0 h1
  obtain ⟨c, i, f, e⟩ := turn_val b y ⟨fm, vm, hn, hn1, fx, x0, Y0, hY, G⟩
  rw [turn_eval b y hm hx c i]
  cases y
  · simp only [Bool.false_eq_true, ite_false] at e ⊢
    rw [sN_jR n x0, dN_jR n x0, ← deriv_jR n x0.ne'] at e
    exact .inl ⟨f, e.trans (le_of_eq (by rw [zpow_zero, one_mul]; norm_num; ring))⟩
  · simp only [ite_true] at e ⊢
    rw [sN_yR n x0, dN_yR n x0, ← deriv_yR n x0] at e
    exact .inl ⟨f, e.trans (le_of_eq (by rw [zpow_zero, one_mul]; norm_num; ring))⟩

end Mathri.Special.BesselN.F64
