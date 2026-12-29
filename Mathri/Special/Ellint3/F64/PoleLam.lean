/-
`Λ = log((D + Y)²/|D² - Y²|)/2` as `atanh` of the quotient `q` of the two: `Λ = q·rcI(-q²)` (`lam_rc`), `q ≤ Λ` (`lam_ge`).
-/
module

public import Mathri.Special.Real.EllPArg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real

variable {D Y : ℝ}

theorem lam_rc (D0 : 0 < D) (Y0 : 0 < Y) (h : min D Y < max D Y) :
    Real.log ((D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) / 2 = min D Y / max D Y * rcI (-(min D Y / max D Y * (min D Y / max D Y))) := by
  have a0 : 0 < min D Y := lt_min D0 Y0
  have b0 : 0 < max D Y := a0.trans h
  have e1 : (D + Y) * (D + Y) = (max D Y + min D Y) * (max D Y + min D Y) := by
    rcases le_total D Y with k | k
    · rw [max_eq_right k, min_eq_left k]; ring
    · rw [max_eq_left k, min_eq_right k]
  have e2 : |D ^ 2 - Y ^ 2| = max D Y ^ 2 - min D Y ^ 2 := by
    rcases le_total D Y with k | k
    · rw [max_eq_right k, min_eq_left k, abs_of_nonpos (by nlinarith only [k, D0, Y0])]; ring
    · rw [max_eq_left k, min_eq_right k, abs_of_nonneg (by nlinarith only [k, D0, Y0])]
  rw [e1, e2]
  generalize min D Y = a at *
  generalize max D Y = c at *
  have q0 := div_pos a0 b0
  have q1 : a / c < 1 := (div_lt_one b0).2 h
  rw [rcI_neg q0 q1]
  have p : 0 < c ^ 2 - a ^ 2 := by nlinarith only [h, a0]
  have p' : 0 < 1 - a / c * (a / c) := by rw [show 1 - a / c * (a / c) = (c ^ 2 - a ^ 2) / c ^ 2 by field_simp]; positivity
  have e : 1 + 2 * (a / c * (1 + a / c)) / (1 - a / c * (a / c)) = (c + a) * (c + a) / (c ^ 2 - a ^ 2) := by
    rw [eq_div_iff p.ne', add_mul, div_mul_eq_mul_div, ← eq_sub_iff_add_eq', div_eq_iff p'.ne']; field_simp; ring
  rw [e]; have := q0.ne'; field_simp

theorem lam_ge (D0 : 0 < D) (Y0 : 0 < Y) (h : min D Y < max D Y) :
    min D Y / max D Y ≤ Real.log ((D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) / 2 := by
  have a0 : 0 < min D Y := lt_min D0 Y0
  have b0 : 0 < max D Y := a0.trans h
  rw [lam_rc D0 Y0 h]
  generalize min D Y = a at *
  generalize max D Y = c at *
  have q0 := div_pos a0 b0
  have q1 : a / c < 1 := (div_lt_one b0).2 h
  rw [rcI_neg q0 q1]
  generalize a / c = q at *
  have p : 0 < 1 - q := by linarith only [q1]
  have e : 1 + 2 * (q * (1 + q)) / (1 - q * q) = (1 + q) / (1 - q) := by
    have : 0 < 1 - q * q := by nlinarith only [q0, q1]
    rw [eq_div_iff p.ne', add_mul, div_mul_eq_mul_div, ← eq_sub_iff_add_eq', div_eq_iff this.ne']; ring
  rw [e, Real.log_div (by linarith only [q0]) p.ne']
  have t := sum_le_hasSum (Finset.range 1) (fun i _ => by positivity) (Real.hasSum_log_sub_log_of_abs_lt_one (x := q) (by rw [abs_of_pos q0]; exact q1))
  simp at t
  rw [mul_div_assoc', le_div_iff₀ (by linarith only [q0])]
  have := mul_le_mul_of_nonneg_left t q0.le
  linarith only [this]

end Mathri.Special.Ellint3.F64
