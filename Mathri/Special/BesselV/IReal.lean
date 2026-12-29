/-
The modified Bessel function of the first kind of real order (DLMF 10.25.2),

    I_v x = (x/2)^v · Σ (x²/4)^k/(k!·Γ(v+k+1))      (`iV`).

It is the standard function for `x > 0` and every `v`, and for `x < 0` and integers `v`, where the power is `(x/2)^v` with
its sign.

* `iV_nat`: the integer orders are `Mathri.Special.BesselI.iR`; `iV_neg_nat`: `I_{-n} = I_n`; `iV_neg_arg`: the parity;
* `iV_has`: `x·I_v' = v·I_v + x·I_{v+1}`; `iV_has'`: `x·I_{v+1}' = x·I_v - (v+1)·I_{v+1}`; `iV_rec`: the recurrence;
* `iV_pos`.
-/
module

public import Mathri.Special.BesselV.Ser
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselI

/-- `I_v x`. -/
noncomputable def iV (v x : ℝ) : ℝ :=
  (x / 2) ^ v * ∑' k : ℕ, (x ^ 2 / 4) ^ k / ((k.factorial : ℝ) * Real.Gamma (v + k + 1))

theorem iV_eq (v x : ℝ) : iV v x = (x / 2) ^ v * gE v (x ^ 2 / 4) := rfl

theorem iV_nat (n : ℕ) (x : ℝ) : iV n x = iR n x := by
  rw [iV_eq, gE_nat, iR_eq, Real.rpow_natCast]

theorem iV_pos {v x : ℝ} (hv : -1 < v) (hx : 0 < x) : 0 < iV v x :=
  mul_pos (Real.rpow_pos_of_pos (half_pos hx) v) (gE_pos hv (by positivity))

/-- **The derivative**, `x·I_v' = v·I_v + x·I_{v+1}`. -/
theorem iV_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (iV v) (v / x * iV v x + iV (v + 1) x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (x / 2) x := ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by norm_num; ring)
  have h3 := (h1.rpow_const (p := v) (.inl (half_pos hx).ne')).mul ((gE_has v (x ^ 2 / 4)).comp x h2)
  refine h3.congr_deriv ?_
  have e1 : (x / 2) ^ v = (x / 2) ^ (v - 1) * (x / 2) := by
    rw [← Real.rpow_add_one (half_pos hx).ne', sub_add_cancel]
  rw [iV_eq, iV_eq, Real.rpow_add_one (half_pos hx).ne', e1]
  simp only [Function.comp]
  field_simp

/-- **The recurrence**, `I_v = 2(v+1)/x·I_{v+1} + I_{v+2}`. -/
theorem iV_rec (v : ℝ) {x : ℝ} (hx : 0 < x) : iV v x = 2 * (v + 1) / x * iV (v + 1) x + iV (v + 2) x := by
  have h := gE_rec v (x ^ 2 / 4)
  rw [iV_eq, iV_eq, iV_eq, h, show v + 2 = v + 1 + 1 by ring, Real.rpow_add_one (y := v + 1) (half_pos hx).ne', Real.rpow_add_one (half_pos hx).ne']
  field_simp
  ring

theorem iV_has' (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (iV (v + 1)) (iV v x - (v + 1) / x * iV (v + 1) x) x := by
  refine (iV_has (v + 1) hx).congr_deriv ?_
  rw [iV_rec v hx, show v + 1 + 1 = v + 2 by ring]
  field_simp; ring

theorem iV_neg_nat (n : ℕ) {x : ℝ} (hx : 0 < x) : iV (-n) x = iV n x := by
  have key : ∀ n : ℕ, iV (-n) x = iV n x ∧ iV (-n - 1) x = iV (n + 1) x := fun n => by
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      have h := iV_rec (-1) hx
      rw [show (-1 : ℝ) + 1 = 0 by ring, show (-1 : ℝ) + 2 = 1 by ring, mul_zero, zero_div, zero_mul, zero_add] at h
      rw [Nat.cast_zero, neg_zero, zero_sub, zero_add, h]
    | succ n ih =>
      have e : (-((n + 1 : ℕ) : ℝ)) = -n - 1 := by push_cast; ring
      have e' : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
      refine ⟨by rw [e, e']; exact ih.2, ?_⟩
      have h1 := iV_rec (-n - 1 - 1) hx
      have h2 := iV_rec n hx
      rw [show -(n : ℝ) - 1 - 1 + 1 = -n - 1 by ring, show -(n : ℝ) - 1 - 1 + 2 = -n by ring, ih.1, ih.2, h2] at h1
      rw [e, e', h1, show (n : ℝ) + 1 + 1 = n + 2 by ring]
      field_simp; ring
  exact (key n).1

/-- **The parity** of the integer orders. -/
theorem iV_neg_arg (n : ℤ) (x : ℝ) : iV n (-x) = (-1) ^ n * iV n x := by
  rw [iV_eq, iV_eq, neg_sq, Real.rpow_intCast, Real.rpow_intCast, neg_div, neg_eq_neg_one_mul, mul_zpow, mul_assoc]

end Mathri.Special.BesselV
