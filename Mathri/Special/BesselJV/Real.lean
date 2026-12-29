/-
The Bessel functions of real order `v`, for `x > 0` (DLMF 10.2.2, 10.2.3):

    J_v x = (x/2)^v·Σ (-x²/4)^k/(k!·Γ(v+k+1))                                       (`jV`),
    Y_v x = (cos(πv)·J_v x - J_{-v} x)/sin(πv)                                       (`yV`),

`1/Γ = 0` at the poles; at an integer `n ≥ 0` the second is its limit, `Mathri.Special.BesselJ.yR n`, and `Y_{-n} = (-1)^n·Y_n`.

* `jV_nat`, `yV_nat`: the integer orders are `jR`, `yR`;
* `jD`, `yD`: `x·J_v'` and `x·Y_v'`; `jV_has`, `jD_has`, `yV_eq`: **Bessel's equation** `x·(x·f')' = -(x² - v²)·f`, for
  every `v` and for `v ≥ 0` or no integer;
* `jV_refl`, `yV_refl`: the reflection of the orders that are no integers.
-/
module

public import Mathri.Special.BesselV.Ser
public import Mathri.Special.BesselJ.Real
public import Mathlib.Algebra.Order.Round
import Mathri.Special.BesselN.Order
import Mathri.Special.BesselN.Rec
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Mathri.Special.BesselV Mathri.Special.BesselJ Mathri.Special.BesselI

/-- `J_v x`. -/
noncomputable def jV (v x : ℝ) : ℝ := (x / 2) ^ v * gE v (-(x ^ 2 / 4))

open Classical in
/-- `Y_v x`. -/
noncomputable def yV (v x : ℝ) : ℝ :=
  if (round v : ℝ) = v then (if 0 ≤ round v then 1 else (-1) ^ (round v).natAbs) * yR (round v).natAbs x
  else (Real.cos (Real.pi * v) * jV v x - jV (-v) x) / Real.sin (Real.pi * v)

/-- `v` is no integer. -/
def NI (v : ℝ) : Prop := (round v : ℝ) ≠ v

theorem NI.sin {v : ℝ} (h : NI v) : Real.sin (Real.pi * v) ≠ 0 := fun e => by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 e
  have : (n : ℝ) = v := by
    refine mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))
  exact h (by rw [← this, round_intCast])

theorem NI.add_one {v : ℝ} (h : NI v) : NI (v + 1) := fun e => h (by
  have : v = ((round (v + 1) - 1 : ℤ) : ℝ) := by push_cast; linarith only [e]
  conv_lhs => rw [this, round_intCast]
  exact this.symm)

theorem jV_nat (n : ℕ) (x : ℝ) : jV n x = jR n x := by
  rw [jV, gE_nat, jR_eq, Real.rpow_natCast]

theorem yV_nat (n : ℕ) (x : ℝ) : yV n x = yR n x := by
  have h : round (n : ℝ) = (n : ℤ) := round_natCast n
  rw [yV, h, Int.cast_natCast]; simp

theorem yV_ni {v : ℝ} (h : NI v) (x : ℝ) : yV v x = (Real.cos (Real.pi * v) * jV v x - jV (-v) x) / Real.sin (Real.pi * v) := by
  rw [yV, ite_eq_right h]

theorem jV_rec (v : ℝ) {x : ℝ} (hx : 0 < x) : jV v x = 2 * (v + 1) / x * jV (v + 1) x - jV (v + 2) x := by
  have h := gE_rec v (-(x ^ 2 / 4))
  rw [jV, jV, jV, h, show v + 2 = v + 1 + 1 by ring, Real.rpow_add_one (y := v + 1) (half_pos hx).ne', Real.rpow_add_one (half_pos hx).ne']
  field_simp; ring

/-- `x·J_v'`. -/
noncomputable def jD (v x : ℝ) : ℝ := v * jV v x - x * jV (v + 1) x

/-- `x·Y_v'`. -/
noncomputable def yD (v x : ℝ) : ℝ := v * yV v x - x * yV (v + 1) x

theorem jV_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (jV v) (jD v x / x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 4)) (-(x / 2)) x := ((hasDerivAt_pow 2 x).div_const 4).neg.congr_deriv (by norm_num; ring)
  have h3 := (h1.rpow_const (p := v) (.inl (half_pos hx).ne')).mul ((gE_has v (-(x ^ 2 / 4))).comp x h2)
  refine h3.congr_deriv ?_
  rw [jD, jV, jV, Real.rpow_sub_one (half_pos hx).ne', Real.rpow_add_one (half_pos hx).ne']
  simp only [Function.comp]; field_simp; ring

theorem jD_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (jD v) (-((x ^ 2 - v ^ 2) / x * jV v x)) x := by
  refine (((jV_has v hx).const_mul v).sub ((hasDerivAt_id x).mul (jV_has (v + 1) hx))).congr_deriv ?_
  have h := jV_rec v hx
  have h2 : jV (v + 2) x = 2 * (v + 1) / x * jV (v + 1) x - jV v x := by linarith only [h]
  simp only [id]
  rw [jD, jD, show v + 1 + 1 = v + 2 by ring, h2]; field_simp; ring

/-- `Y_{v+1}` of the orders that are no integers. -/
private theorem yD_ni {v : ℝ} (h : NI v) {x : ℝ} (hx : 0 < x) :
    yD v x = (Real.cos (Real.pi * v) * jD v x - jD (-v) x) / Real.sin (Real.pi * v) := by
  have hs := h.sin
  have r := jV_rec (-v - 1) hx
  rw [show -v - 1 + 1 = -v by ring, show -v - 1 + 2 = -v + 1 by ring] at r
  rw [yD, yV_ni h, yV_ni h.add_one, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi, jD, jD, show -(v + 1) = -v - 1 by ring, r]
  field_simp; ring

private theorem yN_has (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (yV n) (yD n x / x) x ∧ HasDerivAt (yD n) (-((x ^ 2 - (n : ℝ) ^ 2) / x * yV n x)) x := by
  have e : ∀ {y : ℝ}, 0 < y → ∀ m : ℕ, yV m y = sN (yR 0) (yR 1) m y := fun hy m => by rw [yV_nat, sN_yR m hy]
  have eD : ∀ {y : ℝ}, 0 < y → yD n y = dN (yR 0) (yR 1) n y := fun hy => by
    rw [yD, dN, e hy n, ← e hy (n + 1)]; push_cast; rfl
  rw [eD hx, e hx n]
  refine ⟨(sN_has sol_y hx n).congr_of_eventuallyEq ?_, ((dN_has sol_y hx n).congr_of_eventuallyEq ?_).congr_deriv (by ring)⟩
  · filter_upwards [lt_mem_nhds hx] with y hy using e hy n
  · filter_upwards [lt_mem_nhds hx] with y hy using eD hy

/-- **Bessel's equation of `Y_v`.** -/
theorem yV_eq {v : ℝ} (hv : 0 ≤ v ∨ NI v) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (yV v) (yD v x / x) x ∧ HasDerivAt (yD v) (-((x ^ 2 - v ^ 2) / x * yV v x)) x := by
  by_cases h : NI v
  · constructor
    · rw [show yV v = fun x => (Real.cos (Real.pi * v) * jV v x - jV (-v) x) / Real.sin (Real.pi * v) from funext (yV_ni h)]
      refine ((((jV_has v hx).const_mul _).sub (jV_has (-v) hx)).div_const _).congr_deriv ?_
      rw [yD_ni h hx]; ring
    · refine HasDerivAt.congr_of_eventuallyEq (f := fun x => (Real.cos (Real.pi * v) * jD v x - jD (-v) x) / Real.sin (Real.pi * v)) ?_
        (by filter_upwards [lt_mem_nhds hx] with y hy using yD_ni h hy)
      refine ((((jD_has v hx).const_mul _).sub (jD_has (-v) hx)).div_const _).congr_deriv ?_
      rw [yV_ni h]; ring
  · have h0 := hv.resolve_right h
    have e := not_not.1 h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, v = n := by
      have : 0 ≤ round v := by rw [← e] at h0; exact_mod_cast h0
      exact ⟨(round v).toNat, e.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg this).symm)⟩
    subst hn; exact yN_has n hx

theorem jV_refl {v : ℝ} (h : NI v) (x : ℝ) : jV (-v) x = Real.cos (Real.pi * v) * jV v x - Real.sin (Real.pi * v) * yV v x := by
  rw [yV_ni h, mul_div_cancel₀ _ h.sin]; ring

theorem NI.neg {v : ℝ} (h : NI v) : NI (-v) := fun e => h (by
  have : v = ((-round (-v) : ℤ) : ℝ) := by push_cast; linarith only [e]
  conv_lhs => rw [this, round_intCast]
  exact this.symm)

theorem yV_refl {v : ℝ} (h : NI v) (x : ℝ) : yV (-v) x = Real.sin (Real.pi * v) * jV v x + Real.cos (Real.pi * v) * yV v x := by
  have := h.sin
  have t := Real.sin_sq_add_cos_sq (Real.pi * v)
  rw [yV_ni h.neg, yV_ni h, neg_neg, mul_neg, Real.cos_neg, Real.sin_neg]; field_simp; linear_combination (-(jV v x)) * t

end Mathri.Special.BesselJV
