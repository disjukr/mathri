/-
The negative orders from the positive ones, `v = -a`, integers included: `J_{-a} = cos(πa)·J_a - sin(πa)·Y_a`,
`Y_{-a} = sin(πa)·J_a + cos(πa)·Y_a` (`jV_neg`, `yV_neg`), with the slopes (`ord_of`), and the parity in `x` of the integer orders (`jV_neg_arg`).
-/
module

public import Mathri.Special.BesselJV.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselV Mathri.Special.BesselJ Filter Set

theorem jV_neg_nat (n : ℕ) {x : ℝ} (hx : 0 < x) : jV (-n) x = (-1) ^ n * jV n x := by
  have key : ∀ n : ℕ, jV (-n) x = (-1) ^ n * jV n x ∧ jV (-n - 1) x = (-1) ^ (n + 1) * jV (n + 1) x := fun n => by
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      have h := jV_rec (-1) hx
      rw [show (-1 : ℝ) + 1 = 0 by ring, show (-1 : ℝ) + 2 = 1 by ring, mul_zero, zero_div, zero_mul, zero_sub] at h
      rw [Nat.cast_zero, neg_zero, zero_sub, zero_add, h]; ring_nf
    | succ n ih =>
      have e : (-((n + 1 : ℕ) : ℝ)) = -n - 1 := by push_cast; ring
      have e' : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
      refine ⟨by rw [e, e']; exact ih.2, ?_⟩
      have h1 := jV_rec (-n - 1 - 1) hx
      have h2 := jV_rec n hx
      rw [show -(n : ℝ) - 1 - 1 + 1 = -n - 1 by ring, show -(n : ℝ) - 1 - 1 + 2 = -n by ring, ih.1, ih.2, h2] at h1
      rw [e, e', h1, show (n : ℝ) + 1 + 1 = n + 2 by ring, pow_succ, pow_succ]
      field_simp; ring
  exact (key n).1

/-- **The parity** of the integer orders. -/
theorem jV_neg_arg (n : ℤ) (x : ℝ) : jV n (-x) = (-1) ^ n * jV n x := by
  rw [jV, jV, neg_sq, Real.rpow_intCast, Real.rpow_intCast, neg_div, neg_eq_neg_one_mul, mul_zpow, mul_assoc]

private theorem nat_of {a : ℝ} (a0 : 0 ≤ a) (h : ¬ NI a) : ∃ n : ℕ, a = n := by
  have e := not_not.1 h
  have : 0 ≤ round a := by rw [← e] at a0; exact_mod_cast a0
  exact ⟨(round a).toNat, e.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg this).symm)⟩

private theorem cs_nat (n : ℕ) : Real.cos (Real.pi * n) = (-1) ^ n ∧ Real.sin (Real.pi * n) = 0 := by
  rw [mul_comm]; exact ⟨Real.cos_nat_mul_pi n, Real.sin_nat_mul_pi n⟩

theorem jV_neg {a : ℝ} (a0 : 0 ≤ a) {x : ℝ} (hx : 0 < x) : jV (-a) x = Real.cos (Real.pi * a) * jV a x - Real.sin (Real.pi * a) * yV a x := by
  by_cases h : NI a
  · exact jV_refl h x
  · obtain ⟨n, rfl⟩ := nat_of a0 h
    rw [(cs_nat n).1, (cs_nat n).2, zero_mul, sub_zero]; exact jV_neg_nat n hx

theorem yV_neg {a : ℝ} (a0 : 0 ≤ a) (x : ℝ) : yV (-a) x = Real.sin (Real.pi * a) * jV a x + Real.cos (Real.pi * a) * yV a x := by
  by_cases h : NI a
  · exact yV_refl h x
  · obtain ⟨n, rfl⟩ := nat_of a0 h
    rw [(cs_nat n).1, (cs_nat n).2, zero_mul, zero_add, yV_nat]
    have r : round (-(n : ℝ)) = -(n : ℤ) := by rw [show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; rfl]; exact round_intCast _
    rw [yV, r, ite_eq_left (by push_cast; rfl), Int.natAbs_neg, Int.natAbs_natCast]
    split_ifs with c
    · have : n = 0 := by omega
      subst this; simp
    · rfl

/-- `J_v`, or `Y_v` for `y`. -/
noncomputable def fV (y : Bool) : ℝ → ℝ → ℝ := if y then yV else jV

/-- **The value and the slope** for the order `v = a` (`b = 0`) or `v = -a` (`b = a`). -/
theorem ord_of (y : Bool) {v a b x c s : ℝ} (a0 : 0 ≤ a) (hx : 0 < x) (hv : b = 0 ∧ v = a ∨ b = a ∧ v = -a)
    (hc : c = if y then Real.sin (Real.pi * b) else Real.cos (Real.pi * b)) (hs : s = if y then -Real.cos (Real.pi * b) else Real.sin (Real.pi * b)) :
    fV y v x = c * jV a x - s * yV a x ∧ x * deriv (fV y v) x = c * jD a x - s * yD a x := by
  have h : ∀ t, 0 < t → fV y v t = c * jV a t - s * yV a t := fun t ht => by
    rw [hc, hs]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases y
    · simp [fV]
    · simp [fV]
    · simp only [fV, Bool.false_eq_true, ite_false]; exact jV_neg a0 ht
    · simp only [fV, ite_true]; rw [yV_neg a0]; ring
  refine ⟨h x hx, ?_⟩
  have d := ((jV_has a hx).const_mul c).sub ((yV_eq (.inl a0) hx).1.const_mul s)
  have e : fV y v =ᶠ[nhds x] fun t => c * jV a t - s * yV a t := eventually_of_mem (Ioi_mem_nhds hx) h
  rw [(d.congr_of_eventuallyEq e).deriv]; field_simp

end Mathri.Special.BesselJV
