/-
Lower bounds of `(x/2)^v·K_v(x)` for `0 < x ≤ 2`, `v ≥ 0`: it decreases, so is at least `K_v(2) ≥ K_0(2)` (`kLow`), and for `v ≤ 1/2` it is
at least `K_0(2)·(1 + 2Φ)`, `Φ = phi v (x/2)` (`kLowPhi`).
-/
module

public import Mathri.Special.BesselV.KReal
public import Mathri.Special.BesselV.SmallK
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set

private theorem anti {f f' : ℝ → ℝ} (h : ∀ y, 0 < y → y ≤ 2 → HasDerivAt f (f' y) y) (h0 : ∀ y, 0 < y → y ≤ 2 → f' y ≤ 0) {x : ℝ} (hx : 0 < x)
    (h2 : x ≤ 2) : f 2 ≤ f x := by
  have m : AntitoneOn f (Icc x 2) := antitoneOn_of_deriv_nonpos (convex_Icc x 2)
    (fun y hy => (h y (hx.trans_le hy.1) hy.2).continuousAt.continuousWithinAt)
    (fun y hy => by rw [interior_Icc] at hy; exact (h y (hx.trans hy.1) hy.2.le).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [interior_Icc] at hy; rw [(h y (hx.trans hy.1) hy.2.le).deriv]; exact h0 y (hx.trans hy.1) hy.2.le)
  exact m ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2

private theorem pk_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => (x / 2) ^ v * kV v x) (-((x / 2) ^ v * kV (v - 1) x)) x := by
  have t0 : 0 < x / 2 := by linarith only [hx]
  have h1 : HasDerivAt (fun x : ℝ => (x / 2) ^ v) (1 / 2 * v * (x / 2) ^ (v - 1)) x :=
    ((hasDerivAt_id x).div_const 2).rpow_const (.inl t0.ne')
  have h2 := kV_has' (v - 1) hx
  rw [show v - 1 + 1 = v by ring] at h2
  refine (h1.mul h2).congr_deriv ?_
  rw [Real.rpow_sub_one t0.ne']
  field_simp; ring

theorem kLow {v x : ℝ} (hx : 0 < x) (h2 : x ≤ 2) : kV 0 2 ≤ (x / 2) ^ v * kV v x := by
  have a := anti (fun y hy _ => pk_has v hy) (fun y hy _ => neg_nonpos.2 (mul_nonneg (Real.rpow_nonneg (by linarith only [hy]) _) (kV_pos _ hy).le)) hx h2
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.one_rpow, one_mul] at a
  exact (kV_mono (by rw [abs_zero]; exact abs_nonneg v) two_pos).trans a

/-- `2μΦ - 1 = -t^(2μ)`. -/
theorem phi_eq (μ t : ℝ) : 2 * μ * phi μ t - 1 = -t ^ (2 * μ) := by
  rw [phi]
  split_ifs with h
  · rw [h]; simp
  · field_simp; ring

theorem kLowPhi {v x : ℝ} (hx : 0 < x) (h2 : x ≤ 2) : kV 0 2 * (1 + 2 * phi v (x / 2)) ≤ (x / 2) ^ v * kV v x := by
  have K0 := kV_pos 0 (two_pos : (0 : ℝ) < 2)
  have a := anti (f := fun x => (x / 2) ^ v * kV v x - kV 0 2 * (1 + 2 * phi v (x / 2)))
    (f' := fun x => -((x / 2) ^ v * kV (v - 1) x) - kV 0 2 * (2 * (-(x / 2) ^ (2 * v) / (x / 2) * (1 / 2)))) (fun y hy _ => by
      have h := (phi_has v (by linarith only [hy] : 0 < y / 2)).comp y ((hasDerivAt_id y).div_const 2)
      rw [phi_eq v] at h
      exact (pk_has v hy).sub (((h.const_mul 2).const_add 1).const_mul _)) (fun y hy y2 => by
      have t0 : 0 < y / 2 := by linarith only [hy]
      have l := kLow (v := 1 - v) hy y2
      rw [show kV (1 - v) y = kV (v - 1) y by rw [← kV_neg, neg_sub]] at l
      have p1 := Real.rpow_pos_of_pos t0 (2 * v - 1)
      have m := mul_le_mul_of_nonneg_left l p1.le
      rw [← mul_assoc, ← Real.rpow_add t0, show 2 * v - 1 + (1 - v) = v by ring] at m
      rw [show -(y / 2) ^ (2 * v) / (y / 2) = -(y / 2) ^ (2 * v - 1) by rw [Real.rpow_sub_one t0.ne', neg_div]]
      linarith only [m]) hx h2
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.one_rpow, one_mul] at a
  have p1 : phi v 1 = 0 := by rw [phi]; split_ifs <;> simp
  rw [p1] at a
  have := kV_mono (v := 0) (w := v) (by rw [abs_zero]; exact abs_nonneg v) (two_pos : (0 : ℝ) < 2)
  linarith only [a, this]

end Mathri.Special.BesselV
