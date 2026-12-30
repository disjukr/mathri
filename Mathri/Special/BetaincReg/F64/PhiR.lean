/-
`F = I_x(A, B)·A·(1-x)/(x^A·(1-x)^B)·Beta(A, B)` for `B ≤ 1`: between `W/(1+W)` and 1, `W = (1-x)·A`.
-/
module

public import Mathri.Special.BetaincReg.F64.Down
public import Mathri.Special.BetaincReg.Cmp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set

theorem bPhi_one {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (B1 : B ≤ 1) (h0 : 0 < x) (h1 : x < 1) :
    (1 - x) * A / (1 + (1 - x) * A) ≤ bPhi A B x ∧ bPhi A B x ≤ 1 := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have W0 : 0 < (1 - x) * A := mul_pos y0 hA
  have D := dn_pos hA hB h0 h1
  have dU : ∀ t : ℝ, t < 1 → HasDerivAt (fun t : ℝ => ((1 - t) * A)⁻¹) (A / ((1 - t) * A) ^ 2) t := fun t ht => by
    have := (((hasDerivAt_id t).const_sub 1).mul_const A).fun_inv (mul_pos (sub_pos.2 ht) hA).ne'
    refine this.congr_deriv ?_
    simp only [id]; ring
  have dL : ∀ t : ℝ, t < 1 → HasDerivAt (fun t : ℝ => (1 + (1 - t) * A)⁻¹) (A / (1 + (1 - t) * A) ^ 2) t := fun t ht => by
    have := ((((hasDerivAt_id t).const_sub 1).mul_const A).const_add 1).fun_inv (by have := mul_pos (sub_pos.2 ht) hA; simp only [id]; linarith only [this])
    refine this.congr_deriv ?_
    simp only [id]; ring
  have key := Mathri.Special.BetaincReg.near (a := A) (b := B) (x0 := x) (C := fun t => (((1 - t) * A)⁻¹ + (1 + (1 - t) * A)⁻¹) / 2)
    (G := fun t => (((1 - t) * A)⁻¹ - (1 + (1 - t) * A)⁻¹) / 2)
    (C' := fun t => (A / ((1 - t) * A) ^ 2 + A / (1 + (1 - t) * A) ^ 2) / 2) (G' := fun t => (A / ((1 - t) * A) ^ 2 - A / (1 + (1 - t) * A) ^ 2) / 2) hA hB h0 h1
    (fun t ht => ((((dU t (by linarith only [ht.2, h1])).add (dL t (by linarith only [ht.2, h1]))).div_const 2).continuousAt.continuousWithinAt))
    (fun t ht => ((((dU t (by linarith only [ht.2, h1])).sub (dL t (by linarith only [ht.2, h1]))).div_const 2).continuousAt.continuousWithinAt))
    (fun t ht => ((dU t (by linarith only [ht.2, h1])).add (dL t (by linarith only [ht.2, h1]))).div_const 2)
    (fun t ht => ((dU t (by linarith only [ht.2, h1])).sub (dL t (by linarith only [ht.2, h1]))).div_const 2) (fun t ht => by
      have t0 := ht.1
      have s0 : 0 < 1 - t := by linarith only [ht.2, h1]
      obtain ⟨w, hw⟩ : ∃ w, w = (1 - t) * A := ⟨_, rfl⟩
      have w0 : 0 < w := by rw [hw]; positivity
      have bt := mul_pos hB t0
      have e1 : t * (1 - t) * (A / w ^ 2) + (A - (A + B) * t) * w⁻¹ - 1 = (1 - B) * t / w := by
        field_simp; rw [hw]; ring
      have e2 : 1 - (t * (1 - t) * (A / (1 + w) ^ 2) + (A - (A + B) * t) * (1 + w)⁻¹) = (1 + w * (1 - t) + B * t * (1 + w)) / (1 + w) ^ 2 := by
        field_simp; rw [hw]; ring
      have p1 : 0 ≤ (1 - B) * t / w := div_nonneg (mul_nonneg (by linarith only [B1]) t0.le) w0.le
      have p2 : 0 ≤ (1 + w * (1 - t) + B * t * (1 + w)) / (1 + w) ^ 2 := by positivity
      rw [← e1] at p1
      rw [← e2] at p2
      rw [← hw, abs_le]
      constructor <;> linarith only [p1, p2])
  have key := abs_le.1 key
  have e : bPhi A B x = betainc A B x / dn A B x * ((1 - x) * A) := by unfold bPhi; field_simp
  rw [e]
  constructor
  · rw [div_le_iff₀ (by linarith only [W0]), ← sub_nonneg]
    have : dn A B x * (1 + (1 - x) * A)⁻¹ ≤ betainc A B x := by linarith only [key.1]
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith only [W0])] at this
    have : 1 ≤ betainc A B x / dn A B x * (1 + (1 - x) * A) := by rw [div_mul_eq_mul_div, le_div_iff₀ D]; linarith only [this]
    have := mul_le_mul_of_nonneg_right this W0.le
    linarith only [this]
  · have : betainc A B x ≤ dn A B x * ((1 - x) * A)⁻¹ := by linarith only [key.2]
    rw [← div_eq_mul_inv, le_div_iff₀ W0] at this
    rw [div_mul_eq_mul_div, div_le_one D]; exact this

end Mathri.Special.BetaincReg.F64
