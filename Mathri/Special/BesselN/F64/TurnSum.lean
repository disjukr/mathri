/-
The sum of the errors near `x = n`, on reals: the value of a row of Airy's functions between the computed place and the true one (`row_near`), the value of the form from its
parts (`tot_ok`) and the derivative (`der_ok`).
-/
module

public import Mathri.Special.BesselN.F64.TurnAir
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Special.RiemannZeta (wz wordsOK)
open Mathri.Poly (ev deriv hasDerivAt_ev)

/-- A bound of the second derivative of the row on `[-1/4, 1/4]`, in units of `2^-128`. -/
def airL (i : ℕ) : ℤ := tl 2 (deriv (deriv (mrg 2 ((airRow i).map (wz 128)))))

private theorem mvt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {a b C : ℝ} (hC : ∀ x ∈ Set.uIcc a b, |f' x| ≤ C) : |f b - f a| ≤ C * |b - a| := by
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C) (fun x _ => (h x).hasDerivWithinAt)
    hC Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

theorem row_near {i : ℕ} (hw : wordsOK 128 (airRow i) ((airRow i).map (wz 128)) = true) {v w τ : ℝ} (hv : |v| ≤ 1 / 4) (hw' : |w| ≤ 1 / 4) (h : |w - v| ≤ τ) :
    |rv 2 (airRow i) w - rv 2 (airRow i) v| ≤ τ * (|rD i v| + (airL i : ℝ) / 2 ^ 128 * τ) ∧ |rD i w - rD i v| ≤ (airL i : ℝ) / 2 ^ 128 * τ := by
  set P := mrg 2 ((airRow i).map (wz 128)) with hP
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have τ0 := (abs_nonneg _).trans h
  have L : ∀ x : ℝ, |x| ≤ 1 / 4 → |ev (deriv (deriv P)) x / 2 ^ 128| ≤ (airL i : ℝ) / 2 ^ 128 := fun x hx => by
    rw [abs_div, abs_of_pos p]
    exact div_le_div_of_nonneg_right (tl_spec (q := 2) (hx.trans (by norm_num)) _) p.le
  have L0 : 0 ≤ (airL i : ℝ) / 2 ^ 128 := (abs_nonneg _).trans (L v hv)
  have near : ∀ x y, y ∈ Set.uIcc v x → |x| ≤ 1 / 4 → |y| ≤ 1 / 4 ∧ |y - v| ≤ |x - v| := fun x y hy hx => by
    refine ⟨?_, Set.abs_sub_left_of_mem_uIcc hy⟩
    obtain ⟨a0, a1⟩ := abs_le.1 hv
    obtain ⟨b0, b1⟩ := abs_le.1 hx
    obtain ⟨c0, c1⟩ : min v x ≤ y ∧ y ≤ max v x := hy
    exact abs_le.2 ⟨(le_min a0 b0).trans c0, c1.trans (max_le a1 b1)⟩
  have e : ∀ x, rv 2 (airRow i) x = ev P x / 2 ^ 128 := fun x => by rw [hP, mrg_ev 2 hw x]; field_simp
  have d1 : ∀ x, HasDerivAt (fun x => ev P x / 2 ^ 128) (rD i x) x := fun x => (hasDerivAt_ev P x).div_const _
  have d2 : ∀ x, HasDerivAt (rD i) (ev (deriv (deriv P)) x / 2 ^ 128) x := fun x => (hasDerivAt_ev (deriv P) x).div_const _
  have D : ∀ x, |x| ≤ 1 / 4 → |x - v| ≤ τ → |rD i x - rD i v| ≤ (airL i : ℝ) / 2 ^ 128 * τ := fun x hx hd =>
    (mvt d2 fun y hy => L y (near x y hy hx).1).trans (mul_le_mul_of_nonneg_left hd L0)
  refine ⟨?_, D w hw' h⟩
  rw [e, e]
  refine (mvt d1 (C := |rD i v| + (airL i : ℝ) / 2 ^ 128 * τ) fun y hy => ?_).trans ?_
  · obtain ⟨y1, y2⟩ := near w y hy hw'
    have := (abs_add_le (rD i y - rD i v) (rD i v)).trans (add_le_add_left (D y y1 (y2.trans h)) _)
    rw [sub_add_cancel] at this; linarith only [this]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h (add_nonneg (abs_nonneg _) (mul_nonneg L0 τ0))

/-- The value of the form from its parts: `R(1 + α) - βD + E`. -/
theorem tot_ok {Rc Dc Ac Bc R D α β E e₁ e₃ a bb Rm Dm Bm Am : ℝ} (h1 : |Rc - R| ≤ e₁) (h2 : |Ac - α| ≤ a) (hA : |Ac| ≤ Am) (h3 : |Bc - β| ≤ bb) (hB : |β| ≤ Bm)
    (h4 : |Dc - D| ≤ e₃) (hD : |Dc| ≤ Dm) (hR : |R| ≤ Rm) :
    |Rc * (1 + Ac) - Bc * Dc - (R * (1 + α) - β * D + E)| ≤ e₁ * (1 + Am) + Rm * a + bb * Dm + Bm * e₃ + |E| := by
  have := tri2 (tri3 h1 (mul_le' h1 hA) (mul_le' hR h2)) (tri3 (ng (mul_le' h3 hD)) (ng (mul_le' hB h4)) (abs_neg E).le)
  rw [show Rc - R + (Rc - R) * Ac + R * (Ac - α) + (-((Bc - β) * Dc) + -(β * (Dc - D)) + -E) = Rc * (1 + Ac) - Bc * Dc - (R * (1 + α) - β * D + E) by ring] at this
  linarith only [this]

end Mathri.Special.BesselN.F64
