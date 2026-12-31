/-
The program's rationals on the square `|x|, |v| ≤ 1`: `N` and `D` are not small against the sum of the magnitudes of their coefficients (`RatP.sq`),
which bounds the relative error of their evaluation.
-/
module

public import Mathri.Special.GammaIncInv.RatCmp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb Mathri.Poly

namespace RatP

/-- On one box of `(w, z) = (2v, 2x)`. -/
def sqBox (F : RatP) (M : ℕ) (w0 : Int) (ew : ℕ) (z0 : Int) (ez : ℕ) : Bool :=
  (Aff.mk (2 ^ (ez + 1)) z0 1).force fun X => (Aff.mk (2 ^ (ew + 1)) w0 1).force fun V =>
  forceN (Nat.log2 (polB F.J X V F.N + polB F.J X V F.D) + 1) fun b => forceZ (V.M ^ F.J * X.M ^ F.D.length) fun H =>
  (decide (polB F.J X V F.N < 2 ^ b) && decide (polB F.J X V F.D < 2 ^ b)) &&
  (decide (H * pn F.N ≤ M * lowB F.J X V F.N b F.D.length) && decide (H * pn F.D ≤ M * lowB F.J X V F.D b F.D.length))

def sq (F : RatP) (M : ℕ) (c : Cut) : Bool :=
  (decide (0 < F.D.length) && decide (F.N.length = F.D.length)) &&
  (F.N.all (fun r => decide (r.length ≤ F.J)) && F.D.all (fun r => decide (r.length ≤ F.J))) && c.all (F.sqBox M) 0 0 0 0

theorem of_sq {F : RatP} {M : ℕ} {c : Cut} (h : F.sq M c = true) {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    (pn F.N : ℝ) ≤ M * ev F.N x v ∧ (pn F.D : ℝ) ≤ M * ev F.D x v := by
  simp only [sq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨m0, h2⟩, h3, h4⟩, hc⟩ := h
  have key := Cut.all_spec (G := fun w z => (pn F.N : ℝ) ≤ M * ev F.N (z / 2) (w / 2) ∧ (pn F.D : ℝ) ≤ M * ev F.D (z / 2) (w / 2)) ?_ c 0 0 0 0 hc
    (2 * v) (2 * x) (by rw [abs_mul, abs_two]; linarith only [hv]) (by rw [abs_mul, abs_two]; linarith only [hx])
  · simpa using key
  clear hc hx hv x v
  intro w0 ew z0 ez hb w z hw hz
  simp only [sqBox, Aff.force_eq, forceN_eq, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
  set X : Aff := ⟨2 ^ (ez + 1), z0, 1⟩ with hX
  set V : Aff := ⟨2 ^ (ew + 1), w0, 1⟩ with hV
  have X0 : (0 : ℝ) < X.M := by rw [hX]; push_cast; positivity
  have V0 : (0 : ℝ) < V.M := by rw [hV]; push_cast; positivity
  obtain ⟨⟨b1, b2⟩, k1, k2⟩ := hb
  set b := Nat.log2 (polB F.J X V F.N + polB F.J X V F.D) + 1
  have l1 := lowB_le X0.ne' V0.ne' h3 m0 h2.le b1 hw hz
  have l2 := lowB_le X0.ne' V0.ne' h4 m0 le_rfl b2 hw hz
  rw [ev_subst X0.ne' V0.ne' w z _ h3, h2] at l1
  rw [ev_subst X0.ne' V0.ne' w z _ h4] at l2
  have ex : X.at z = (z0 + z) / 2 ^ ez / 2 := by simp only [hX, Aff.at]; push_cast; field_simp; ring
  have ew' : V.at w = (w0 + w) / 2 ^ ew / 2 := by simp only [hV, Aff.at]; push_cast; field_simp; ring
  rw [ex, ew'] at l1 l2
  have H0 : (0 : ℝ) < V.M ^ F.J * X.M ^ F.D.length := by positivity
  have k1' : ((V.M ^ F.J * X.M ^ F.D.length : ℝ) * pn F.N) ≤ M * lowB F.J X V F.N b F.D.length := by exact_mod_cast k1
  have k2' : ((V.M ^ F.J * X.M ^ F.D.length : ℝ) * pn F.D) ≤ M * lowB F.J X V F.D b F.D.length := by exact_mod_cast k2
  have m1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have m2 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  exact ⟨le_of_mul_le_mul_left (by linarith only [k1', m1]) H0, le_of_mul_le_mul_left (by linarith only [k2', m2]) H0⟩

end RatP

end Mathri.Special.GammaIncInv
