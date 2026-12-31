/-
Path T of the inverses of the incomplete gamma functions: for `0 < a ≤ 1` and `Γ(a, x) = e^-y`, the program's rational of `y` and `a` is within
`55/2^32` relatively of `x`; the first one for `385/256 ≤ y ≤ 61/8`, the second for `61/8 ≤ y ≤ 105`.
-/
module

public import Mathri.Special.GammaIncInv.T
public import Mathri.Special.GammaIncInv.RatDataT
import Mathri.Special.GammaIncInv.TCmp0
import Mathri.Special.GammaIncInv.TCmp1
import Mathri.Special.GammaIncInv.TCmp2
import Mathri.Special.GammaIncInv.TCmp3
import Mathri.Special.GammaIncInv.TCmp4
import Mathri.Special.GammaIncInv.TCmp5
import Mathri.Special.GammaIncInv.TCmp6
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb Set

/-- What a rational of path T gives. -/
def TGood (F : RatP) (a x y : ℝ) : Prop :=
  1 / 2 ^ 14 ≤ F.den (F.argx y) (F.argv a) ∧ 0 < F.num (F.argx y) (F.argv a) ∧
  |x - F.num (F.argx y) (F.argv a) / F.den (F.argx y) (F.argv a)| ≤ 55 / 2 ^ 32 * (F.num (F.argx y) (F.argv a) / F.den (F.argx y) (F.argv a))

private theorem t_good {F : RatP} {P : LP} {z1 : Int} {e1 : ℕ} {c : Cut} (hc : F.cmpAt (tPiece P) 52 z1 e1 c = true) (hP : P ∈ tPieces)
    (h1 : 0 < P.th) (h3 : 0 < P.q0) {a x y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 < x) (hxy : gc a x = Real.exp (-y)) (hy : y ≤ 105)
    (h : y ∈ Icc P.lo P.hi) (hr : |2 ^ e1 * P.z y - z1| ≤ 2) : TGood F a x y := by
  have k := (t_near ha ha1 hx hxy hy hP h).1
  have hw : |4 * a - 2| ≤ 2 := abs_le.2 ⟨by linarith only [ha], by linarith only [ha1]⟩
  have g := RatP.of_cmpAt hc hw hr
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q00 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have e0 : ((z1 : ℝ) + (2 ^ e1 * P.z y - z1)) / 2 ^ e1 = P.z y := by field_simp; ring
  rw [e0] at g
  have e2 : ((tPiece P).tm + (tPiece P).th * P.z y : ℝ) / (tPiece P).q0 = y := by
    simp only [tPiece, LP.z]; push_cast; field_simp; ring
  have e3 : ((tPiece P).am + (tPiece P).ah * (4 * a - 2) : ℝ) / (tPiece P).q1 = a := by simp only [tPiece]; push_cast; ring
  rw [e2, e3, tPiece_val] at g
  obtain ⟨g1, g2, g3⟩ := g
  have D0 : 0 < F.den (F.argx y) (F.argv a) := lt_of_lt_of_le (by positivity) g1
  unfold TGood
  set r := F.num (F.argx y) (F.argv a) / F.den (F.argx y) (F.argv a) with hr'
  obtain ⟨g4, g5⟩ := abs_le.1 g3
  obtain ⟨k1, k2⟩ := abs_le.1 k
  push_cast at g4 g5
  have r0 : 0 < r := by linarith only [g4, g2]
  refine ⟨g1, ?_, abs_le.2 ⟨by linarith only [g4, g5, k1, k2, g2, hx], by linarith only [g4, g5, k1, k2, g2, hx]⟩⟩
  have : F.num (F.argx y) (F.argv a) = r * F.den (F.argx y) (F.argv a) := by rw [hr', div_mul_cancel₀ _ D0.ne']
  rw [this]; exact mul_pos r0 D0

/-- **Path T.** -/
theorem t_row {a x y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 < x) (hxy : gc a x = Real.exp (-y)) (h0 : 385 / 256 ≤ y) (hy : y ≤ 105) :
    (y ≤ 61 / 8 → TGood RatDataT.F9 a x y) ∧ (61 / 8 ≤ y → TGood RatDataT.F10 a x y) := by
  obtain ⟨P, hP, h⟩ := t_piece (y := y) (by linarith only [h0]) (by linarith only [hy])
  have h' := h
  have hP' := hP
  simp only [tPieces, List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨l, u⟩ := h' <;>
    simp only [LP.lo, LP.hi, tP0, tP1, tP2, tP3, tP4, tP5, tP6, tP7] at l u <;> push_cast at l u
  · refine ⟨fun _ => ?_, fun k => absurd k (by norm_num at u ⊢; linarith only [u])⟩
    rcases le_total y (101 / 64) with m | m
    · exact t_good tcmp0 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
        simp only [LP.z, tP0]; push_cast; exact abs_le.2 ⟨by linarith only [h0], by linarith only [m]⟩)
    · exact t_good tcmp1 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
        simp only [LP.z, tP0]; push_cast; exact abs_le.2 ⟨by linarith only [m], by linarith only [u]⟩)
  · refine ⟨fun _ => ?_, fun k => absurd k (by norm_num at u ⊢; linarith only [u])⟩
    exact t_good tcmp2 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
      simp only [LP.z, tP1]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [u]⟩)
  · refine ⟨fun _ => ?_, fun k => absurd k (by norm_num at u ⊢; linarith only [u])⟩
    exact t_good tcmp3 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
      simp only [LP.z, tP2]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [u]⟩)
  · refine ⟨fun m => ?_, fun m => ?_⟩
    · exact t_good tcmp4 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
        simp only [LP.z, tP3]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [m]⟩)
    · exact t_good tcmp5 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
        simp only [LP.z, tP3]; push_cast; exact abs_le.2 ⟨by linarith only [m], by linarith only [u]⟩)
  · refine ⟨fun k => absurd k (by norm_num at l ⊢; linarith only [l]), fun _ => ?_⟩
    exact t_good tcmp6 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
      simp only [LP.z, tP4]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [u]⟩)
  · refine ⟨fun k => absurd k (by norm_num at l ⊢; linarith only [l]), fun _ => ?_⟩
    exact t_good tcmp7 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
      simp only [LP.z, tP5]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [u]⟩)
  · refine ⟨fun k => absurd k (by norm_num at l ⊢; linarith only [l]), fun _ => ?_⟩
    exact t_good tcmp8 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
      simp only [LP.z, tP6]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [u]⟩)
  · refine ⟨fun k => absurd k (by norm_num at l ⊢; linarith only [l]), fun _ => ?_⟩
    rcases le_total y 99 with m | m
    · exact t_good tcmp9 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
        simp only [LP.z, tP7]; push_cast; exact abs_le.2 ⟨by linarith only [l], by linarith only [m]⟩)
    · exact t_good tcmp10 hP (by decide) (by decide) ha ha1 hx hxy hy h (by
        simp only [LP.z, tP7]; push_cast; exact abs_le.2 ⟨by linarith only [m], by linarith only [hy]⟩)

end Mathri.Special.GammaIncInv
