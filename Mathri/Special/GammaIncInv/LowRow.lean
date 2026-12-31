/-
Path L on one interval of `a`: the program's rational `N/D` gives `x = (a+1)·t·N/D` within `57/2^32` relatively (`Row.Cov`), one piece after
another (`cov_first`, `Cov.next`).
-/
module

public import Mathri.Special.GammaIncInv.LowChain
public import Mathri.Special.GammaIncInv.RatCmp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

namespace LP

/-- The piece for the comparison; rows of `m` entries. -/
def piece (I : AI) (m : ℕ) (P : LP) : PieceP :=
  ⟨P.tm, P.th, P.q0, I.am, I.ah, I.q1, P.k, P.Q.length, subst m ⟨1, 0, 1⟩ ⟨1, 0, 1⟩ P.Q⟩

variable {I : AI} {F : RatP} {P P' : LP} {d m : ℕ} {c : Cut}

/-- The program's rational on `t ≤ T`. -/
def Cov (I : AI) (F : RatP) (T : ℝ) : Prop := ∀ a w t p x : ℝ, 0 < a → |w| ≤ 2 → a = (I.am + I.ah * w) / I.q1 → 0 < t → t ≤ T →
  |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t) → 0 < x → igamma a x = p →
  1 / 2 ^ 14 ≤ F.den (F.argx t) (F.argv a) ∧ 0 < F.num (F.argx t) (F.argv a) ∧
  |x - (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))| ≤
    57 / 2 ^ 32 * ((a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)))

theorem cov_piece (H : P.Holds I d) (h : P.ok I d m = true) (he : P.err I d 29 = true) (hc : F.cmp (P.piece I m) 48 c = true) {a w t p x : ℝ}
    (ha : 0 < a) (hw : |w| ≤ 2) (ea : a = (I.am + I.ah * w) / I.q1) (t0 : 0 < t) (ht : t ∈ Icc P.lo P.hi)
    (hpt : |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t)) (hx : 0 < x) (hp : igamma a x = p) :
    1 / 2 ^ 14 ≤ F.den (F.argx t) (F.argv a) ∧ 0 < F.num (F.argx t) (F.argv a) ∧
    |x - (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))| ≤
      57 / 2 ^ 32 * ((a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))) := by
  have k := H.inv h he (by norm_num) ha hw ea t0 ht hpt hx hp
  have hl : P.Q.all (fun r => decide (r.length ≤ m)) = true := by
    simp only [ok, Bool.and_eq_true] at h; exact h.1.2.1.2
  obtain ⟨h1, -, h3, -⟩ := of_ok h
  have hz := abs_z h1 h3 ht
  have g := RatP.of_cmp hc hw hz
  have th0 : (0 : ℝ) < P.th := by exact_mod_cast h1
  have q00 : (0 : ℝ) < P.q0 := by exact_mod_cast h3
  have e1 : ((P.piece I m).tm + (P.piece I m).th * P.z t : ℝ) / (P.piece I m).q0 = t := by
    simp only [piece, z]; push_cast; field_simp; ring
  have e2 : ((P.piece I m).am + (P.piece I m).ah * w : ℝ) / (P.piece I m).q1 = a := by rw [ea]; simp only [piece]; push_cast; rfl
  have e3 : ev (P.piece I m).Qt (P.z t) w / 2 ^ (P.piece I m).k = P.R w t := by
    have := ev_subst (J := m) (X := ⟨1, 0, 1⟩) (V := ⟨1, 0, 1⟩) (by simp) (by simp) (P.z t) w P.Q hl
    simp only [piece, this, Aff.at, R]; simp
  rw [e1, e2, e3] at g
  obtain ⟨g1, g2, g3⟩ := g
  have D0 : 0 < F.den (F.argx t) (F.argv a) := lt_of_lt_of_le (by positivity) g1
  set r := F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) with hr
  obtain ⟨g4, g5⟩ := abs_le.1 g3
  push_cast at g4 g5
  have r0 : 0 < r := by linarith only [g4, g2]
  refine ⟨g1, ?_, ?_⟩
  · have : F.num (F.argx t) (F.argv a) = r * F.den (F.argx t) (F.argv a) := by rw [hr, div_mul_cancel₀ _ D0.ne']
    rw [this]; exact mul_pos r0 D0
  · have C0 : 0 < (a + 1) * t := by positivity
    set C := (a + 1) * t
    have b1 := abs_sub_le x (C * P.R w t) (C * r)
    have b2 : |C * P.R w t - C * r| ≤ 48 / 2 ^ 32 * (C * P.R w t) := by
      rw [← mul_sub, abs_mul, abs_of_pos C0, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left g3 C0.le
      push_cast at this; linarith only [this]
    have b3 : C * P.R w t * (1 - 48 / 2 ^ 32) ≤ C * r := by
      have := mul_le_mul_of_nonneg_left g4 C0.le
      linarith only [this]
    linarith only [b1, b2, b3, k, mul_pos C0 r0]

theorem Cov.of_first (H : P.Holds I d) (h0 : P.lo = 0) (h : P.ok I d m = true) (he : P.err I d 29 = true) (hc : F.cmp (P.piece I m) 48 c = true) :
    Cov I F P.hi := fun _ _ _ _ _ ha hw ea t0 ht hpt hx hp => cov_piece H h he hc ha hw ea t0 ⟨h0 ▸ t0.le, ht⟩ hpt hx hp

theorem Cov.next (C : Cov I F P'.hi) (hj : P'.hi = P.lo) (H : P.Holds I d) (h : P.ok I d m = true) (he : P.err I d 29 = true)
    (hc : F.cmp (P.piece I m) 48 c = true) : Cov I F P.hi := fun a w t p x ha hw ea t0 ht hpt hx hp => by
  rcases le_total t P'.hi with k | k
  · exact C a w t p x ha hw ea t0 k hpt hx hp
  · exact cov_piece H h he hc ha hw ea t0 ⟨hj ▸ k, ht⟩ hpt hx hp

/-- What a piece passes to the next one. -/
def Upto (I : AI) (F : RatP) (d : ℕ) (P : LP) : Prop := (0 < P.th ∧ 0 < P.q0) ∧ P.Holds I d ∧ Cov I F P.hi

theorem upto_first (hf : P.first = true) (h : P.ok I d m = true) (he : P.err I d 29 = true) (hc : F.cmp (P.piece I m) 48 c = true) : Upto I F d P := by
  obtain ⟨h1, -, h3, -⟩ := of_ok h
  have H := holds_first h he hf
  exact ⟨⟨h1, h3⟩, H, Cov.of_first H (near_first hf h3 h1 one_pos 0 0).1 h he hc⟩

theorem Upto.next {j : ℕ} (U : Upto I F d P') (hj : join P' P j = true) (h : P.ok I d m = true) (he : P.err I d 29 = true)
    (hc : F.cmp (P.piece I m) 48 c = true) : Upto I F d P := by
  obtain ⟨h1, h2, h3, -⟩ := of_ok h
  have H := U.2.1.next U.1 h he hj
  exact ⟨⟨h1, h3⟩, H, U.2.2.next (near_join hj U.1.2 U.1.1 h3 h1 h2 0).1 H h he hc⟩

end LP

end Mathri.Special.GammaIncInv
