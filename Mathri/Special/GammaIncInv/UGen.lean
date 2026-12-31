/-
A row of path U at a normal quantile `z'` near the true `z`: its function at `z'/√a` is near the one at `z/√a` (`URow.move`), and what a comparison
of `UCmp.lean` gives there.
-/
module

public import Mathri.Special.GammaIncInv.UStep
public import Mathri.Special.GammaIncInv.UCmp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Set

/-- `z'` near `z`. -/
def ZN (z z' : ℝ) : Prop := |z' - z| ≤ 101 / 100 / 2 ^ 32 * (1 + |z|)

theorem u_cmp {F : RatP} {I : AI} {P : UP} {g : ℕ} {z1 : Int} {e1 : ℕ} {c : Cut} (hc : F.cmpAt (uPiece I P) g z1 e1 c = true) (h1 : 0 < P.th) (h3 : 0 < P.q0)
    {w t : ℝ} (hw : |w| ≤ 2) (hr : |2 ^ e1 * P.z t - z1| ≤ 2) : F.Good g t ((I.am + I.ah * w) / I.q1) (P.R w t) := by
  have g := RatP.of_cmpAt hc hw hr
  have e0 : ((z1 : ℝ) + (2 ^ e1 * P.z t - z1)) / 2 ^ e1 = P.z t := by field_simp; ring
  rw [e0] at g
  have e2 : ((uPiece I P).tm + (uPiece I P).th * P.z t : ℝ) / (uPiece I P).q0 = t := by
    simp only [uPiece]; push_cast; exact (UP.t_eq h1 h3 t).symm
  have e3 : ((uPiece I P).am + (uPiece I P).ah * w : ℝ) / (uPiece I P).q1 = (I.am + I.ah * w) / I.q1 := by simp only [uPiece]; push_cast; ring
  have e4 : ev (uPiece I P).Qt (P.z t) w / 2 ^ (uPiece I P).k = P.R w t := by rw [uPiece, ev_transp, UP.R]
  rwa [e2, e3, e4] at g

/-- On the whole piece. -/
theorem u_cmp0 {F : RatP} {I : AI} {P : UP} {g : ℕ} {c : Cut} (hc : F.cmpAt (uPiece I P) g (0) 0 c = true) (h1 : 0 < P.th) (h3 : 0 < P.q0)
    {w t : ℝ} (hw : |w| ≤ 2) (ht : t ∈ Icc P.lo P.hi) : F.Good g t ((I.am + I.ah * w) / I.q1) (P.R w t) :=
  u_cmp hc h1 h3 hw (by have := UP.abs_z h1 h3 ht; simpa using this)

/-- `f(z'/√a)` and `f(z/√a)`. -/
theorem URow.move {r : URow} (h : r.ok = true) {sn sd cn cd : ℕ} (hd : 0 < sd) (hc : 0 < cd) (c9 : (cn : ℝ) / cd ≤ 9) {a w z z' : ℝ} (a0 : 0 < a)
    (hw : |w| ≤ 2) (hs : 1 / √a ≤ sn / sd) (hz : ZN z z')
    (hl : ∀ S ∈ r.P :: r.Ps, S.lip sn sd cn cd = true ∨ (S.hi < z / √a ∧ S.hi < z' / √a))
    (p0 : r.P.lo ≤ z / √a) (p1 : z / √a ≤ endOf r.P r.Ps) (q0 : r.P.lo ≤ z' / √a) (q1 : z' / √a ≤ endOf r.P r.Ps) :
    0 < r.f w (z' / √a) ∧ |r.f w (z / √a) - r.f w (z' / √a)| ≤ 102 / 100 / 2 ^ 32 * (cn / cd) * r.f w (z' / √a) := by
  have s0 : 0 < √a := Real.sqrt_pos.2 a0
  set η := z / √a with hη
  set t := z' / √a with ht
  set s : ℝ := sn / sd
  have cc : (0 : ℝ) ≤ cn / cd := by positivity
  have i0 : 0 < 1 / √a := by positivity
  have m0 : 0 < s + |η| := by have := abs_nonneg η; linarith only [hs, i0, this]
  have e1 : |t - η| ≤ 101 / 100 / 2 ^ 32 * (s + |η|) := by
    have e : t - η = (z' - z) / √a := by rw [ht, hη]; ring
    have e' : (1 + |z|) / √a = 1 / √a + |η| := by rw [hη, abs_div, abs_of_pos s0]; ring
    rw [e, abs_div, abs_of_pos s0]
    have k : |z' - z| / √a ≤ 101 / 100 / 2 ^ 32 * (1 + |z|) / √a := div_le_div_of_nonneg_right hz s0.le
    rw [mul_div_assoc, e'] at k
    linarith only [k, hs]
  set M := (s + |η|) * (1 - 1 / 2 ^ 30) with hM
  have M0 : 0 < M := by rw [hM]; exact mul_pos m0 (by norm_num)
  have near : ∀ u, |u - η| ≤ |t - η| → M ≤ s + |u| := fun u hu => by
    have := abs_sub_abs_le_abs_sub η u
    rw [abs_sub_comm] at this
    rw [hM]; linarith only [this, hu, e1, m0]
  have β : ∀ d, 0 ≤ d → d ≤ |t - η| → Real.exp (cn / cd / M * d) ≤ 1 + 1015 / 1000 / 2 ^ 32 * (cn / cd) := fun d d0 hd => by
    have k1 : cn / cd / M * d ≤ 1012 / 1000 / 2 ^ 32 * (cn / cd) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ M0]
      have := mul_le_mul_of_nonneg_left (hd.trans e1) cc
      have k : 0 ≤ (cn / cd : ℝ) * (s + |η|) := mul_nonneg cc m0.le
      rw [hM]; linarith only [this, k]
    have k0 : 0 ≤ cn / cd / M * d := by positivity
    have k2 : cn / cd / M * d ≤ 1 / 2 ^ 28 := by linarith only [k1, c9]
    have k3 := Real.abs_exp_sub_one_sub_id_le (x := cn / cd / M * d) (by rw [abs_of_nonneg k0]; linarith only [k2])
    have k4 : (cn / cd / M * d) ^ 2 ≤ 1 / 2 ^ 28 * (cn / cd / M * d) := by rw [pow_two]; exact mul_le_mul_of_nonneg_right k2 k0
    linarith only [(abs_le.1 k3).2, k4, k1, k0]
  have big : (1015 / 1000 / 2 ^ 32 * (cn / cd) : ℝ) ≤ 1 / 2 ^ 28 := by linarith only [c9]
  rcases le_total η t with o | o
  · obtain ⟨g1, g2, g3⟩ := r.step h hd hc hw (m := M) (fun S m => (hl S m).imp id And.left) p0 o q1 M0
      (fun u hu => near u (by rw [abs_of_nonneg (by linarith only [hu.1]), abs_of_nonneg (by linarith only [o])]; linarith only [hu.2]))
    have k := mul_le_mul_of_nonneg_left (β (t - η) (by linarith only [o]) (le_abs_self _)) g1.le
    refine ⟨g1.trans_le g2, ?_⟩
    have k5 := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℝ) ≤ cn / cd)
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, k, k5, mul_nonneg cc g1.le]
  · obtain ⟨g1, g2, g3⟩ := r.step h hd hc hw (m := M) (fun S m => (hl S m).imp id And.right) q0 o p1 M0
      (fun u hu => near u (by rw [abs_of_nonpos (by linarith only [hu.2]), abs_of_nonpos (by linarith only [o])]; linarith only [hu.1]))
    have k := mul_le_mul_of_nonneg_left (β (η - t) (by linarith only [o]) (by rw [abs_sub_comm]; exact le_abs_self _)) g1.le
    refine ⟨g1, ?_⟩
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, k, mul_nonneg cc g1.le]

/-- What a rational of path U gives. -/
def UGood (F : RatP) (t i : ℝ) (X : ℝ → Prop) : Prop :=
  1 / 2 ^ 14 ≤ F.den (F.argx t) (F.argv i) ∧ 0 < F.num (F.argx t) (F.argv i) ∧ X (F.num (F.argx t) (F.argv i) / F.den (F.argx t) (F.argv i))

/-- `x` near `a·f(η)`, `f(η)` near `f(t)`, `N/D` near `f(t)`. -/
theorem up_comb {F : RatP} {a x t i f f' : ℝ} (a0 : 0 < a) (x0 : 0 < x) (h1 : |x - a * f| ≤ 3 / 2 ^ 32 * x) (h2 : |f - f'| ≤ 102 / 100 / 2 ^ 32 * 9 * f')
    (h3 : F.Good 40 t i f') : UGood F t i fun R => |x - a * R| ≤ 53 / 2 ^ 32 * (a * R) := by
  obtain ⟨g1, g2, g3⟩ := h3
  unfold UGood
  set R := F.num (F.argx t) (F.argv i) / F.den (F.argx t) (F.argv i) with hR
  have D0 : 0 < F.den (F.argx t) (F.argv i) := lt_of_lt_of_le (by positivity) g1
  push_cast at g3
  obtain ⟨g4, g5⟩ := abs_le.1 g3
  have r0 : 0 < R := by linarith only [g4, g2]
  refine ⟨g1, ?_, ?_⟩
  · have : F.num (F.argx t) (F.argv i) = R * F.den (F.argx t) (F.argv i) := by rw [hR, div_mul_cancel₀ _ D0.ne']
    rw [this]; exact mul_pos r0 D0
  have k1 : |f - R| ≤ 495 / 10 / 2 ^ 32 * R := by
    obtain ⟨h4, h5⟩ := abs_le.1 h2
    rw [abs_le]; constructor <;> linarith only [h4, h5, g4, g5, g2]
  obtain ⟨k2, k3⟩ := abs_le.1 k1
  obtain ⟨k4, k5⟩ := abs_le.1 h1
  have m2 := mul_le_mul_of_nonneg_left k2 a0.le
  have m3 := mul_le_mul_of_nonneg_left k3 a0.le
  have ar := mul_pos a0 r0
  show |x - a * R| ≤ 53 / 2 ^ 32 * (a * R)
  rw [abs_le]; constructor <;> linarith only [k4, k5, m2, m3, ar, x0]

/-- The same for the fourth power. -/
theorem un_comb {F : RatP} {a x t i f f' : ℝ} (a0 : 0 < a) (x0 : 0 < x) (h1 : |x - a * f ^ 4| ≤ 3 / 2 ^ 32 * x)
    (h2 : |f - f'| ≤ 102 / 100 / 2 ^ 32 * (43 / 8) * f') (h3 : F.Good 6 t i f') : UGood F t i fun R => |x - a * R ^ 4| ≤ 499 / 10 / 2 ^ 32 * (a * R ^ 4) := by
  obtain ⟨g1, g2, g3⟩ := h3
  unfold UGood
  set R := F.num (F.argx t) (F.argv i) / F.den (F.argx t) (F.argv i) with hR
  have D0 : 0 < F.den (F.argx t) (F.argv i) := lt_of_lt_of_le (by positivity) g1
  push_cast at g3
  obtain ⟨g4, g5⟩ := abs_le.1 g3
  have r0 : 0 < R := by linarith only [g4, g2]
  refine ⟨g1, ?_, ?_⟩
  · have : F.num (F.argx t) (F.argv i) = R * F.den (F.argx t) (F.argv i) := by rw [hR, div_mul_cancel₀ _ D0.ne']
    rw [this]; exact mul_pos r0 D0
  have k1 : |f - R| ≤ 1149 / 100 / 2 ^ 32 * R := by
    obtain ⟨h4, h5⟩ := abs_le.1 h2
    rw [abs_le]; constructor <;> linarith only [h4, h5, g4, g5, g2]
  -- `f = R(1 + u)`
  obtain ⟨u, hu, eu⟩ : ∃ u, |u| ≤ 1149 / 100 / 2 ^ 32 ∧ f = R * (1 + u) :=
    ⟨(f - R) / R, by rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]; exact k1, by field_simp; ring⟩
  have k2 : |f ^ 4 - R ^ 4| ≤ 4598 / 100 / 2 ^ 32 * R ^ 4 := by
    have e : f ^ 4 - R ^ 4 = (u * (4 + u * (6 + u * (4 + u)))) * R ^ 4 := by rw [eu]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < R ^ 4)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have u1 : |u| ≤ 1 / 2 ^ 28 := hu.trans (by norm_num)
    have a1 := abs_add_le 4 u
    have a2 := abs_add_le 6 (u * (4 + u))
    have a3 := abs_add_le 4 (u * (6 + u * (4 + u)))
    rw [abs_mul] at a2 a3 ⊢
    norm_num at a1 a2 a3
    have a4 : |u| * |4 + u| ≤ 1 / 2 ^ 28 * 5 := mul_le_mul u1 (by linarith only [a1, u1]) (abs_nonneg _) (by positivity)
    have a5 : |u| * |6 + u * (4 + u)| ≤ 1 / 2 ^ 28 * 7 := mul_le_mul u1 (by linarith only [a2, a4]) (abs_nonneg _) (by positivity)
    have a6 := mul_le_mul hu (show |4 + u * (6 + u * (4 + u))| ≤ 4 + 1 / 2 ^ 25 by linarith only [a3, a5]) (abs_nonneg _) (by positivity)
    linarith only [a6]
  obtain ⟨k3, k6⟩ := abs_le.1 k2
  obtain ⟨k4, k5⟩ := abs_le.1 h1
  have m2 := mul_le_mul_of_nonneg_left k3 a0.le
  have m3 := mul_le_mul_of_nonneg_left k6 a0.le
  have ar := mul_pos a0 (by positivity : 0 < R ^ 4)
  show |x - a * R ^ 4| ≤ 499 / 10 / 2 ^ 32 * (a * R ^ 4)
  rw [abs_le]; constructor <;> linarith only [k4, k5, m2, m3, ar, x0]

end Mathri.Special.GammaIncInv
