/-
The inverse of `Q(a, x)` for `a ≤ 1` above about `x = a + 0.9`, by `y = -log Γ(a, x) = -log(Q/a) - log Γ(a + 1)`: `x` is within `2^-31`
relatively of the polynomial `P.R (4a - 2) y` of the piece `P ∈ tPieces` (`TData.lean`) that `y` is in, for `41/32 ≤ y ≤ 105`
(`t_near`). `tPiece P` is the piece in the form of `RatCmp.lean`. `y` is in this range where `2^-150·a ≤ Q ≤ 0.27·a`, and above its lower end
where `x ≥ a + 0.9`.
-/
module

public import Mathri.Special.GammaIncInv.TData
public import Mathri.Special.GammaIncInv.TReal
public import Mathri.Special.GammaIncInv.RatCmp
import Mathri.Special.GammaIncInv.TCert0
import Mathri.Special.GammaIncInv.TCert1
import Mathri.Special.GammaIncInv.TCert2
import Mathri.Special.GammaIncInv.TCert3
import Mathri.Special.GammaInc.Low
import Mathri.Real.GammaBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

/-! ## The other order of the variables -/

/-- `r(z) + w·p`. -/
def trCons : Row → Poly → Poly
  | [], p => p.map (0 :: ·)
  | a :: r, [] => [a] :: trCons r []
  | a :: r, q :: p => (a :: q) :: trCons r p

/-- `p` with its variables exchanged. -/
def transp : Poly → Poly
  | [] => []
  | r :: p => trCons r (transp p)

theorem ev_trCons (z w : ℝ) : ∀ (r : Row) (p : Poly), ev (trCons r p) z w = rv r z + w * ev p z w
  | [], [] => by simp [trCons, ev, rv]
  | [], q :: p => by
    have h := ev_trCons z w [] p
    simp only [trCons, List.map, ev, rv] at h ⊢
    rw [h]; push_cast; ring
  | a :: r, [] => by simp only [trCons, ev, rv, ev_trCons z w r []]; ring
  | a :: r, q :: p => by simp only [trCons, ev, rv, ev_trCons z w r p]; ring

theorem ev_transp (z w : ℝ) : ∀ p : Poly, ev (transp p) z w = ev p w z
  | [] => rfl
  | r :: p => by rw [transp, ev_trCons, ev_transp z w p, ev]

/-- A piece in the form of `RatCmp.lean`; `s` is `y`. -/
def tPiece (P : LP) : PieceP := ⟨P.tm, P.th, P.q0, 2, 1, 4, P.k, 17, transp P.Q⟩

theorem tPiece_val (P : LP) (w y : ℝ) : ev (tPiece P).Qt (P.z y) w / 2 ^ (tPiece P).k = P.R w y := by
  rw [tPiece, ev_transp, LP.R]

/-! ## The chain -/

private theorem w_le {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : |4 * a - 2| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith only [ha, h1]

private theorem hi7 : tP7.hi = 128 := by rw [LP.hi]; norm_num [tP7]

/-- The slope at the upper end, and the ends that the pieces have. -/
private theorem end7 : 51 * (2 ^ tP7.k * tP7.th) ≤ 100 * (plow (pE (pmap rder tP7.Q)) * tP7.q0) := by decide +kernel

private theorem ok_of {P : LP} {d m e g n p : ℕ} (h : TC.cell P d m e g n p = true) : TC.ok P d m = true := by
  simp only [TC.cell, Bool.and_eq_true] at h; exact h.1.1

private theorem lo_le (P : LP) : P.lo ≤ P.hi := (TC.mid_mem P).1.trans (TC.mid_mem P).2

private theorem top {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) :
    TNear (101 / 100 * (1 / 2 ^ 33)) (Real.exp (-128)) a tP7.hi (tP7.R (4 * a - 2) tP7.hi) := by
  have hw := w_le ha h1
  have m7 : tP7.hi ∈ Icc tP7.lo tP7.hi := right_mem_Icc.2 (lo_le _)
  have k := TNear.top (δ := 101 / 100 * (1 / 2 ^ 33)) (a := a) (y := tP7.hi) (X := tP7.R (4 * a - 2) tP7.hi) (X1 := tP7.R1 (4 * a - 2) tP7.hi)
    ha h1 (by linarith only [TC.R_ge (ok_of tc7) hw m7]) ?_ (by norm_num) ?_
  · rw [hi7] at k ⊢; exact k
  · refine le_trans ?_ (TC.R1_ge (ok_of tc7) hw m7)
    have h : (51 * (2 ^ tP7.k * tP7.th) : ℝ) ≤ 100 * (plow (pE (pmap rder tP7.Q)) * tP7.q0) := by exact_mod_cast end7
    have t0 : (0 : ℝ) < tP7.th := by exact_mod_cast (TC.of_ok (ok_of tc7)).1
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [h]
  · have := TC.psi_le tc7 hw m7
    rw [show (2 + (4 * a - 2)) / 4 = a by ring] at this
    exact this.trans (by norm_num)

private def Good (a : ℝ) (P : LP) : Prop :=
  ∀ y ∈ Icc P.lo P.hi, TNear (101 / 100 * (1 / 2 ^ 33)) (Real.exp (-128)) a y (P.R (4 * a - 2) y) ∧ 3 / 5 ≤ P.R (4 * a - 2) y

private theorem down {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) {P P' : LP} {d m e g n p : ℕ} (h : TC.cell P d m e g n p = true)
    (j : TC.join P P' = true) (H : Good a P') : Good a P := fun y hy =>
  ⟨TC.near h (w_le ha h1) (by ring) ha (by
    obtain ⟨e1, e2⟩ := TC.join_spec j (4 * a - 2)
    rw [e2, e1]; exact (H _ (left_mem_Icc.2 (lo_le _))).1) hy, TC.R_ge (ok_of h) (w_le ha h1) hy⟩

private theorem good_all {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : ∀ P ∈ tPieces, Good a P := by
  have g7 : Good a tP7 := fun y hy => ⟨TC.near tc7 (w_le ha h1) (by ring) ha (top ha h1) hy, TC.R_ge (ok_of tc7) (w_le ha h1) hy⟩
  have g6 := down ha h1 tc6 tj6 g7
  have g5 := down ha h1 tc5 tj5 g6
  have g4 := down ha h1 tc4 tj4 g5
  have g3 := down ha h1 tc3 tj3 g4
  have g2 := down ha h1 tc2 tj2 g3
  have g1 := down ha h1 tc1 tj1 g2
  have g0 := down ha h1 tc0 tj0 g1
  simp only [tPieces, List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption

/-- Every `y` has a piece. -/
theorem t_piece {y : ℝ} (h0 : 41 / 32 ≤ y) (h1 : y ≤ 128) : ∃ P ∈ tPieces, y ∈ Icc P.lo P.hi := by
  have l0 : tP0.lo = 41 / 32 := by rw [LP.lo]; norm_num [tP0]
  have j := fun {P P' : LP} (h : TC.join P P' = true) => (TC.join_spec h 0).1
  rcases le_total y tP0.hi with h | h
  · exact ⟨tP0, by simp [tPieces], by rw [l0]; exact h0, h⟩
  rw [j tj0] at h
  rcases le_total y tP1.hi with h' | h'
  · exact ⟨tP1, by simp [tPieces], h, h'⟩
  rw [j tj1] at h'
  rcases le_total y tP2.hi with h | h
  · exact ⟨tP2, by simp [tPieces], h', h⟩
  rw [j tj2] at h
  rcases le_total y tP3.hi with h' | h'
  · exact ⟨tP3, by simp [tPieces], h, h'⟩
  rw [j tj3] at h'
  rcases le_total y tP4.hi with h | h
  · exact ⟨tP4, by simp [tPieces], h', h⟩
  rw [j tj4] at h
  rcases le_total y tP5.hi with h' | h'
  · exact ⟨tP5, by simp [tPieces], h, h'⟩
  rw [j tj5] at h'
  rcases le_total y tP6.hi with h | h
  · exact ⟨tP6, by simp [tPieces], h', h⟩
  rw [j tj6] at h
  exact ⟨tP7, by simp [tPieces], h, by rw [hi7]; exact h1⟩

private theorem exp23 : Real.exp (-23) ≤ 1 / 2 ^ 33 := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 23
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith only [h]

private theorem gc_near {a y : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hy : y ≤ 105) {P : LP} (hP : P ∈ tPieces) (h : y ∈ Icc P.lo P.hi) :
    |gc a (P.R (4 * a - 2) y) - Real.exp (-y)| ≤ 201 / 100 * (1 / 2 ^ 33) * Real.exp (-y) := by
  have k := (good_all ha h1 P hP y h).1
  have e : Real.exp (-128) ≤ 1 / 2 ^ 33 * Real.exp (-y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exp23 (Real.exp_pos _).le)
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [hy])
  unfold TNear at k
  linarith only [k, e]

/-- **`x` from `y`.** -/
theorem t_near {a x y : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (hxy : gc a x = Real.exp (-y)) (hy : y ≤ 105) {P : LP} (hP : P ∈ tPieces)
    (h : y ∈ Icc P.lo P.hi) : |x - P.R (4 * a - 2) y| ≤ 1 / 2 ^ 31 * x ∧ 59 / 100 ≤ x := by
  have k := gc_near ha h1 hy hP h
  have r := (good_all ha h1 P hP y h).2
  rw [← hxy] at k
  have n := near_of_gc ha h1 hx (by linarith only [r]) (by norm_num) (by norm_num) (by rw [hxy]; exact Real.exp_pos _) k
  rw [abs_sub_comm]
  have hx' : 59 / 100 ≤ x := by
    have := (abs_le.1 n).2
    norm_num at this; linarith only [this, r]
  exact ⟨n.trans (by norm_num; linarith only [hx']), hx'⟩

/-! ## The range -/

/-- `-log Γ(a, x)` for `Q = Q(a, x)`. -/
noncomputable def yT (a Q : ℝ) : ℝ := -Real.log (Q / a) - Real.log (Real.Gamma (a + 1))

theorem gc_yT {a x : ℝ} (ha : 0 < a) (hq : 0 < igammac a x) : gc a x = Real.exp (-yT a (igammac a x)) := gc_eq_exp ha hq

private theorem exp41 : Real.exp (41 / 32) ≤ 100 / 27 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (9 / 64) ≤ 64 / 55 := by
    have := Real.add_one_le_exp (-(9 / 64) : ℝ)
    rw [Real.exp_neg] at this
    rw [show (64 / 55 : ℝ) = (55 / 64)⁻¹ by norm_num, le_inv_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [this]
  have h3 := mul_self_le_mul_self (Real.exp_pos _).le h2
  rw [show (41 / 32 : ℝ) = 1 + (9 / 64 + 9 / 64) by norm_num, Real.exp_add, Real.exp_add]
  have h4 := mul_le_mul h1.le h3 (mul_self_nonneg _) (by norm_num)
  norm_num at h4 ⊢; linarith only [h4]

theorem yT_ge {a Q : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hQ : 0 < Q) (h : Q ≤ 27 / 100 * a) : 41 / 32 ≤ yT a Q := by
  have g := Real.log_nonpos (Real.Gamma_pos_of_pos (by linarith only [ha] : 0 < a + 1)).le (gamma_le_one (by linarith only [ha]) (by linarith only [h1]))
  have k : Real.log (Q / a) ≤ Real.log (100 / 27)⁻¹ := Real.log_le_log (by positivity) (by rw [div_le_iff₀ ha]; norm_num; linarith only [h])
  have k2 := Real.log_le_log (Real.exp_pos _) exp41
  rw [Real.log_exp] at k2
  rw [Real.log_inv] at k
  unfold yT; linarith only [g, k, k2]

theorem yT_le {a Q : ℝ} (ha : 0 < a) (h : a / 2 ^ 150 ≤ Q) : yT a Q ≤ 105 := by
  have g := Real.log_le_log (by norm_num) (Mathri.Real.gamma_ge_half (by linarith only [ha] : 1 ≤ a + 1))
  have k : Real.log (1 / 2 ^ 150) ≤ Real.log (Q / a) := Real.log_le_log (by positivity) (by
    rw [le_div_iff₀ ha]; linarith only [h])
  rw [one_div, Real.log_inv, Real.log_pow] at k
  rw [one_div, Real.log_inv] at g
  have := Real.log_two_lt_d9
  push_cast at k
  unfold yT; linarith only [g, k, this]

private theorem first_low : 0 ≤ rlow (rE (radd [139 * 2 ^ tP0.k, 25 * 2 ^ tP0.k] (rsc (-100) (pat (-2) tP0.Q)))) := by decide +kernel

/-- `y ≥ 41/32` in terms of `x`. -/
theorem y_ge_of_x {a x y : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : a + 9 / 10 ≤ x) (hxy : gc a x = Real.exp (-y)) : 41 / 32 ≤ y := by
  by_contra hy
  have l0 : tP0.lo = 41 / 32 := by rw [LP.lo]; norm_num [tP0]
  have m0 : (41 / 32 : ℝ) ∈ Icc tP0.lo tP0.hi := l0 ▸ left_mem_Icc.2 (lo_le tP0)
  have P0 : tP0 ∈ tPieces := by simp [tPieces]
  have k := (abs_le.1 (gc_near ha h1 (by norm_num) P0 m0)).2
  have r := (good_all ha h1 tP0 P0 _ m0).2
  have z0 : tP0.z (41 / 32) = ((-2 : Int) : ℝ) := by rw [LP.z]; norm_num [tP0]
  have f := (Int.cast_le (R := ℝ)).2 first_low |>.trans (rlow_le (w_le ha h1) _)
  rw [rv_radd, rv_rsc, rv_pat] at f
  simp only [rv] at f
  push_cast at f z0
  have X0 : tP0.R (4 * a - 2) (41 / 32) ≤ a + 89 / 100 := by
    rw [LP.R, z0, div_le_iff₀ (by positivity)]
    linarith only [f]
  have g := gc_exp_anti ha h1 (by linarith only [r]) (by linarith only [X0, hx] : tP0.R (4 * a - 2) (41 / 32) ≤ x)
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - tP0.R (4 * a - 2) (41 / 32))) (Real.exp_pos (-y)).le
  have e2 := mul_le_mul_of_nonneg_left (by linarith only [X0, hx] : 101 / 100 ≤ x - tP0.R (4 * a - 2) (41 / 32) + 1) (Real.exp_pos (-y)).le
  have e3 : Real.exp (-(41 / 32)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith only [hy])
  rw [hxy] at g
  norm_num at k
  linarith only [k, g, e, e2, e3, Real.exp_pos (-y)]

/-- `x` moves at most as much as `y`. -/
theorem x_sub_le {a x x' y y' : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (hx' : 0 < x') (h : gc a x = Real.exp (-y)) (h' : gc a x' = Real.exp (-y')) :
    |x - x'| ≤ |y - y'| := by
  have key : ∀ {x x' y y' : ℝ}, 0 < x → gc a x = Real.exp (-y) → gc a x' = Real.exp (-y') → x ≤ x' → x' - x ≤ y' - y := fun hx h h' l => by
    have g := gc_exp_anti ha h1 hx l
    rw [h, h', ← Real.exp_add] at g
    have := Real.exp_le_exp.1 g
    linarith only [this]
  rcases le_total x x' with l | l
  · rw [abs_sub_comm x, abs_sub_comm y, abs_of_nonneg (by linarith only [l])]; exact (key hx h h' l).trans (le_abs_self _)
  · rw [abs_of_nonneg (by linarith only [l])]; exact (key hx' h' h l).trans (le_abs_self _)

/-- **`x` from `Q`**: the statement for the program, `y` of `Q` and `a`. -/
theorem t_near_Q {a x : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (h : a / 2 ^ 150 ≤ igammac a x) (h' : igammac a x ≤ 27 / 100 * a) :
    ∃ P ∈ tPieces, yT a (igammac a x) ∈ Icc P.lo P.hi ∧ 59 / 100 ≤ x ∧ |x - P.R (4 * a - 2) (yT a (igammac a x))| ≤ 1 / 2 ^ 31 * x := by
  have q0 : 0 < igammac a x := lt_of_lt_of_le (by positivity) h
  have y1 := yT_le ha h
  obtain ⟨P, hP, hy⟩ := t_piece (yT_ge ha h1 q0 h') (by linarith only [y1])
  have k := t_near ha h1 hx (gc_yT ha q0) y1 hP hy
  exact ⟨P, hP, hy, k.2, k.1⟩

end Mathri.Special.GammaIncInv
