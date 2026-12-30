/-
The low side where no test of `lowX` fires (`LowPre.inn`): the numbers meet `LowIn`, and the exponent `loE` is right to `2^-66`, so that the last test,
`1200 < E`, holds only where the exponent is above 1190, and it is at most 1250 otherwise (`loE_test`).
-/
module

public import Mathri.Special.BetaincReg.F64.Low0
public import Mathri.Special.BetaincReg.F64.LowIn
import Mathri.Special.BetaincReg.F64.ScaleP
import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {a c e f1 : Binary64} {x y d E : Pair} {s X D : ℝ} {m : ℕ}

private theorem sq_near {l D A C : ℝ} (l0 : 0 ≤ l) (A2 : 0 ≤ A) (C0 : 0 ≤ C) (h1 : |D| ≤ (1 + 1 / 2 ^ 40) * l + 1 / 2 ^ 40) (h2 : l ≤ (1 + 1 / 2 ^ 40) * |D| + 1 / 2 ^ 40)
    (h : l ^ 2 ≤ 2601 * min A (C + l) + 1) : D ^ 2 ≤ 2602 * min A (C + |D|) + 2 := by
  have D0 := abs_nonneg D
  have k : min A (C + l) ≤ (1 + 1 / 2 ^ 40) * min A (C + |D|) + 1 / 2 ^ 40 := by
    have A0 : 0 ≤ min A (C + l) := le_min A2 (add_nonneg C0 l0)
    have A1 := A0.trans (min_le_left _ _)
    rcases le_total A (C + |D|) with g | g
    · rw [min_eq_left g]; refine (min_le_left _ _).trans ?_; norm_num; linarith only [A1]
    · rw [min_eq_right g]; refine (min_le_right _ _).trans ?_; norm_num at h2 ⊢; linarith only [h2, C0, D0]
  have q : D ^ 2 ≤ (1 + 1 / 2 ^ 30) * l ^ 2 + 1 / 2 ^ 30 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ D0 h1 2).trans ?_
    have := sq_nonneg (l - 1)
    norm_num; nlinarith only [this, l0]
  generalize min A (C + l) = M at *
  generalize min A (C + |D|) = N at *
  norm_num at q k ⊢; linarith only [q, k, h, sq_nonneg l]

/-- **Past the tests.** -/
theorem LowPre.inn (b : Bool) (h : LowPre a c e f1 x y d s X D m)
    (t : (lx1 (a * e) (c * e) d.1 (pSc d e).1 || lx2 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)).1 (a * e * f1)) = false) :
    (∃ D0 D1, LowIn a c (a * e) (c * e) x y d (pSc d e) (t2s (a * e) (c * e)) s X D D0 D1) ∧ Nm d ∧
      D ^ 2 ≤ 2602 * min (val a) (val c + |D|) + 2 ∧
      Dw 0 (lowXs x f1) (X * 2 ^ m) ∧ Dw 3 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)) ((val a + val c) * s * (X * 2 ^ m)) ∧
      Da (1 / 2 ^ 66 * lPhi (val a) (val c) D + 1 / 2 ^ 101 * (|D / val a| + |(-D / val c)|) + 5 / 2 ^ 201)
        (loE b d (pSc d e) a (a * e) c (c * e) (loO b (t2s (a * e) (c * e)) (lowXs x f1) (a * e * f1))) (lPhi (val a) (val c) D) := by
  obtain ⟨k1, k2, k3, hT, nT, T0⟩ := (h.tests b).2 t
  obtain ⟨s0, s1, a1, c1, r0, r1, m2⟩ := h.sz
  obtain ⟨⟨fas, vas⟩, ⟨fcs, vcs⟩, ⟨ff, vf⟩⟩ := h.as
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) h.xl
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have P1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have P2 : (2 : ℝ) ^ m ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) m2
  obtain ⟨D0, hd, nd, e0⟩ : ∃ D0, Dw 0 d D0 ∧ Nm d ∧ |D0 - D| ≤ 1 / 2 ^ 100 * |D| + 1 / 2 ^ 108 := h.hd.resolve_right k1
  have L0 : 0 ≤ -val d.1 := by linarith only [h.neg]
  have aL : |val d.1| = -val d.1 := abs_of_nonpos h.neg
  have lb : |val d.1| ≤ 2 ^ 1000 := by
    rw [aL]; exact h.l1.trans ((mul_le_mul_of_nonneg_left P2 (by positivity)).trans (by norm_num))
  -- the scaled `D`
  obtain ⟨g1, g2⟩ := Da.down hd nd h.fe (by rw [h.ve, h.hs]) lb
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = val (pSc d e).1 + val (pSc d e).2 := ⟨_, rfl⟩
  have se := g1.self
  rw [← hD1] at se
  have M0 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
  have ed : |D1 - D0 * s| ≤ 1 / 2 ^ 1000 := by
    have q := g1.err
    rw [← hD1, zero_div, zero_mul, zero_div, zero_add] at q
    rwa [h.hs, mul_one_div]
  have e1 : |D1 - D * s| ≤ (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s + 1 / 2 ^ 1000 := by
    have q := mul_le_mul_of_nonneg_right e0 sp.le
    rw [← abs_of_pos sp, ← abs_mul, abs_of_pos sp, sub_mul] at q
    have := (abs_add_le _ _).trans (add_le_add ed q)
    rw [sub_add_sub_cancel] at this
    linarith only [this]
  have nds : |val (pSc d e).2| ≤ |val (pSc d e).1| / 2 ^ 53 + 1 / 2 ^ 900 := by
    rcases le_total (1 / 2 ^ 900) (|val d.1| / 2 ^ (2 * m)) with q | q
    · have := g2 q
      exact le_trans this (le_add_of_nonneg_right (by positivity))
    · -- both are tiny
      have b2 : |val d.2 * val e| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 900) := by
        have n' : |val d.2| ≤ |val d.1| / 2 ^ 53 := nd
        rw [h.ve, abs_mul, abs_of_pos sp]
        refine (mul_le_mul_of_nonneg_right n' sp.le).trans ?_
        rw [h.hs]
        have := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
        refine le_trans (le_of_eq ?_) this
        ring
      obtain ⟨-, -, er⟩ := op_mul hd.fl h.fe (b2.trans (by norm_num))
      have t := abs_add_le (val (d.2 * e) - val d.2 * val e) (val d.2 * val e)
      rw [sub_add_cancel] at t
      have w : |val (d.2 * e)| ≤ 1 / 2 ^ 900 := by
        refine t.trans ((add_le_add (er.trans (add_le_add_left (mul_le_mul_of_nonneg_left b2 (by positivity)) _)) b2).trans (by norm_num))
      exact le_trans w (le_add_of_nonneg_left (by positivity))
  have In : LowIn a c (a * e) (c * e) x y d (pSc d e) (t2s (a * e) (c * e)) s X D D0 D1 :=
    { fa := h.fa, fc := h.fc, fas := fas, fcs := fcs, vas := vas, vcs := vcs, s0 := s0, s1 := s1, a0 := h.a0, c0 := h.c0, a1 := a1, c1 := c1, x0 := x0
      x1 := h.x1, hx := h.hx, nx := h.nx, hy := h.hy, ny := h.ny, hr := h.rs.1, nr := h.rs.2, hD := h.hD, hd := hd
      e0 := e0.trans (by have := abs_nonneg D; norm_num; linarith only [this]), neg := h.neg, hds := se, nds := nds, e1 := e1 }
  obtain ⟨p1, p2, p3⟩ := In.pos
  -- `|D|` and `-d`
  have sq : D ^ 2 ≤ 2602 * min (val a) (val c + |D|) + 2 := by
    have q := hd.err
    rw [zero_div, zero_mul] at q
    have n' : |val d.2| ≤ |val d.1| / 2 ^ 53 := nd
    have w := (abs_add_le (val d.1 + val d.2 - D0) (D0 - D)).trans (add_le_add q e0)
    rw [sub_add_sub_cancel] at w
    have w2 : |val d.1 - D| ≤ 0 + (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) + -val d.1 / 2 ^ 53 := by
      have := (abs_add_le (val d.1 + val d.2 - D) (-val d.2)).trans (add_le_add w ((abs_neg _).trans_le n'))
      rwa [aL, show val d.1 + val d.2 - D + -val d.2 = val d.1 - D by ring] at this
    have t1 := abs_sub_abs_le_abs_sub (val d.1) D
    have t2 := abs_sub_abs_le_abs_sub D (val d.1)
    rw [abs_sub_comm] at t2
    rw [aL] at t1 t2
    have D0' := abs_nonneg D
    refine sq_near L0 ap.le cp.le ?_ ?_ k2 <;> norm_num at w2 ⊢ <;> linarith only [t1, t2, w2, L0, D0']
  refine ⟨⟨D0, D1, In⟩, nd, sq, hT, h.rxp b hT T0 ((mul_le_mul h.x1.le P2 P0.le (by norm_num)).trans (by norm_num)), ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := lx_sizes h.a0 (val_le_1024 h.fa) h.c0 p1 sq (le_trans (by norm_num) k3)
  have U : 1 + D / val a = (val a + val c) * X / val a := by rw [h.hD]; field_simp; ring
  have as0 : 8 / 2 ^ 400 ≤ val a * s := (by norm_num : (8 : ℝ) / 2 ^ 400 ≤ 8 * (1 / 2 ^ 400)).trans (mul_le_mul h.a0 s0 (by positivity) ap.le)
  have as1 : 0 < val a * s := mul_pos ap sp
  have u2 : D / val a ≤ 1 := by rw [div_le_one ap]; norm_num at p1; linarith only [p1, h.a0]
  have v1 : -(1 / 2) ≤ -D / val c := by rw [le_div_iff₀ cp]; norm_num at p1; linarith only [p1, h.c0]
  have ho := loO_spec b (U := D / val a) h.rs.1 hT ff (le_trans (by norm_num) r0) r1 T0 ((mul_le_mul h.x1.le P2 P0.le (by norm_num)).trans (by norm_num))
    (by rw [vf]; exact le_trans (by norm_num) (as0.trans (le_mul_of_one_le_right as1.le P1)))
    (by rw [vf]; exact (mul_le_mul a1 P2 P0.le (by positivity)).trans (by norm_num))
    (by rw [U, vf]; field_simp) (le_trans (by norm_num) k3) (by linarith only [u2, (by norm_num : (2 : ℝ) ≤ 2 ^ 601)])
  exact loE_spec b hd se h.fa h.fc fas fcs vas vcs s0 s1 h.a0 h.c0 a1 c1 In.e0 e1 (g1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rfl rfl ho.1 ho.2 (le_trans (by norm_num) k3) v1 g2 g3 g4 g5

/-- The last test. -/
theorem loE_test {a c D : ℝ} (a0 : 8 ≤ a) (c0 : 8 ≤ c) (d0 : -a < D) (d1 : D ≤ 1 / 2 ^ 106)
    (h : Da (1 / 2 ^ 66 * lPhi a c D + 1 / 2 ^ 101 * (|D / a| + |(-D / c)|) + 5 / 2 ^ 201) E (lPhi a c D)) :
    0 ≤ lPhi a c D ∧ (1200 < val E.1 → 1190 ≤ lPhi a c D) ∧ (val E.1 ≤ 1200 → lPhi a c D ≤ 1250) := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have u1 : -1 < D / a := by rw [lt_div_iff₀ ap]; linarith only [d0]
  have u2 : D / a ≤ 1 := by rw [div_le_one ap]; norm_num at d1; linarith only [d1, a0]
  have v1 : -(1 / 2) ≤ -D / c := by rw [le_div_iff₀ cp]; norm_num at d1; linarith only [d1, c0]
  have q1 := mul_nonneg ap.le (psi_lo u1).1
  obtain ⟨w1, -, w3⟩ := psi_lo (U := -D / c) (by linarith only [v1])
  have q2 := mul_nonneg cp.le w1
  have V : |(-D / c)| ≤ lPhi a c D + 2 := by
    rcases le_total (-D / c) 2 with g | g
    · rw [abs_le]; unfold lPhi; constructor <;> linarith only [g, v1, q1, q2]
    · rw [abs_of_nonneg (by linarith only [g])]
      have w := w3 (by linarith only [g])
      have z : -D / c / 8 ≤ (-D / c) ^ 2 / (2 * (1 + -D / c)) := by
        rw [le_div_iff₀ (by linarith only [g])]; nlinarith only [g]
      have := mul_le_mul_of_nonneg_right c0 w1
      unfold lPhi; linarith only [w, z, this, q1]
  have U : |D / a| ≤ 1 := abs_le.2 ⟨u1.le, u2⟩
  have P0 : 0 ≤ lPhi a c D := by unfold lPhi; linarith only [q1, q2]
  have e := h.err
  have sh := h.sh
  generalize lPhi a c D = Φ at *
  have b1 : |val E.1 + val E.2 - Φ| ≤ 1 / 2 ^ 60 * Φ + 1 / 2 ^ 60 := by
    refine e.trans ?_
    norm_num; linarith only [U, V, P0]
  have b := abs_le.1 b1
  have s := abs_le.1 sh
  refine ⟨P0, fun t => ?_, fun t => ?_⟩
  · rw [abs_of_pos (by linarith only [t])] at s
    norm_num at s b ⊢; linarith only [s.1, b.2, t]
  · rcases le_total 0 (val E.1) with g | g
    · rw [abs_of_nonneg g] at s
      norm_num at s b ⊢; linarith only [s.2, b.1, t]
    · rw [abs_of_nonpos g] at s
      norm_num at s b ⊢; linarith only [s.2, b.1, g]

end Mathri.Special.BetaincReg.F64
