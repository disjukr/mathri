/-
What the part for `a, b ≥ 8` starts from (`LowIn`), and the sizes where its exponent is at most 1250 (`LowIn.sizes`): `D` is far from the bound at
which the program cuts it (`lo_size`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowE
import Mathri.F64.EndsX
import Mathri.F64.Ovf
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The numbers of `low`: the parameters `a`, `c`, them times `s`, `x`, `1 - x`, `D = (a + c)x - a`, `D·s` and `(a + c)s`. -/
structure LowIn (a c as cs : Binary64) (x y d ds r : Pair) (s X D D0 D1 : ℝ) : Prop where
  fa : Fin64 a
  fc : Fin64 c
  fas : Fin64 as
  fcs : Fin64 cs
  vas : val as = val a * s
  vcs : val cs = val c * s
  s0 : 1 / 2 ^ 400 ≤ s
  s1 : s ≤ 1
  a0 : 8 ≤ val a
  c0 : 8 ≤ val c
  a1 : val a * s ≤ 2 ^ 624
  c1 : val c * s ≤ 2 ^ 624
  x0 : 0 < X
  x1 : X < 1
  hx : Dw 0 x X
  nx : Nm x
  hy : Dw 0 y (1 - X)
  ny : Nm y
  hr : Dw 0 r ((val a + val c) * s)
  nr : Nm r
  hD : D = (val a + val c) * X - val a
  hd : Dw 0 d D0
  e0 : |D0 - D| ≤ 1 / 2 ^ 90 * |D| + 1 / 2 ^ 107
  neg : val d.1 ≤ 0
  hds : Dw 0 ds D1
  nds : |val ds.2| ≤ |val ds.1| / 2 ^ 53 + 1 / 2 ^ 900
  e1 : |D1 - D * s| ≤ (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s + 1 / 2 ^ 1000

theorem val_le_1024 {a : Binary64} (f : Fin64 a) : val a ≤ 2 ^ 1024 := ((le_abs_self _).trans (abs_val_le_max f)).trans max_lt_two_1024.le

theorem lo_size {a U : ℝ} (a0 : 8 ≤ a) (a1 : a ≤ 2 ^ 1024) (h1 : -1 < U) (h : a * (U - Real.log (1 + U)) ≤ 1250) :
    (1 / 17 ≤ |U| → a ≤ 2 ^ 40) ∧ |a * U| ≤ 2 ^ 520 ∧ 1 / 2 ^ 399 ≤ 1 + U ∧ (|U| ≤ 4 / 5 → |U| ≤ √(a * (U - Real.log (1 + U)))) := by
  have ap : 0 < a := by linarith only [a0]
  have u0 := abs_nonneg U
  have big : 1 / 17 ≤ |U| → a * |U| ≤ 45000 := fun hU => by
    have := mul_le_mul_of_nonneg_left (psi_big h1 hU).1 ap.le
    linarith only [this, h]
  have small : |U| ≤ 4 / 5 → 5 / 18 * U ^ 2 ≤ U - Real.log (1 + U) := fun hU => by
    obtain ⟨-, l1, l2⟩ := psi_lo h1
    have q := sq_nonneg U
    rcases le_total U 0 with c | c
    · linarith only [l1 c, q]
    · refine le_trans ?_ (l2 c)
      rw [le_div_iff₀ (by linarith only [c])]
      have := mul_le_mul_of_nonneg_left (show 2 * (1 + U) ≤ 18 / 5 by linarith only [(abs_le.1 hU).2]) (show 0 ≤ 5 / 18 * U ^ 2 by positivity)
      linarith only [this]
  refine ⟨fun hU => ?_, ?_, ?_, fun hU => ?_⟩
  · have := mul_le_mul_of_nonneg_left hU ap.le
    norm_num; linarith only [this, big hU]
  · rw [abs_mul, abs_of_pos ap]
    rcases le_total (1 / 17) |U| with hU | hU
    · exact (big hU).trans (by norm_num)
    · have m := mul_le_mul_of_nonneg_left (small (by linarith only [hU])) ap.le
      have m2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ a * |U| ^ 2 by positivity)
      refine abs_le_of_sq_le_sq' (a := a * |U|) (b := 2 ^ 520) ?_ (by positivity) |>.2
      rw [sq_abs] at m2
      have e : (a * |U|) ^ 2 = a * U ^ 2 * a := by rw [mul_pow, sq_abs]; ring
      rw [e]
      have m3 := mul_le_mul_of_nonneg_right (show a * U ^ 2 ≤ 4500 by linarith only [m, h]) (show (0 : ℝ) ≤ 2 ^ 1024 by positivity)
      exact (m2.trans m3).trans (by norm_num)
  · by_contra! hc
    have p : 0 < 1 + U := by linarith only [h1]
    have l := Real.log_le_log p hc.le
    rw [one_div, Real.log_inv, Real.log_pow] at l
    have l2 := Real.log_two_gt_d9
    have q := mul_le_mul_of_nonneg_left (show 200 ≤ U - Real.log (1 + U) by push_cast at l; linarith only [l, l2, h1]) ap.le
    linarith only [q, h, a0]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have m := mul_le_mul_of_nonneg_left (small hU) ap.le
    have := mul_le_mul_of_nonneg_right a0 (sq_nonneg U)
    linarith only [m, this, sq_nonneg U]

variable {a c as cs : Binary64} {x y d ds r o : Pair} {s X D D0 D1 : ℝ}

/-- The exponent. -/
noncomputable def lPhi (a c D : ℝ) : ℝ := a * (D / a - Real.log (1 + D / a)) + c * (-D / c - Real.log (1 + -D / c))

theorem LowIn.pos (h : LowIn a c as cs x y d ds r s X D D0 D1) : D ≤ 1 / 2 ^ 106 ∧ -val a < D ∧ D < val c := by
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  have q1 := mul_pos (add_pos ap cp) h.x0
  have q2 := mul_pos (add_pos ap cp) (sub_pos.2 h.x1)
  refine ⟨?_, by rw [h.hD]; linarith only [q1], by rw [h.hD]; linarith only [q2]⟩
  have e := h.hd.err
  rw [zero_div, zero_mul] at e
  have e' : val d.1 + val d.2 = D0 := by have := abs_nonpos_iff.1 e; linarith only [this]
  have sh := (abs_le.1 h.hd.sh).2
  rw [abs_of_nonpos h.neg] at sh
  have n : D0 ≤ 0 := by rw [← e']; norm_num at sh; linarith only [sh, h.neg]
  have q := (abs_le.1 h.e0).1
  by_contra! c
  have D0' : 0 < D := lt_trans (by positivity) c
  rw [abs_of_pos D0'] at q
  norm_num at q c; linarith only [q, c, n]

theorem LowIn.sizes (h : LowIn a c as cs x y d ds r s X D D0 D1) (hΦ : lPhi (val a) (val c) D ≤ 1250) :
    |D| ≤ 2 ^ 520 ∧ 1 / 2 ^ 399 ≤ 1 + D / val a ∧ 1 + D / val a ≤ 2 ∧ -(1 / 2) ≤ -D / val c ∧ (1 / 17 ≤ |D / val a| → val a ≤ 2 ^ 40) ∧
      (1 / 17 ≤ |(-D / val c)| → val c ≤ 2 ^ 40) ∧ 0 ≤ val a * (D / val a - Real.log (1 + D / val a)) ∧
      0 ≤ val c * (-D / val c - Real.log (1 + -D / val c)) ∧ (|D / val a| ≤ 4 / 5 → |D / val a| ≤ √(lPhi (val a) (val c) D)) ∧
      (|(-D / val c)| ≤ 4 / 5 → |(-D / val c)| ≤ √(lPhi (val a) (val c) D)) := by
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  obtain ⟨p1, p2, p3⟩ := h.pos
  have u1 : -1 < D / val a := by rw [lt_div_iff₀ ap]; linarith only [p2]
  have v1 : -(1 / 2) ≤ -D / val c := by rw [le_div_iff₀ cp]; norm_num at p1; linarith only [p1, h.c0]
  have u2 : D / val a ≤ 1 := by rw [div_le_one ap]; norm_num at p1; linarith only [p1, h.a0]
  have q1 := mul_nonneg ap.le (psi_lo u1).1
  have q2 := mul_nonneg cp.le (psi_lo (U := -D / val c) (by linarith only [v1])).1
  have l1 : val a * (D / val a - Real.log (1 + D / val a)) ≤ lPhi (val a) (val c) D := by unfold lPhi; linarith only [q2]
  have l2 : val c * (-D / val c - Real.log (1 + -D / val c)) ≤ lPhi (val a) (val c) D := by unfold lPhi; linarith only [q1]
  obtain ⟨g1, g2, g3, g4⟩ := lo_size h.a0 (val_le_1024 h.fa) u1 (l1.trans hΦ)
  obtain ⟨k1, -, -, k4⟩ := lo_size h.c0 (val_le_1024 h.fc) (by linarith only [v1]) (l2.trans hΦ)
  rw [mul_div_cancel₀ _ ap.ne'] at g2
  exact ⟨g2, g3, by linarith only [u2], v1, g1, k1, q1, q2, fun t => (g4 t).trans (Real.sqrt_le_sqrt l1), fun t => (k4 t).trans (Real.sqrt_le_sqrt l2)⟩

end Mathri.Special.BetaincReg.F64
