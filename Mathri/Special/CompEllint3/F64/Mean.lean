/-
Halves and means of pairs, for the steps of `Mathri.Special.CompEllint3.F64.Step`.
-/
module

public import Mathri.Special.CompEllint3.F64.Step
public import Mathri.Special.F64.WpMul
public import Mathri.Special.F64.WpDiv
public import Mathri.Special.Real.CelGap
import Mathri.F64.TwoSum
import Mathri.Special.F64.NearU
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {k l κ X Y : ℝ} {n : ℕ} {p q : Pair}

/-- Half of a pair. -/
theorem wp_half (h : Wp k l n p X) (X0 : X ≠ 0) (hk : k ≤ 2 ^ 39) (hl : l ≤ 2 ^ 9) (hn : n ≤ 60) :
    Wp (k + 2 ^ 5) (l + 1 / 2 ^ 10) (n + 1) (pHalf p) (X / 2) := by
  obtain ⟨-, x1, x2⟩ := h.nz X0
  obtain ⟨s1, s2⟩ := h.head_size (hk.trans (by norm_num)) (hl.trans (by norm_num))
  obtain ⟨fh, vh⟩ := dq_half_ok
  have w := wp_two hn
  have X1 : 1 / 2 ^ 60 ≤ |X| := w.1.trans x1
  have X2 : |X| ≤ 2 ^ 60 := x2.trans w.2
  have A0 : 0 < |X| := abs_pos.2 X0
  obtain ⟨f1, v1⟩ := half_exact h.fh (by
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]
    linarith only [s2, X1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 60)), A0]) (by linarith only [s1, X2, A0, (by norm_num : (2 : ℝ) * 2 ^ 60 ≤ 2 ^ 64)])
  have ln := h.ln.trans (mul_le_mul_of_nonneg_right (wp_cap (hl.trans (by norm_num))) A0.le)
  have e0 : val p.2 * (1 / 2) = val p.2 / 2 := by ring
  have b2 : |val p.2 / 2| = |val p.2| / 2 := by rw [abs_div, abs_two]
  obtain ⟨f2, -, e2⟩ := op_mul h.fl fh (by
    rw [vh, e0, b2]; linarith only [ln, X2, A0, (by norm_num : (2 : ℝ) ^ 60 ≤ 2 ^ 1000)])
  rw [vh, e0, b2] at e2
  have aX : |X / 2| = |X| / 2 := by rw [abs_div, abs_two]
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * |X| := by
    linarith only [X1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 60))]
  refine ⟨f1, f2, .inr ?_, ?_, ?_, ?_⟩
  · rw [aX, pow_succ, show (1 : ℝ) / (2 ^ n * 2) = 1 / 2 ^ n / 2 by field_simp]; linarith only [x1]
  · rw [aX, pow_succ]; linarith only [x2, A0, abs_nonneg X]
  · change |val (p.2 * _)| ≤ _
    have := abs_sub_abs_le_abs_sub (val (p.2 * d64 0x3fe0000000000000)) (val p.2 / 2)
    rw [b2] at this
    have r : (l + 1 / 2 ^ 10) / 2 ^ 53 * |X / 2| = l / 2 ^ 53 * |X| / 2 + 1 / 2 ^ 64 * |X| := by rw [aX]; ring
    rw [r]; linarith only [this, e2, h.ln, ln, t, A0]
  · change |val (p.1 * _) + val (p.2 * _) - _| ≤ _
    rw [v1, show val p.1 / 2 + val (p.2 * d64 0x3fe0000000000000) - X / 2 =
      (val p.1 + val p.2 - X) / 2 + (val (p.2 * d64 0x3fe0000000000000) - val p.2 / 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have r : (k + 2 ^ 5) / 2 ^ 100 * |X / 2| = k / 2 ^ 100 * |X| / 2 + 1 / 2 ^ 96 * |X| := by rw [aX]; ring
    rw [r]; linarith only [h.err, e2, ln, t, A0]

/-- The mean of two positive pairs. -/
theorem wp_mean (hp : Wp k l n p X) (hq : Wp k l n q Y) (X0 : 0 < X) (Y0 : 0 < Y) (hk : k ≤ 2 ^ 38) (hl : l ≤ 2 ^ 9) (l0 : 0 ≤ l) (hn : n ≤ 59) :
    Wp (k + 2 ^ 8) (5 / 4) (n + 2) (gMeanA p q) ((X + Y) / 2) :=
  (wp_half (hp.ad2 hq (mul_pos X0 Y0).le (hk.trans (by norm_num)) hl l0 (by omega)) (add_pos X0 Y0).ne'
    (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by omega)).mono (by norm_num; linarith only []) (by norm_num) le_rfl

/-- A Fast2Sum with a low part that need not be small. -/
theorem wp_wide {u v : Binary64} (fu : Fin64 u) (fv : Fin64 v) {k X : ℝ} {n : ℕ} (X0 : 0 < X) (lo : 1 / 2 ^ n ≤ X) (hi : X ≤ 2 ^ n) (hn : n ≤ 800)
    (hv : |val v| ≤ 1 / 8 * X) (h : |val u + val v - X| ≤ k / 2 ^ 100 * X) (hk : k ≤ 2 ^ 47) : Wp k (9 / 8) n (pF2 u v) X := by
  have k' : k / 2 ^ 100 * X ≤ 1 / 2 ^ 53 * X := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; exact hk) X0.le
  have a := abs_le.1 (h.trans k')
  have c := abs_le.1 hv
  have u0 : 0 < val u := by linarith only [a.1, c.2, X0]
  have big : X ≤ 2 ^ 800 := hi.trans (pow_le_pow_right₀ (by norm_num) hn)
  have z' : (1 : ℝ) / 2 ^ 800 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) lo
  obtain ⟨f1, f2, e, t⟩ := wp_f2s fu fv (by rw [abs_of_pos u0]; linarith only [a.2, c.1, big, X0, (by norm_num : (2 : ℝ) * 2 ^ 800 ≤ 2 ^ 900)])
    (by rw [abs_of_pos u0]; linarith only [hv, a.1, c.2, X0])
  have aX := abs_of_pos X0
  refine ⟨f1, f2, .inr (by rw [aX]; exact lo), by rw [aX]; exact hi, ?_, by rw [e, aX]; exact h⟩
  rw [aX]
  rw [abs_of_pos (by linarith only [a.1, X0] : 0 < val u + val v)] at t
  linarith only [t, a.2, z', X0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 800))]

end Mathri.Special.CompEllint3.F64
