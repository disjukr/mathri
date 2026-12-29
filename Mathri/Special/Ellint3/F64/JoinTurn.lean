/-
`2j`, the number of quarter turns of `φ`, as a pair (`turn_ok`), for `Mathri.Special.Ellint3.F64.JoinOk`.
-/
module

public import Mathri.Special.Ellint3.F64.Join
public import Mathri.Special.F64.Wp
import Mathri.Special.Ellint3.F64.JoinSum
import Mathri.Special.F64.WpMul
import Mathri.Special.F64.RootScale
import Mathri.Special.F64.EllMain
import Mathri.Special.CompEllint3.F64.Num
import Mathri.F64.TwoSum
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Real.PiBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.CompEllint3.F64 (scale_sgn)
open Mathri.Special.RootFaithful (onGrid_scale_down)

set_option exponentiation.threshold 2000

variable {ν m r σ c : ℝ} {j : ℕ} {e : ℤ} {k n x xs sg : Binary64} {z q : Pair}

theorem p2oPi_wp : Wp 2 (9 / 8) 1 p2oPi (2 / Real.pi) := by
  have h := of_decodes (w := 0x3fe45f306dc9c883) (q := 0x145f306dc9c883 / 2 ^ 53) (by decide +kernel)
  have l := of_decodes (w := 0xbc86b01ec5417056) (q := -(0x16b01ec5417056 / 2 ^ 107)) (by decide +kernel)
  have p1 := piLo270_lt
  have p2 := lt_piHi270
  have p0 := Real.pi_pos
  unfold piLo270 at p1
  unfold piHi270 at p2
  push_cast at p1 p2
  have a := abs_of_pos (by positivity : 0 < 2 / Real.pi)
  have lo : 1 / 2 ≤ 2 / Real.pi := by rw [le_div_iff₀ p0]; linarith only [Real.pi_le_four]
  have hi : 2 / Real.pi ≤ 1 := by rw [div_le_iff₀ p0]; linarith only [Real.pi_gt_three]
  refine ⟨h.1, l.1, .inr (by rw [a]; norm_num at lo ⊢; exact lo), by rw [a]; norm_num at hi ⊢; linarith only [hi], ?_, ?_⟩
  · show |val (d64 _)| ≤ _
    rw [l.2, a]; push_cast; rw [abs_neg, abs_of_pos (by positivity)]; norm_num at lo ⊢; linarith only [lo]
  · show |val (d64 _) + val (d64 _) - _| ≤ _
    rw [l.2, h.2, a, show ((0x145f306dc9c883 / 2 ^ 53 : ℚ) : ℝ) + ((-(0x16b01ec5417056 / 2 ^ 107) : ℚ) : ℝ) - 2 / Real.pi =
      ((0x145f306dc9c883 / 2 ^ 53 - 0x16b01ec5417056 / 2 ^ 107) * Real.pi - 2) / Real.pi by push_cast; field_simp; ring, abs_div, abs_of_pos p0, div_le_iff₀ p0,
      show (2 : ℝ) / 2 ^ 100 * (2 / Real.pi) * Real.pi = 4 / 2 ^ 100 by field_simp; norm_num, abs_le]
    norm_num at p1 p2 ⊢
    constructor <;> linarith only [p1, p2]

/-- The reduced argument and its scale. -/
structure Arg (x xs sg : Binary64) (z : Pair) (r σ : ℝ) (j : ℕ) (e : ℤ) : Prop where
  fx : Fin64 x
  eq : val x = j * Real.pi + σ * r
  hσ : σ = 1 ∨ σ = -1
  h0 : j = 0 → σ = 1
  r0 : 0 < r
  r1 : r ≤ Real.pi / 2
  c0 : 0 < Real.cos r
  z1 : Fin64 z.1
  z2 : Fin64 z.2
  zn : |val z.1 + val z.2 - σ * r| ≤ 1 / 2 ^ 68 * r + 1 / 2 ^ 125
  zl : |val z.2| ≤ 1 / 2 ^ 51 * r
  fs : Fin64 sg
  vs : val sg = σ
  ft : Fin64 xs
  vt : val xs = 2 ^ e
  e0 : -600 ≤ e
  e1 : e ≤ 0
  lo : 1 / 2 ^ 210 ≤ val x * 2 ^ e
  hi : val x * 2 ^ e ≤ 2 ^ 424

/-- **`2j`.** -/
theorem turn_ok (b : Bool) (h : Arg x xs sg z r σ j e) (j1 : 1 ≤ j) :
    Wp (2 ^ 31 + 2 ^ 16) (9 / 8) 426 (turnP b x xs z) (2 * j * 2 ^ e) ∧ 1 / 2 ^ 213 ≤ 2 * j * (2 : ℝ) ^ e ∧ 2 * j * (2 : ℝ) ^ e ≤ 2 ^ 425 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have E1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h.e1
  have r0 := h.r0
  have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have Jp := mul_le_mul_of_nonneg_right J Real.pi_pos.le
  have R : r ≤ j * Real.pi / 2 := by linarith only [h.r1, Jp]
  have sr : |σ * r| = r := by rcases h.hσ with s | s <;> rw [s] <;> simp [abs_of_pos r0]
  have sr' := abs_le.1 sr.le
  have x0 : j * Real.pi / 2 ≤ val x := by linarith only [h.eq, sr'.1, R]
  have x1 : val x ≤ 3 / 2 * (j * Real.pi) := by linarith only [h.eq, sr'.2, R]
  have M1 := mul_le_mul_of_nonneg_right x0 E0.le
  have M2 := mul_le_mul_of_nonneg_right x1 E0.le
  have xp : 0 < val x := by linarith only [x0, Jp, p3]
  -- the parts
  have g : OnGrid (val x * 2 ^ e) := onGrid_scale_down (k := 0) (onGrid_val h.fx) (by rw [zpow_zero, abs_of_pos xp]; linarith only [x0, Jp, p3]) (by have := h.e0; omega)
  obtain ⟨f1, v1⟩ := scale_sgn h.fx h.ft (.inl rfl) (by rw [h.vt, one_mul]) g (by
    rw [abs_of_pos (mul_pos xp E0)]; exact h.hi.trans (by norm_num))
  rw [one_mul] at v1
  have hz1 : |val z.1| ≤ r + 1 / 2 ^ 40 * r + 1 / 2 ^ 125 := by
    have := abs_add_le (val z.1 + val z.2 - σ * r) (σ * r - val z.2)
    rw [show val z.1 + val z.2 - σ * r + (σ * r - val z.2) = val z.1 by ring] at this
    have t := abs_sub (σ * r) (val z.2)
    rw [sr] at t
    linarith only [this, t, h.zn, h.zl, r0]
  have r2 : r ≤ 2 := by linarith only [h.r1, p4]
  have big : (8 : ℝ) ≤ 2 ^ 890 := by norm_num
  obtain ⟨g1, w1⟩ := scl_near h.z1 (by linarith only [hz1, r2, big]) h.ft (.inl rfl) (by rw [h.vt, one_mul]) h.e0 h.e1
  obtain ⟨g2, w2⟩ := scl_near h.z2 (by linarith only [h.zl, r2, big]) h.ft (.inl rfl) (by rw [h.vt, one_mul]) h.e0 h.e1
  rw [one_mul] at w1 w2
  obtain ⟨fo, vo⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at vo
  have a1 := abs_sub_abs_le_abs_sub (val (xs * z.1)) (val z.1 * 2 ^ e)
  have a2 := abs_sub_abs_le_abs_sub (val (xs * z.2)) (val z.2 * 2 ^ e)
  rw [abs_mul, abs_of_pos E0] at a1 a2
  have m1 := mul_le_mul_of_nonneg_right hz1 E0.le
  have m2 := mul_le_mul_of_nonneg_right h.zl E0.le
  have m3 := mul_le_mul_of_nonneg_right R E0.le
  have m4 := mul_le_mul_of_nonneg_right (h.r1.trans (by linarith only [p4]) : r ≤ 2) E0.le
  have m5 := mul_le_mul_of_nonneg_right (by linarith only [Jp, p3] : 3 ≤ j * Real.pi) E0.le
  obtain ⟨MM, hM⟩ : ∃ MM, MM = j * Real.pi * 2 ^ e := ⟨_, rfl⟩
  have lo := h.lo
  have hi := h.hi
  obtain ⟨F1, F2, er, ln⟩ := add_abs (p := (x * xs, d64 0)) (q := (-(xs * z.1), -(xs * z.2))) (M := MM) f1 fo (neg_fin g1) (neg_fin g2)
    (by rw [hM]; linarith only [lo, M2, E0, (by norm_num : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 * (1 / 2 ^ 210))])
    (by show |val (x * xs)| ≤ _; rw [v1, abs_of_pos (mul_pos xp E0), hM]; linarith only [M2, m5, E0])
    (by show |val (-(xs * z.1))| ≤ _; rw [val_neg g1, abs_neg, hM]; linarith only [a1, w1, m1, m3, m5, E0])
    (by show |val (d64 0)| ≤ _; rw [show val (d64 0) = 0 from vo, abs_zero, hM]; positivity)
    (by show |val (-(xs * z.2))| ≤ _; rw [val_neg g2, abs_neg, hM]; linarith only [a2, w2, m2, m3, m5, E0])
    (by show |val (x * xs)| ≤ _; rw [v1, abs_of_pos (mul_pos xp E0)]; exact hi.trans (by norm_num))
    (by show |val (-(xs * z.1))| ≤ _; rw [val_neg g1, abs_neg]; linarith only [a1, w1, m1, m4, E0, E1, big])
    (by show |val (d64 0)| ≤ _; rw [show val (d64 0) = 0 from vo, abs_zero]; positivity)
    (by show |val (-(xs * z.2))| ≤ _; rw [val_neg g2, abs_neg]; linarith only [a2, w2, m2, m4, E0, E1, big])
  change |_ - (val (x * xs) + val (d64 0) + (val (-(xs * z.1)) + val (-(xs * z.2))))| ≤ _ at er
  rw [v1, show val (d64 0) = 0 from vo, val_neg g1, val_neg g2, add_zero] at er
  have MM0 : 0 < MM := by rw [hM]; linarith only [m5, E0]
  have aM := abs_of_pos MM0
  have zn := mul_le_mul_of_nonneg_right h.zn E0.le
  rw [← abs_of_pos E0, ← abs_mul, abs_of_pos E0] at zn
  replace m3 : r * 2 ^ e ≤ 1 / 2 * MM := by rw [hM]; linarith only [m3]
  replace M1 : 1 / 2 * MM ≤ val x * 2 ^ e := by rw [hM]; linarith only [M1]
  replace M2 : val x * 2 ^ e ≤ 3 / 2 * MM := by rw [hM]; linarith only [M2]
  replace m5 : 3 * 2 ^ e ≤ MM := by rw [hM]; exact m5
  have W : Wp (2 ^ 31 + 2 ^ 12) (2 ^ 4) 425 (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))) MM := by
    refine ⟨F1, F2, .inr ?_, ?_, ?_, ?_⟩
    · rw [aM]; linarith only [M2, lo, MM0, (by norm_num : (1 : ℝ) / 2 ^ 425 ≤ 1 / 2 * (1 / 2 ^ 210))]
    · rw [aM]; linarith only [M1, hi, MM0, (by norm_num : (2 : ℝ) ^ 425 = 2 * 2 ^ 424)]
    · rw [aM]; exact ln.trans (le_of_eq (by norm_num))
    · rw [aM]
      have eM : MM = val x * 2 ^ e - σ * r * 2 ^ e := by rw [hM, h.eq]; ring
      have := abs_add_le (val (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))).1 + val (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))).2 -
        (val x * 2 ^ e + (-val (xs * z.1) + -val (xs * z.2))))
        (-((val (xs * z.1) - val z.1 * 2 ^ e) + (val (xs * z.2) - val z.2 * 2 ^ e)) + -((val z.1 + val z.2 - σ * r) * 2 ^ e))
      rw [show val (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))).1 + val (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))).2 -
        (val x * 2 ^ e + (-val (xs * z.1) + -val (xs * z.2))) +
        (-((val (xs * z.1) - val z.1 * 2 ^ e) + (val (xs * z.2) - val z.2 * 2 ^ e)) + -((val z.1 + val z.2 - σ * r) * 2 ^ e)) =
        val (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))).1 + val (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))).2 - MM by rw [eM]; ring] at this
      have t1 := abs_add_le (-((val (xs * z.1) - val z.1 * 2 ^ e) + (val (xs * z.2) - val z.2 * 2 ^ e))) (-((val z.1 + val z.2 - σ * r) * 2 ^ e))
      have t2 := abs_add_le (val (xs * z.1) - val z.1 * 2 ^ e) (val (xs * z.2) - val z.2 * 2 ^ e)
      rw [abs_neg, abs_neg] at t1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 69 + 1 / 2 ^ 90 + 1 / 2 ^ 120 ≤ (2 ^ 31 + 2 ^ 12) / 2 ^ 100) MM0.le)
      have t3 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 460 ≤ 1 / 2 ^ 125) E0.le
      linarith only [this, t1, t2, er, w1, w2, zn, m3, m5, t3, E0, MM0]
  have T := W.mul b p2oPi_wp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => absurd t (not_or.2 ⟨MM0.ne', by positivity⟩)
  have eT : MM * (2 / Real.pi) = 2 * j * 2 ^ e := by rw [hM]; field_simp
  rw [eT] at T
  have y0 : 1 / 4 * MM ≤ 2 * j * 2 ^ e := by
    rw [hM]; linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p4 (by positivity : (0 : ℝ) ≤ j)) E0.le, (by positivity : 0 ≤ (j : ℝ) * 2 ^ e)]
  have y1 : 2 * j * 2 ^ e ≤ 2 / 3 * MM := by
    rw [hM]; linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p3.le (by positivity : (0 : ℝ) ≤ j)) E0.le, (by positivity : 0 ≤ (j : ℝ) * 2 ^ e)]
  exact ⟨T.mono (by norm_num) le_rfl (by norm_num), by linarith only [y0, M2, lo, MM0, (by norm_num : (1 : ℝ) / 2 ^ 213 ≤ 1 / 4 * (2 / 3 * (1 / 2 ^ 210)))],
    by linarith only [y1, M1, hi, MM0, (by norm_num : (2 : ℝ) ^ 425 = 2 * 2 ^ 424)]⟩

end Mathri.Special.Ellint3.F64
