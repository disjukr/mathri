/-
Single operations of doubles on approximations at a scale: `Nd x s X e` says that `x` is within `e·s` of `s·X`. The errors are
those of the scaled values `X`, so that a chain of operations on numbers of any size is one of numerals.
-/
module

public import Mathri.Special.F64.Dq
import Mathri.F64.TwoSum
import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `x` is `s·X` within `e·s`. -/
structure Nd (x : Binary64) (s X e : ℝ) : Prop where
  fin : Fin64 x
  lo : 1 / 2 ^ 200 ≤ s
  hi : s ≤ 2 ^ 200
  err : |val x - s * X| ≤ e * s

variable {x y z : Binary64} {s t w X Y Z A B C ex ey ez e : ℝ}

theorem Nd.s0 (h : Nd x s X e) : 0 < s := lt_of_lt_of_le (by positivity) h.lo

theorem Nd.e0 (h : Nd x s X e) : 0 ≤ e := by
  by_contra c
  have := mul_neg_of_neg_of_pos (not_le.1 c) h.s0
  linarith only [this, h.err, abs_nonneg (val x - s * X)]

/-- The scaled value itself. -/
theorem Nd.get (h : Nd x s X e) : ∃ d, |d| ≤ e ∧ val x = s * (X + d) := by
  have s0 := h.s0
  refine ⟨val x / s - X, ?_, by field_simp; ring⟩
  have : val x / s - X = (val x - s * X) / s := by field_simp
  rw [this, abs_div, abs_of_pos s0, div_le_iff₀ s0]; exact h.err

theorem Nd.mono (h : Nd x s X ex) (he : ex ≤ e) : Nd x s X e := ⟨h.fin, h.lo, h.hi, h.err.trans (mul_le_mul_of_nonneg_right he h.s0.le)⟩

/-- Another value within the bound. -/
theorem Nd.to (h : Nd x s X ex) (he : ex + |X - Y| ≤ e) : Nd x s Y e := by
  refine ⟨h.fin, h.lo, h.hi, ?_⟩
  have s0 := h.s0
  rw [show val x - s * Y = (val x - s * X) + s * (X - Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos s0]
  have := mul_le_mul_of_nonneg_right he s0.le
  linarith only [this, h.err]

/-- What a rounded value `r` gives. -/
private theorem of_rd {r v V a M : ℝ} (s0 : 1 / 2 ^ 200 ≤ s) (hv : |v - s * V| ≤ a * s) (hV : |V| ≤ M)
    (hr : |r - v| ≤ 1 / 2 ^ 53 * |v| + 1 / 2 ^ 1000) (he : a + 1 / 2 ^ 53 * (M + a) + 1 / 2 ^ 200 ≤ e) : |r - s * V| ≤ e * s := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have h1 : |v| ≤ (M + a) * s := by
    have := abs_sub_abs_le_abs_sub v (s * V)
    rw [abs_mul, abs_of_pos sp] at this
    have := mul_le_mul_of_nonneg_left hV sp.le
    linarith only [this, ‹|v| - s * |V| ≤ |v - s * V|›, hv]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * s := by
    linarith only [s0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 200))]
  have := abs_add_le (r - v) (v - s * V)
  rw [sub_add_sub_cancel] at this
  have k := mul_le_mul_of_nonneg_right he sp.le
  linarith only [this, hr, h1, hv, tiny, k]

private theorem fits {v a V M : ℝ} (s0 : 1 / 2 ^ 200 ≤ s) (s1 : s ≤ 2 ^ 200) (hv : |v - s * V| ≤ a * s) (hV : |V| ≤ M) (hM : M + a ≤ 2 ^ 100) :
    |v| ≤ 2 ^ 300 := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have := abs_sub_abs_le_abs_sub v (s * V)
  rw [abs_mul, abs_of_pos sp] at this
  have h1 := mul_le_mul_of_nonneg_left hV sp.le
  have h2 := mul_le_mul_of_nonneg_left hM sp.le
  linarith only [this, h1, h2, hv, s1, (by norm_num : (2 : ℝ) ^ 200 * 2 ^ 100 = 2 ^ 300)]

private theorem big : (2 : ℝ) ^ 300 ≤ 2 ^ 1000 := by norm_num

private theorem prod (hx : Nd x s X ex) (hy : Nd y t Y ey) (hA : |X| ≤ A) (hB : |Y| ≤ B) (hw : s * t = w) :
    |val x * val y - w * (X * Y)| ≤ (A * ey + B * ex + ex * ey) * w := by
  obtain ⟨a, ha, e1⟩ := hx.get
  obtain ⟨b, hb, e2⟩ := hy.get
  have w0 : 0 < w := hw ▸ mul_pos hx.s0 hy.s0
  rw [e1, e2, show s * (X + a) * (t * (Y + b)) - w * (X * Y) = w * (X * b + Y * a + a * b) by rw [← hw]; ring, abs_mul, abs_of_pos w0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ w0.le
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have i1 := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
  have i2 := mul_le_mul hB ha (abs_nonneg _) ((abs_nonneg _).trans hB)
  have i3 := mul_le_mul ha hb (abs_nonneg _) hx.e0
  linarith only [i1, i2, i3]

theorem Nd.mul (hx : Nd x s X ex) (hy : Nd y t Y ey) (hA : |X| ≤ A) (hB : |Y| ≤ B) (hw : s * t = w) (w0 : 1 / 2 ^ 200 ≤ w) (w1 : w ≤ 2 ^ 200)
    (he : (A * ey + B * ex + ex * ey) + 1 / 2 ^ 53 * (A * B + (A * ey + B * ex + ex * ey)) + 1 / 2 ^ 200 ≤ e)
    (h : A * B + (A * ey + B * ex + ex * ey) ≤ 2 ^ 100) : Nd (x * y) w (X * Y) e := by
  have p := prod hx hy hA hB hw
  have hV : |X * Y| ≤ A * B := by rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  obtain ⟨f, -, r⟩ := op_mul hx.fin hy.fin ((fits w0 w1 p hV h).trans big)
  exact ⟨f, w0, w1, of_rd w0 p hV r he⟩

theorem Nd.add (hx : Nd x s X ex) (hy : Nd y s Y ey) (hA : |X + Y| ≤ A)
    (he : (ex + ey) + 1 / 2 ^ 53 * (A + (ex + ey)) + 1 / 2 ^ 200 ≤ e) (h : A + (ex + ey) ≤ 2 ^ 100) : Nd (x + y) s (X + Y) e := by
  have p : |val x + val y - s * (X + Y)| ≤ (ex + ey) * s := by
    rw [show val x + val y - s * (X + Y) = (val x - s * X) + (val y - s * Y) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hx.err, hy.err])
  obtain ⟨f, -, r⟩ := op_add hx.fin hy.fin ((fits hx.lo hx.hi p hA h).trans big)
  exact ⟨f, hx.lo, hx.hi, of_rd hx.lo p hA r he⟩

theorem Nd.neg (hx : Nd x s X ex) : Nd (-x) s (-X) ex :=
  ⟨neg_fin hx.fin, hx.lo, hx.hi, by rw [val_neg hx.fin, show -val x - s * -X = -(val x - s * X) by ring, abs_neg]; exact hx.err⟩

theorem Nd.sub (hx : Nd x s X ex) (hy : Nd y s Y ey) (hA : |X - Y| ≤ A)
    (he : (ex + ey) + 1 / 2 ^ 53 * (A + (ex + ey)) + 1 / 2 ^ 200 ≤ e) (h : A + (ex + ey) ≤ 2 ^ 100) : Nd (x - y) s (X - Y) e := by
  have p : |val x - val y - s * (X - Y)| ≤ (ex + ey) * s := by
    rw [show val x - val y - s * (X - Y) = (val x - s * X) - (val y - s * Y) by ring]
    exact (abs_sub _ _).trans (by linarith only [hx.err, hy.err])
  obtain ⟨f, -, r⟩ := op_sub hx.fin hy.fin ((fits hx.lo hx.hi p hA h).trans big)
  exact ⟨f, hx.lo, hx.hi, of_rd hx.lo p hA r he⟩

/-- `x·y + z`, with one rounding or two. -/
theorem Nd.fm (b : Bool) (hx : Nd x s X ex) (hy : Nd y t Y ey) (hz : Nd z w Z ez) (hA : |X| ≤ A) (hB : |Y| ≤ B) (hC : |X * Y + Z| ≤ C) (hw : s * t = w)
    {d : ℝ} (hd : (A * ey + B * ex + ex * ey) + 1 / 2 ^ 53 * (A * B + (A * ey + B * ex + ex * ey)) + 1 / 2 ^ 200 ≤ d)
    (he : (d + ez) + 1 / 2 ^ 53 * (C + (d + ez)) + 1 / 2 ^ 200 ≤ e) (h : A * B + d ≤ 2 ^ 100) (h' : C + (d + ez) ≤ 2 ^ 100) :
    Nd (pFm b x y z) w (X * Y + Z) e := by
  have hV : |X * Y| ≤ A * B := by rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  have AB := (abs_nonneg _).trans hV
  have p := prod hx hy hA hB hw
  have x0 : 0 ≤ A * ey + B * ex + ex * ey := by
    have := (abs_nonneg _).trans p
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.1 c) hz.s0
    linarith only [this, ‹0 ≤ (A * ey + B * ex + ex * ey) * w›]
  cases b
  · have m := hx.mul hy hA hB hw hz.lo hz.hi hd (by linarith only [h, hd, AB, x0, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)])
    exact m.add hz hC he h'
  · have q : |val x * val y + val z - w * (X * Y + Z)| ≤ (d + ez) * w := by
      rw [show val x * val y + val z - w * (X * Y + Z) = (val x * val y - w * (X * Y)) + (val z - w * Z) by ring]
      refine (abs_add_le _ _).trans ?_
      have : A * ey + B * ex + ex * ey ≤ d := by linarith only [hd, AB, x0, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)]
      have := mul_le_mul_of_nonneg_right this hz.s0.le
      linarith only [this, p, hz.err]
    obtain ⟨f, r⟩ := op_fma hx.fin hy.fin hz.fin ((fits hz.lo hz.hi q hC h').trans big)
    exact ⟨f, hz.lo, hz.hi, of_rd hz.lo q hC r he⟩

theorem Nd.div {D Q q : ℝ} (hx : Nd x s X ex) (hy : Nd y t Y ey) (hD : D ≤ Y) (D0 : ey < D) (hQ : |X / Y| ≤ Q) (hw : w * t = s)
    (w0 : 1 / 2 ^ 200 ≤ w) (w1 : w ≤ 2 ^ 200) (hq : ex + Q * ey ≤ q * (D - ey))
    (he : q + 1 / 2 ^ 53 * (Q + q) + 1 / 2 ^ 200 ≤ e) (h : Q + q ≤ 2 ^ 100) : Nd (x / y) w (X / Y) e := by
  obtain ⟨a, ha, e1⟩ := hx.get
  obtain ⟨b, hb, e2⟩ := hy.get
  have b' := abs_le.1 hb
  have t0 := hy.s0
  have wp : 0 < w := lt_of_lt_of_le (by positivity) w0
  have Y0 : 0 < Y := by linarith only [hD, D0, hy.e0]
  have Z0 : 0 < Y + b := by linarith only [hD, D0, b'.1]
  have Dp : 0 < D - ey := by linarith only [D0]
  have q0 : 0 ≤ q := by
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.1 c) Dp
    linarith only [this, hq, hx.e0, mul_nonneg ((abs_nonneg _).trans hQ) hy.e0]
  have p : |val x / val y - w * (X / Y)| ≤ q * w := by
    have : val x / val y - w * (X / Y) = w * ((a - X / Y * b) / (Y + b)) := by
      rw [e1, e2, ← hw]; field_simp; ring
    rw [this, abs_mul, abs_of_pos wp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ wp.le
    rw [abs_div, abs_of_pos Z0, div_le_iff₀ Z0]
    have i1 := mul_le_mul hQ hb (abs_nonneg _) ((abs_nonneg _).trans hQ)
    have i2 := abs_sub a (X / Y * b)
    rw [abs_mul] at i2
    have i3 := mul_le_mul_of_nonneg_left (by linarith only [hD, b'.1] : D - ey ≤ Y + b) q0
    linarith only [i1, i2, i3, hq, ha]
  have y0 : val y ≠ 0 := by rw [e2]; exact (mul_pos t0 Z0).ne'
  obtain ⟨f, r⟩ := op_quo hx.fin hy.fin y0 ((fits w0 w1 p hQ h).trans big)
  exact ⟨f, w0, w1, of_rd w0 p hQ r he⟩

end Mathri.Special.F64
