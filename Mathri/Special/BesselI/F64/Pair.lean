/-
Pairs of doubles in the binary64 modified Bessel functions: `Pr p q Φ ε l` says that `p + q` is within `ε·Φ` of `Φ > 0` and
`|q| ≤ l·Φ`. The product with `X + w`, one double (`Pr.mulX`) or two (`Pr.mulXW`), adds at most `11/2^62` to `ε`; the sum
`p + q`, rounded, is within an ulp (`Pr.sum`).
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.Special.Beta.F64.Ops
public import Mathri.F64.Result
import Mathri.Special.F64.LogCell
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A pair `p + q` for `Φ`, within `ε` relatively, `|q| ≤ l·Φ`. -/
structure Pr (p q : Binary64) (Φ ε l : ℝ) : Prop where
  fp : Fin64 p
  fq : Fin64 q
  err : |val p + val q - Φ| ≤ ε * Φ
  lo : |val q| ≤ l * Φ

variable {p q X w : Binary64} {Φ ε l : ℝ}

/-- `X·(p + q)` as a pair. -/
def pmX (b : Bool) (X p q : Binary64) : Binary64 := ma b X q (mulE b X p (X * p))

/-- `(X + w)·(p + q)` as a pair, `w·q` left out. -/
def pmXW (b : Bool) (X w p q : Binary64) : Binary64 := mulE b X p (X * p) + ma b X q (w * p)

/-- The errors: `Y = x + w` up to `δ`, `A = Y·Φ`; `R + E` is `x·p`, `m1` and `m2` the small products, `t` and `r` the sums. -/
private theorem real {x w p q Y R E m1 m2 t r Φ ε l : ℝ} (hY : 0 < Y) (hΦ : 0 < Φ) (h : |p + q - Φ| ≤ ε * Φ) (hq : |q| ≤ l * Φ)
    (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) (hx : |x + w - Y| ≤ Y / 2 ^ 100) (hw : |w| ≤ Y / 2 ^ 52)
    (hA : 1 / 2 ^ 100 ≤ Y * Φ) (k0 : |R - x * p| ≤ |x * p| / 2 ^ 53 + 1 / 2 ^ 200)
    (k1 : |E - (x * p - R)| ≤ |x * p| / 2 ^ 105 + 1 / 2 ^ 199)
    (k2 : |m1 - x * q| ≤ |x * q| / 2 ^ 53 + 1 / 2 ^ 200) (k3 : |m2 - w * p| ≤ |w * p| / 2 ^ 53 + 1 / 2 ^ 200)
    (k4 : |t - (m1 + m2)| ≤ |m1 + m2| / 2 ^ 53 + 1 / 2 ^ 200) (k5 : |r - (E + t)| ≤ |E + t| / 2 ^ 53 + 1 / 2 ^ 200) :
    |R + r - Y * Φ| ≤ (ε + 11 / 2 ^ 62) * (Y * Φ) ∧ |r| ≤ (l + 1 / 2 ^ 48) * (Y * Φ) := by
  have hA0 : 0 < Y * Φ := mul_pos hY hΦ
  have ux : |x| ≤ (1 + 1 / 2 ^ 51) * Y := by
    have := abs_sub_abs_le_abs_sub x (Y - w)
    rw [show x - (Y - w) = x + w - Y by ring] at this
    have t := abs_sub Y w
    rw [abs_of_pos hY] at t
    norm_num at *; linarith only [this, t, hx, hw, hY]
  have up : |p| ≤ (1 + 1 / 2 ^ 7) * Φ := by
    have := abs_sub_abs_le_abs_sub p (Φ - q)
    rw [show p - (Φ - q) = p + q - Φ by ring] at this
    have t := abs_sub Φ q
    rw [abs_of_pos hΦ] at t
    have a1 := mul_le_mul_of_nonneg_right e0 hΦ.le
    have a2 := mul_le_mul_of_nonneg_right l1 hΦ.le
    norm_num at *; linarith only [this, t, h, hq, hΦ, a1, a2]
  have hq8 : |q| ≤ 1 / 2 ^ 8 * Φ := hq.trans (mul_le_mul_of_nonneg_right l1 hΦ.le)
  have l0 : 0 ≤ l := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hΦ; linarith only [this, hq, abs_nonneg q]
  have P1 : |x * p| ≤ (1 + 1 / 2 ^ 6) * (Y * Φ) := by
    rw [abs_mul]
    refine (mul_le_mul ux up (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 51) * Y * ((1 + 1 / 2 ^ 7) * Φ) = (1 + 1 / 2 ^ 51) * (1 + 1 / 2 ^ 7) * (Y * Φ) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hA0.le
  have P2 : |x * q| ≤ (1 + 1 / 2 ^ 51) * (l * (Y * Φ)) := by
    rw [abs_mul]
    exact (mul_le_mul ux hq (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have P2' : |x * q| ≤ 65 / 64 / 2 ^ 8 * (Y * Φ) := by
    refine P2.trans ?_
    have := mul_le_mul_of_nonneg_right l1 hA0.le
    norm_num at *; linarith only [this, hA0]
  have P3 : |w * p| ≤ 65 / 64 / 2 ^ 52 * (Y * Φ) := by
    rw [abs_mul]
    refine (mul_le_mul hw up (abs_nonneg _) (by positivity)).trans (le_trans (le_of_eq
      (show Y / 2 ^ 52 * ((1 + 1 / 2 ^ 7) * Φ) = (1 + 1 / 2 ^ 7) / 2 ^ 52 * (Y * Φ) by ring)) ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) hA0.le
  have P4 : |w * q| ≤ 1 / 2 ^ 60 * (Y * Φ) := by
    rw [abs_mul]
    refine (mul_le_mul hw hq8 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    norm_num; ring
  have P5 : |(x + w - Y) * (p + q)| ≤ 1 / 2 ^ 90 * (Y * Φ) := by
    have a1 : |p + q| ≤ 2 * Φ := by
      have a := abs_add_le p q
      norm_num at *; linarith only [a, up, hq8, hΦ]
    rw [abs_mul]
    refine (mul_le_mul hx a1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show Y / 2 ^ 100 * (2 * Φ) = 2 / 2 ^ 100 * (Y * Φ) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hA0.le
  have P6 : |Y * (p + q - Φ)| ≤ ε * (Y * Φ) := by
    rw [abs_mul, abs_of_pos hY]
    exact (mul_le_mul_of_nonneg_left h hY.le).trans (le_of_eq (by ring))
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 99 * (Y * Φ) := by
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 99)
    refine le_trans (le_of_eq (by norm_num)) this
  have M : |m1 + m2| ≤ 33 / 32 / 2 ^ 8 * (Y * Φ) := by
    have a1 := abs_add_le m1 m2
    have a2 := abs_le_of_sub k2
    have a3 := abs_le_of_sub k3
    norm_num at *; linarith only [a1, a2, a3, P2', P3, tiny, hA0]
  have HE : |E| ≤ 33 / 32 / 2 ^ 53 * (Y * Φ) := by
    have a1 := abs_le_of_sub k1
    rw [abs_sub_comm] at k0
    norm_num at *; linarith only [a1, k0, P1, tiny, hA0]
  have T : |t| ≤ 17 / 16 / 2 ^ 8 * (Y * Φ) := by
    have a1 := abs_le_of_sub k4
    norm_num at *; linarith only [a1, M, tiny, hA0]
  have S : |E + t| ≤ 9 / 8 / 2 ^ 8 * (Y * Φ) := by
    have a1 := abs_add_le E t
    norm_num at *; linarith only [a1, HE, T, hA0]
  have key : |r - (Y * Φ - R)| ≤ (ε + 11 / 2 ^ 62) * (Y * Φ) := by
    have e : r - (Y * Φ - R) = (r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R)) -
      w * q + (x + w - Y) * (p + q) + Y * (p + q - Φ) := by ring
    rw [e]
    have b1 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R)) -
      w * q + (x + w - Y) * (p + q)) (Y * (p + q - Φ))
    have b2 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R)) -
      w * q) ((x + w - Y) * (p + q))
    have b3 := abs_sub ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R))) (w * q)
    have b4 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p)) (E - (x * p - R))
    have b5 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q)) (m2 - w * p)
    have b6 := abs_add_le ((r - (E + t)) + (t - (m1 + m2))) (m1 - x * q)
    have b7 := abs_add_le (r - (E + t)) (t - (m1 + m2))
    clear k0 HE T e
    norm_num at *
    linarith only [b1, b2, b3, b4, b5, b6, b7, k1, k2, k3, k4, k5, P1, P2', P3, P4, P5, P6, M, S, tiny, hA0]
  refine ⟨by rwa [show R + r - Y * Φ = r - (Y * Φ - R) by ring], ?_⟩
  have c1 := abs_le_of_sub k5
  have c2 := abs_add_le E t
  have c3 := abs_le_of_sub k4
  have c4 := abs_add_le m1 m2
  have c5 := abs_le_of_sub k2
  have c6 := abs_le_of_sub k3
  have c7 := mul_le_mul_of_nonneg_right l1 hA0.le
  have c8 := mul_nonneg l0 hA0.le
  clear key k0 k1 k2 k3 k4 k5
  norm_num at *
  linarith only [c1, c2, c3, c4, c5, c6, c7, c8, HE, M, S, P2, P2', P3, tiny, hA0]

/-- The sizes of the leading part. -/
private theorem size {p q Φ ε l : ℝ} (h : |p + q - Φ| ≤ ε * Φ) (hq : |q| ≤ l * Φ) (h0 : 1 / 2 ^ 20 ≤ Φ) (h1 : Φ ≤ 2 ^ 20)
    (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) : 1 / 2 ^ 21 ≤ |p| ∧ |p| ≤ 2 ^ 21 ∧ |q| ≤ 2 ^ 12 := by
  have hΦ : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have a1 := mul_le_mul_of_nonneg_right e0 hΦ.le
  have a2 := mul_le_mul_of_nonneg_right l1 hΦ.le
  have b1 := abs_le.1 h
  have b2 := abs_le.1 hq
  refine ⟨le_trans ?_ (le_abs_self _), abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at * <;>
    linarith only [a1, a2, b1.1, b1.2, b2.1, b2.2, h0, h1, hΦ]

/-- `ma`, as a sum of a product `m` and `z`, in one rounding or two. -/
private theorem ma_two (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ 2 ^ 40)
    (h2 : |val z| ≤ 2 ^ 60) : Fin64 (ma b x y z) ∧ ∃ m : ℝ, |m - val x * val y| ≤ |val x * val y| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (ma b x y z) - (m + val z)| ≤ |m + val z| / 2 ^ 53 + 1 / 2 ^ 200 := by
  cases b
  · obtain ⟨m1, v1⟩ := mul_ok fx fy (h1.trans (by norm_num))
    have k := rn_err (val x * val y)
    rw [← v1] at k
    obtain ⟨m2, v2⟩ := add_ok m1 fz (by
      have c1 := abs_add_le (val (x * y)) (val z)
      have c2 := abs_le_of_sub k
      norm_num at *; linarith only [c1, c2, h1, h2])
    refine ⟨m2, _, k, ?_⟩
    have := rn_err (val (x * y) + val z)
    rwa [← v2] at this
  · have m2 := fma_fin fx fy fz (by
      have c1 := abs_add_le (val x * val y) (val z)
      norm_num at *; linarith only [c1, h1, h2])
    have v2 := fma_val m2
    refine ⟨m2, _, by rw [sub_self, abs_zero]; positivity, ?_⟩
    have := rn_err (val x * val y + val z)
    rwa [← v2] at this

/-- **The product with `X + w`.** -/
theorem Pr.mulXW (b : Bool) (h : Pr p q Φ ε l) (fX : Fin64 X) (fw : Fin64 w) {Y : ℝ} (hx : |val X + val w - Y| ≤ Y / 2 ^ 100)
    (hw : |val w| ≤ Y / 2 ^ 52) (Y0 : 1 / 2 ^ 70 ≤ Y) (Y1 : Y ≤ 2 ^ 20) (h0 : 1 / 2 ^ 20 ≤ Φ) (h1 : Φ ≤ 2 ^ 20)
    (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) :
    Pr (X * p) (pmXW b X w p q) (Y * Φ) (ε + 11 / 2 ^ 62) (l + 1 / 2 ^ 48) := by
  obtain ⟨p0, p1, q1⟩ := size h.err h.lo h0 h1 e0 l1
  have hΦ : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  obtain ⟨X0, X1⟩ : 1 / 2 ^ 71 ≤ |val X| ∧ |val X| ≤ 2 ^ 21 := by
    have b1 := abs_le.1 hx
    have b2 := abs_le.1 hw
    refine ⟨le_trans ?_ (le_abs_self _), abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at * <;>
      linarith only [b1.1, b1.2, b2.1, b2.2, Y0, Y1, hY]
  have w1 : |val w| ≤ 1 := hw.trans (by rw [div_le_one (by positivity)]; exact Y1.trans (by norm_num))
  have a1 : |val X * val p| ≤ 2 ^ 42 := by
    rw [abs_mul]; exact (mul_le_mul X1 p1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a2 : |val X * val q| ≤ 2 ^ 33 := by
    rw [abs_mul]; exact (mul_le_mul X1 q1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a3 : |val w * val p| ≤ 2 ^ 21 := by
    rw [abs_mul]; exact (mul_le_mul w1 p1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g1, g2, g3, g4⟩ := mulE_spec b fX h.fp (le_trans (by norm_num) X0) (X1.trans (by norm_num)) (le_trans (by norm_num) p0)
    (p1.trans (by norm_num)) (a1.trans (by norm_num))
  obtain ⟨m2, v2⟩ := mul_ok fw h.fp (a3.trans (by norm_num))
  have k3 := rn_err (val w * val p)
  rw [← v2] at k3
  have s3 : |val (w * p)| ≤ 2 ^ 22 := by
    have c3 := abs_le_of_sub k3
    norm_num at *; linarith only [c3, a3]
  obtain ⟨m3, m, k2, k4⟩ := ma_two b fX h.fq m2 (a2.trans (by norm_num)) (s3.trans (by norm_num))
  have s1 : |m + val (w * p)| ≤ 2 ^ 35 := by
    have c1 := abs_add_le m (val (w * p))
    have c2 := abs_le_of_sub k2
    norm_num at *; linarith only [c1, c2, s3, a2]
  have s2 : |val (mulE b X p (X * p)) + val (ma b X q (w * p))| ≤ 2 ^ 64 := by
    have c1 := abs_add_le (val (mulE b X p (X * p))) (val (ma b X q (w * p)))
    have c2 := abs_le_of_sub k4
    have c3 := abs_le_of_sub g4
    rw [abs_sub_comm] at g3
    norm_num at *; linarith only [c1, c2, c3, g3, s1, a1]
  obtain ⟨m4, v4⟩ := add_ok g2 m3 s2
  have k5 := rn_err (val (mulE b X p (X * p)) + val (ma b X q (w * p)))
  rw [← v4] at k5
  have hA : 1 / 2 ^ 100 ≤ Y * Φ := le_trans (by norm_num) (mul_le_mul Y0 h0 (by positivity) hY.le)
  obtain ⟨r1, r2⟩ := real hY hΦ h.err h.lo e0 l1 hx hw hA g3 g4 k2 k3 k4 k5
  exact ⟨g1, m4, r1, r2⟩

/-- **The product with `X`.** -/
theorem Pr.mulX (b : Bool) (h : Pr p q Φ ε l) (fX : Fin64 X) (Y0 : 1 / 2 ^ 70 ≤ val X) (Y1 : val X ≤ 2 ^ 20)
    (h0 : 1 / 2 ^ 20 ≤ Φ) (h1 : Φ ≤ 2 ^ 20) (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) :
    Pr (X * p) (pmX b X p q) (val X * Φ) (ε + 11 / 2 ^ 62) (l + 1 / 2 ^ 48) := by
  obtain ⟨p0, p1, q1⟩ := size h.err h.lo h0 h1 e0 l1
  have hΦ : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have hY : 0 < val X := lt_of_lt_of_le (by positivity) Y0
  have X0 : 1 / 2 ^ 70 ≤ |val X| := by rwa [abs_of_pos hY]
  have X1 : |val X| ≤ 2 ^ 20 := by rwa [abs_of_pos hY]
  have a1 : |val X * val p| ≤ 2 ^ 42 := by
    rw [abs_mul]; exact (mul_le_mul X1 p1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a2 : |val X * val q| ≤ 2 ^ 33 := by
    rw [abs_mul]; exact (mul_le_mul X1 q1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g1, g2, g3, g4⟩ := mulE_spec b fX h.fp (le_trans (by norm_num) X0) (X1.trans (by norm_num)) (le_trans (by norm_num) p0)
    (p1.trans (by norm_num)) (a1.trans (by norm_num))
  have s2 : |val (mulE b X p (X * p))| ≤ 2 ^ 60 := by
    have c3 := abs_le_of_sub g4
    rw [abs_sub_comm] at g3
    norm_num at *; linarith only [c3, g3, a1]
  obtain ⟨m4, m, k2, k5⟩ := ma_two b fX h.fq g2 (a2.trans (by norm_num)) s2
  rw [add_comm m] at k5
  have hA : 1 / 2 ^ 100 ≤ val X * Φ := le_trans (by norm_num) (mul_le_mul Y0 h0 (by positivity) hY.le)
  obtain ⟨r1, r2⟩ := real (w := 0) (m2 := 0) hY hΦ h.err h.lo e0 l1 (by rw [add_zero, sub_self, abs_zero]; positivity)
    (by rw [abs_zero]; positivity) hA g3 g4 k2 (by rw [zero_mul, sub_self, abs_zero]; positivity)
    (by rw [add_zero, sub_self, abs_zero]; positivity) k5
  exact ⟨g1, m4, r1, r2⟩

/-- **The sum.** -/
theorem Pr.sum (h : Pr p q Φ ε l) (h0 : 0 < Φ) (h1 : Φ ≤ 2 ^ 60) (e0 : ε ≤ 1 / 2 ^ 54) :
    Fin64 (p + q) ∧ |val (p + q) - Φ| ≤ ulp Φ := by
  refine sum_ulp h.fp h.fq (h.err.trans ?_) (by rwa [abs_of_pos h0])
  rw [abs_of_pos h0]; exact mul_le_mul_of_nonneg_right e0 h0.le

end Mathri.Special.BesselI.F64
