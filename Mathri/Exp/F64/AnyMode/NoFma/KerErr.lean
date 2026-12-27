/-
The error of `Mathri.Exp.acKerNf` on real numbers: each operation rounds in a mode `m`, within
`2^-52·|z| + 2^-199` of its exact result `z` (`Mathri.Exp2.weakM`).

* `acnTT_real`: the table product `p + u` against `(a + al)·(b + bl)`;
* `acnQ_real`: the polynomial `q`;
* `acnMain_real`: `th + fl` within `13·th/2^65` of `T·e^zt`, and `|fl| ≤ th/2^12`.
-/
module

public import Mathri.F64.Err
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Mathri.Exp

open Mathri.F64

private theorem step {x z M : ℝ} (h : |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 199) (hz : |z| ≤ M) :
    |x - z| ≤ M / 4503599627370496 + 1 / 2 ^ 199 ∧ |x| ≤ M + M / 4503599627370496 + 1 / 2 ^ 199 := by
  have h1 : |x - z| ≤ M / 4503599627370496 + 1 / 2 ^ 199 := by linarith only [h, hz]
  exact ⟨h1, by have := abs_le_of_sub h1; linarith only [this, hz]⟩

set_option maxHeartbeats 1000000 in
/-- **The table product** in any mode: `p` is exact (`a0·b0`), `d1`, `d2` round the two cross products
with the high parts, `pe` their sum, `c1`, `c2`, `c` the low parts, `u = pe + c`. -/
theorem acnTT_real {a al b bl a0 b0 d1 d2 pe c1 c2 c u : ℝ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hal : |al| ≤ 1 / 2 ^ 52) (hbl : |bl| ≤ 1 / 2 ^ 52)
    (ha0 : |a0| ≤ 2) (haa : |a - a0| ≤ 1 / 2 ^ 24) (hbb : |b - b0| ≤ 1 / 2 ^ 24)
    (ed1 : |d1 - a0 * (b - b0)| ≤ 1 / 4503599627370496 * |a0 * (b - b0)| + 1 / 2 ^ 199)
    (ed2 : |d2 - (a - a0) * b| ≤ 1 / 4503599627370496 * |(a - a0) * b| + 1 / 2 ^ 199)
    (epe : |pe - (d1 + d2)| ≤ 1 / 4503599627370496 * |d1 + d2| + 1 / 2 ^ 199)
    (ec1 : |c1 - a * bl| ≤ 1 / 4503599627370496 * |a * bl| + 1 / 2 ^ 199)
    (ec2 : |c2 - al * b| ≤ 1 / 4503599627370496 * |al * b| + 1 / 2 ^ 199)
    (ec : |c - (c1 + c2)| ≤ 1 / 4503599627370496 * |c1 + c2| + 1 / 2 ^ 199)
    (eu : |u - (pe + c)| ≤ 1 / 4503599627370496 * |pe + c| + 1 / 2 ^ 199) :
    |a0 * b0 + u - (a + al) * (b + bl)| ≤ 3 / 2 ^ 73 ∧ |u| ≤ 1 / 2 ^ 20 := by
  have m1 : |a0 * (b - b0)| ≤ 2 * (1 / 2 ^ 24) := pm ha0 hbb
  have m2 : |(a - a0) * b| ≤ 1 / 2 ^ 24 * 2 := pm haa hb
  obtain ⟨e1, b1⟩ := step ed1 m1
  obtain ⟨e2, b2⟩ := step ed2 m2
  have m3 : |d1 + d2| ≤ 1 / 2 ^ 21 := (abs_add_le _ _).trans (by linarith only [b1, b2])
  obtain ⟨e3, b3⟩ := step epe m3
  have m4 : |a * bl| ≤ 2 * (1 / 2 ^ 52) := pm ha hbl
  have m5 : |al * b| ≤ 1 / 2 ^ 52 * 2 := pm hal hb
  obtain ⟨e4, b4⟩ := step ec1 m4
  obtain ⟨e5, b5⟩ := step ec2 m5
  have m6 : |c1 + c2| ≤ 1 / 2 ^ 49 := (abs_add_le _ _).trans (by linarith only [b4, b5])
  obtain ⟨e6, b6⟩ := step ec m6
  have m7 : |pe + c| ≤ 1 / 2 ^ 21 + 1 / 2 ^ 40 := (abs_add_le _ _).trans (by linarith only [b3, b6])
  obtain ⟨e7, b7⟩ := step eu m7
  refine ⟨?_, by linarith only [b7]⟩
  have m8 : |al * bl| ≤ 1 / 2 ^ 52 * (1 / 2 ^ 52) := pm hal hbl
  have e : a0 * b0 + u - (a + al) * (b + bl) = (u - (pe + c)) + (pe - (d1 + d2)) +
      (d1 - a0 * (b - b0)) + (d2 - (a - a0) * b) + (c - (c1 + c2)) + (c1 - a * bl) + (c2 - al * b) -
        al * bl := by ring
  rw [e]
  have s1 := abs_sub ((u - (pe + c)) + (pe - (d1 + d2)) + (d1 - a0 * (b - b0)) + (d2 - (a - a0) * b) +
    (c - (c1 + c2)) + (c1 - a * bl) + (c2 - al * b)) (al * bl)
  have s2 := abs_add4 ((u - (pe + c)) + (pe - (d1 + d2)) + (d1 - a0 * (b - b0)) + (d2 - (a - a0) * b))
    (c - (c1 + c2)) (c1 - a * bl) (c2 - al * b)
  have s3 := abs_add4 (u - (pe + c)) (pe - (d1 + d2)) (d1 - a0 * (b - b0)) (d2 - (a - a0) * b)
  linarith only [s1, s2, s3, e1, e2, e3, e4, e5, e6, e7, m8]

set_option maxHeartbeats 1000000 in
/-- **The polynomial** `q = z·(1/2 + z·(c3 + z·c4))` in any mode. -/
theorem acnQ_real {z c3 c4 w1 a1 w2 a2 q : ℝ} (hz : |z| ≤ 1 / 5899) (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50)
    (hc4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50)
    (ew1 : |w1 - z * c4| ≤ 1 / 4503599627370496 * |z * c4| + 1 / 2 ^ 199)
    (ea1 : |a1 - (c3 + w1)| ≤ 1 / 4503599627370496 * |c3 + w1| + 1 / 2 ^ 199)
    (ew2 : |w2 - z * a1| ≤ 1 / 4503599627370496 * |z * a1| + 1 / 2 ^ 199)
    (ea2 : |a2 - (1 / 2 + w2)| ≤ 1 / 4503599627370496 * |1 / 2 + w2| + 1 / 2 ^ 199)
    (eq : |q - z * a2| ≤ 1 / 4503599627370496 * |z * a2| + 1 / 2 ^ 199) :
    |q - (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 1 / 2 ^ 62 ∧
      |1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 1 / 11000 := by
  have hc3a : |c3| ≤ 17 / 100 := by
    have := abs_le_of_sub hc3; norm_num at this ⊢; linarith only [this]
  have hc4a : |c4| ≤ 1 / 20 := by
    have := abs_le_of_sub hc4; norm_num at this ⊢; linarith only [this]
  have hzc4 : |z * c4| ≤ 1 / 5899 * (1 / 20) := pm hz hc4a
  obtain ⟨d1, b1⟩ := step ew1 hzc4
  have m1 : |c3 + w1| ≤ 18 / 100 := (abs_add_le _ _).trans (by linarith only [b1, hc3a])
  obtain ⟨d2, b2⟩ := step ea1 m1
  have hza1 : |z * a1| ≤ 1 / 5899 * (19 / 100) := pm hz (b2.trans (by norm_num))
  obtain ⟨d3, b3⟩ := step ew2 hza1
  have m2 : |1 / 2 + w2| ≤ 51 / 100 := (abs_add_le _ _).trans (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [b3])
  obtain ⟨d4, b4⟩ := step ea2 m2
  have hza2 : |z * a2| ≤ 1 / 5899 * (52 / 100) := pm hz (b4.trans (by norm_num))
  obtain ⟨d5, -⟩ := step eq hza2
  -- the errors
  have f1 : |a1 - (z * c4 + c3)| ≤ 1 / 2 ^ 54 := by
    have h := abs_add_le (a1 - (c3 + w1)) (w1 - z * c4)
    rw [show a1 - (c3 + w1) + (w1 - z * c4) = a1 - (z * c4 + c3) by ring] at h
    linarith only [h, d1, d2]
  have f2 : |a2 - (z * (z * c4 + c3) + 1 / 2)| ≤ 1 / 2 ^ 52 := by
    have h3 : |z * (a1 - (z * c4 + c3))| ≤ 1 / 5899 * (1 / 2 ^ 54) := pm hz f1
    have e : a2 - (z * (z * c4 + c3) + 1 / 2) =
        (a2 - (1 / 2 + w2)) + (w2 - z * a1) + z * (a1 - (z * c4 + c3)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le (a2 - (1 / 2 + w2)) (w2 - z * a1)
    linarith only [this, d3, d4, h3]
  have f3 : |z * (a2 - (z * (z * c4 + c3) + 1 / 2))| ≤ 1 / 5899 * (1 / 2 ^ 52) := pm hz f2
  constructor
  · have e : q - (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3) = (q - z * a2) +
        z * (a2 - (z * (z * c4 + c3) + 1 / 2)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [d5, f3]
  · have e : 1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3 = z * (1 / 2 + z * (c3 + z * c4)) := by ring
    rw [e]
    have hi : |c3 + z * c4| ≤ 17 / 100 + 1 / 5899 * (1 / 20) :=
      (abs_add_le _ _).trans (by linarith only [hc3a, hzc4])
    have hi2 : |z * (c3 + z * c4)| ≤ 1 / 5899 * (17 / 100 + 1 / 5899 * (1 / 20)) := pm hz hi
    have hi3 : |1 / 2 + z * (c3 + z * c4)| ≤ 1 / 2 + 1 / 5899 * (17 / 100 + 1 / 5899 * (1 / 20)) :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hi2])
    exact (pm hz hi3).trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The kernel's error in any mode**: `T` the exact table value, `Ez = e^zt - 1`, `qe` the exact
polynomial, `tz`, `w`, `v`, `fl` the roundings of `th·z`, `tz·q`, `tz + w` and `v + tl`. -/
theorem acnMain_real {th tl T z q qe Ez tz w v fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ th / 2 ^ 51)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 71)
    (hz : |z| ≤ 1 / 5899)
    (hq : |q - qe| ≤ 1 / 2 ^ 62)
    (hqa : |qe| ≤ 1 / 11000)
    (hE : |z * (1 + qe) - Ez| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 68)
    (etz : |tz - th * z| ≤ 1 / 4503599627370496 * |th * z| + 1 / 2 ^ 199)
    (ew : |w - tz * q| ≤ 1 / 4503599627370496 * |tz * q| + 1 / 2 ^ 199)
    (ev : |v - (tz + w)| ≤ 1 / 4503599627370496 * |tz + w| + 1 / 2 ^ 199)
    (efl : |fl - (v + tl)| ≤ 1 / 4503599627370496 * |v + tl| + 1 / 2 ^ 199) :
    |th + fl - T * (1 + Ez)| ≤ 13 * th / 2 ^ 65 ∧ |fl| ≤ th / 2 ^ 12 := by
  have hth0 : 0 < th := by linarith only [h1]
  have small : (1 : ℝ) / 2 ^ 199 ≤ th / 2 ^ 199 := by
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  have hzth : |th * z| ≤ th * (1 / 5899) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hz hth0.le
  have hqb : |q| ≤ 1 / 10999 := by have := abs_le_of_sub hq; linarith only [this, hqa]
  have hPe : |1 + qe| ≤ 1 + 1 / 10000 := (abs_add_le _ _).trans (by norm_num; linarith only [hqa])
  obtain ⟨d1, b1⟩ := step etz hzth
  have htz : |tz| ≤ th * (1 / 5898) := by linarith only [b1, small, h1]
  have m2 : |tz * q| ≤ th * (1 / 5898) * (1 / 10999) := pm htz hqb
  obtain ⟨d2, b2⟩ := step ew m2
  have m3 : |tz + w| ≤ th * (1 / 5897) := (abs_add_le _ _).trans (by linarith only [htz, b2, small, h1])
  obtain ⟨d3, b3⟩ := step ev m3
  have htl2 : |tl| ≤ th / 2 ^ 51 := htl
  have m4 : |v + tl| ≤ th * (1 / 5896) := (abs_add_le _ _).trans (by
    linarith only [b3, htl2, small, h1])
  obtain ⟨d4, b4⟩ := step efl m4
  -- the sum
  have X1 : |(tz - th * z) * (1 + q)| ≤ (th * (1 / 5899) / 4503599627370496 + 1 / 2 ^ 199) *
      (1 + 1 / 10000) := pm d1 ((abs_add_le _ _).trans (by norm_num; linarith only [hqb]))
  have X2 : |th * z * (q - qe)| ≤ th * (1 / 5899) * (1 / 2 ^ 62) := pm hzth hq
  have X3 : |th * (z * (1 + qe) - Ez)| ≤ th * (1 / 2 ^ 63 + 1 / 2 ^ 68) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hE hth0.le
  have hEz : |Ez| ≤ 1 / 5898 := by
    have := abs_le_of_sub (show |Ez - z * (1 + qe)| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 68 by
      rw [abs_sub_comm]; exact hE)
    have h3 : |z * (1 + qe)| ≤ 1 / 5899 * (1 + 1 / 10000) := pm hz hPe
    linarith only [this, h3]
  have X4 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 71 * (1 + 1 / 5000) :=
    pm hH ((abs_add_le _ _).trans (by norm_num; linarith only [hEz]))
  have X5 : |tl * Ez| ≤ th / 2 ^ 51 * (1 / 5898) := pm htl hEz
  constructor
  · have e : th + fl - T * (1 + Ez) = (fl - (v + tl)) + (v - (tz + w)) + (w - tz * q) +
        (tz - th * z) * (1 + q) + th * z * (q - qe) + th * (z * (1 + qe) - Ez) +
        (th + tl - T) * (1 + Ez) - tl * Ez := by ring
    rw [e]
    have a1 := abs_sub ((fl - (v + tl)) + (v - (tz + w)) + (w - tz * q) + (tz - th * z) * (1 + q) +
      th * z * (q - qe) + th * (z * (1 + qe) - Ez) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add4 ((fl - (v + tl)) + (v - (tz + w)) + (w - tz * q) + (tz - th * z) * (1 + q))
      (th * z * (q - qe)) (th * (z * (1 + qe) - Ez)) ((th + tl - T) * (1 + Ez))
    have a3 := abs_add4 (fl - (v + tl)) (v - (tz + w)) (w - tz * q) ((tz - th * z) * (1 + q))
    linarith only [a1, a2, a3, d4, d3, d2, X1, X2, X3, X4, X5, small, h1]
  · linarith only [b4, small, h1]

end Mathri.Exp
