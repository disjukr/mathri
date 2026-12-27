/-
The real-number part of the error bound of the kernel `Mathri.Atan.amK`, where every operation is
within `|z|/2^52 + 1/2^1000` of its exact value `z`: the polynomial (`amk_poly`), the Taylor
branch (`amk_taylor`) and the table branch (`amk_red`, `amk_tail`).
-/
module

public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real

set_option exponentiation.threshold 2000

/-- The Taylor polynomial of `arctan` to `z^9`, without `z`, divided by `z³`, on `s = z²`. -/
noncomputable def amPe (s : ℝ) : ℝ := -1 / 3 + s * (1 / 5) + s * s * (-1 / 7 + s * (1 / 9))

/-- A product of magnitudes. -/
theorem am_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The size of a rounded value. -/
theorem am_size {x z b : ℝ} (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000) (hz : |z| ≤ b) :
    |x| ≤ b * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
  have := abs_sub_abs_le_abs_sub x z
  linarith only [this, h, hz]

/-- `arctan z` is `z + z³·amPe(z²)` up to `|z|³/2^60` for `|z| ≤ 1/250`. -/
theorem am_series {z : ℝ} (hz : |z| ≤ 1 / 250) :
    |arctan z - (z + z * (z * z) * amPe (z * z))| ≤ |z| * (z * z) / 2 ^ 60 := by
  have e := Mathri.Real.atan_series_err (show |z| < 1 by linarith only [hz]) 5
  have hsum : ∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * z ^ (2 * i + 1) / (2 * i + 1) =
      z + z * (z * z) * amPe (z * z) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, amPe]; norm_num; ring
  rw [hsum] at e
  have hs0 : 0 ≤ z * z := mul_self_nonneg z
  have hs1 : z * z ≤ 1 / 250 * (1 / 250) := by
    rw [← abs_mul_abs_self z]; exact mul_le_mul hz hz (abs_nonneg _) (by norm_num)
  refine e.trans ?_
  rw [sq, div_le_iff₀ (by linarith only [hs1]), show (z * z) ^ 5 = (z * z) * (z * z) ^ 4 by ring]
  have h4 : (z * z) ^ 4 ≤ (1 / 250 * (1 / 250)) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
  have hA : 0 ≤ |z| * (z * z) := by positivity
  have k1 := mul_le_mul_of_nonneg_left h4 hA
  have k2 := mul_le_mul_of_nonneg_left hs1 hA
  linarith only [k1, k2, hA]

/-- **The polynomial**: `P` against `amPe(z²)`. -/
theorem amk_poly {z S S2 a9 a5 P C3 C5 C7 C9 : ℝ} (hz : |z| ≤ 1 / 250)
    (hc3 : |C3 - -1 / 3| ≤ 1 / 2 ^ 55) (hc5 : |C5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc7 : |C7 - -1 / 7| ≤ 1 / 2 ^ 55) (hc9 : |C9 - 1 / 9| ≤ 1 / 2 ^ 55)
    (eS : |S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eS2 : |S2 - S * S| ≤ |S * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e9 : |a9 - (S * C9 + C7)| ≤ |S * C9 + C7| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e5 : |a5 - (S * C5 + C3)| ≤ |S * C5 + C3| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eP : |P - (S2 * a9 + a5)| ≤ |S2 * a9 + a5| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |P - amPe (z * z)| ≤ 1 / 2 ^ 51 ∧ |P| ≤ 35 / 100 ∧ |S| ≤ 1 / 60000 := by
  set s := z * z with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg z
  have hs1 : s ≤ 1 / 62500 := by
    rw [hsd, ← abs_mul_abs_self z]
    exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hsa : |s| = s := abs_of_nonneg hs0
  rw [hsa] at eS
  have hS : |S - s| ≤ 1 / 2 ^ 65 := by linarith only [eS, hs1]
  have hSa : |S| ≤ 1 / 62000 := by
    have := abs_sub_abs_le_abs_sub S s
    rw [hsa] at this; linarith only [this, hS, hs1]
  have c3 : |C3| ≤ 34 / 100 := by
    have := abs_sub_abs_le_abs_sub C3 (-1 / 3)
    rw [show |(-1 : ℝ) / 3| = 1 / 3 by norm_num] at this; linarith only [this, hc3]
  have c5 : |C5| ≤ 21 / 100 := by
    have := abs_sub_abs_le_abs_sub C5 (1 / 5)
    rw [show |(1 : ℝ) / 5| = 1 / 5 by norm_num] at this; linarith only [this, hc5]
  have c7 : |C7| ≤ 15 / 100 := by
    have := abs_sub_abs_le_abs_sub C7 (-1 / 7)
    rw [show |(-1 : ℝ) / 7| = 1 / 7 by norm_num] at this; linarith only [this, hc7]
  have c9 : |C9| ≤ 12 / 100 := by
    have := abs_sub_abs_le_abs_sub C9 (1 / 9)
    rw [show |(1 : ℝ) / 9| = 1 / 9 by norm_num] at this; linarith only [this, hc9]
  have b9 : |S * C9 + C7| ≤ 16 / 100 := by
    have := abs_add_le (S * C9) C7
    linarith only [this, am_mul hSa c9, c7]
  have b5 : |S * C5 + C3| ≤ 3401 / 10000 := by
    have := abs_add_le (S * C5) C3
    linarith only [this, am_mul hSa c5, c3]
  have a9b : |a9| ≤ 17 / 100 := by linarith only [am_size e9 b9]
  have a5b : |a5| ≤ 3402 / 10000 := by linarith only [am_size e5 b5]
  have bSS : |S * S| ≤ 1 / 62000 * (1 / 62000) := am_mul hSa hSa
  have S2b : |S2| ≤ 1 / 2 ^ 31 := by linarith only [am_size eS2 bSS]
  have b29 : |S2 * a9| ≤ 1 / 2 ^ 31 * (17 / 100) := am_mul S2b a9b
  have bP2 : |S2 * a9 + a5| ≤ 3403 / 10000 := by
    have := abs_add_le (S2 * a9) a5
    linarith only [this, b29, a5b]
  have d5 : |a5 - (s * (1 / 5) + -1 / 3)| ≤ 6 / 10 / 2 ^ 52 := by
    have k1 : |S * C5 + C3 - (s * (1 / 5) + -1 / 3)| ≤ 1 / 2 ^ 54 := by
      rw [show S * C5 + C3 - (s * (1 / 5) + -1 / 3) =
        S * (C5 - 1 / 5) + (S - s) * (1 / 5) + (C3 - -1 / 3) - 0 by ring, sub_zero]
      have t1 := abs_add_le (S * (C5 - 1 / 5) + (S - s) * (1 / 5)) (C3 - -1 / 3)
      have t2 := abs_add_le (S * (C5 - 1 / 5)) ((S - s) * (1 / 5))
      have t3 := am_mul hSa hc5
      have t4 := am_mul hS (le_refl |(1 : ℝ) / 5|)
      rw [show |(1 : ℝ) / 5| = 1 / 5 by norm_num] at t4
      linarith only [t1, t2, t3, t4, hc3]
    have := abs_sub_le a5 (S * C5 + C3) (s * (1 / 5) + -1 / 3)
    linarith only [this, k1, e5, b5]
  have d29 : |S2 * a9 - s * s * (-1 / 7 + s * (1 / 9))| ≤ 1 / 2 ^ 60 := by
    have k9 : |a9 - (-1 / 7 + s * (1 / 9))| ≤ 1 / 2 ^ 51 := by
      have k1 : |S * C9 + C7 - (-1 / 7 + s * (1 / 9))| ≤ 1 / 2 ^ 54 := by
        rw [show S * C9 + C7 - (-1 / 7 + s * (1 / 9)) =
          S * (C9 - 1 / 9) + (S - s) * (1 / 9) + (C7 - -1 / 7) by ring]
        have t1 := abs_add_le (S * (C9 - 1 / 9) + (S - s) * (1 / 9)) (C7 - -1 / 7)
        have t2 := abs_add_le (S * (C9 - 1 / 9)) ((S - s) * (1 / 9))
        have t3 := am_mul hSa hc9
        have t4 := am_mul hS (le_refl |(1 : ℝ) / 9|)
        rw [show |(1 : ℝ) / 9| = 1 / 9 by norm_num] at t4
        linarith only [t1, t2, t3, t4, hc7]
      have := abs_sub_le a9 (S * C9 + C7) (-1 / 7 + s * (1 / 9))
      linarith only [this, k1, e9, b9]
    have kS2 : |S2 - s * s| ≤ 1 / 2 ^ 78 := by
      have k1 : |S * S - s * s| ≤ 1 / 2 ^ 79 := by
        rw [show S * S - s * s = (S - s) * (S + s) by ring]
        have t1 := abs_add_le S s
        rw [hsa] at t1
        have t2 : |S + s| ≤ 1 / 30000 := by linarith only [t1, hSa, hs1]
        exact (am_mul hS t2).trans (by norm_num)
      have := abs_sub_le S2 (S * S) (s * s)
      linarith only [this, k1, eS2, bSS]
    rw [show S2 * a9 - s * s * (-1 / 7 + s * (1 / 9)) =
      (S2 - s * s) * a9 + s * s * (a9 - (-1 / 7 + s * (1 / 9))) by ring]
    have t1 := abs_add_le ((S2 - s * s) * a9) (s * s * (a9 - (-1 / 7 + s * (1 / 9))))
    have t2 := am_mul kS2 a9b
    have hss : |s * s| ≤ 1 / 62500 * (1 / 62500) := am_mul (hsa.le.trans hs1) (hsa.le.trans hs1)
    have t3 := am_mul hss k9
    linarith only [t1, t2, t3]
  refine ⟨?_, ?_, hSa.trans (by norm_num)⟩
  · have e : amPe s = (s * (1 / 5) + -1 / 3) + s * s * (-1 / 7 + s * (1 / 9)) := by
      unfold amPe; ring
    have k1 : |S2 * a9 + a5 - amPe s| ≤ 61 / 100 / 2 ^ 52 := by
      rw [e, show S2 * a9 + a5 - (s * (1 / 5) + -1 / 3 + s * s * (-1 / 7 + s * (1 / 9))) =
        (S2 * a9 - s * s * (-1 / 7 + s * (1 / 9))) + (a5 - (s * (1 / 5) + -1 / 3)) by ring]
      have := abs_add_le (S2 * a9 - s * s * (-1 / 7 + s * (1 / 9))) (a5 - (s * (1 / 5) + -1 / 3))
      linarith only [this, d29, d5]
    have := abs_sub_le P (S2 * a9 + a5) (amPe s)
    linarith only [this, k1, eP, bP2]
  · linarith only [am_size eP bP2]

/-- `T = rnd(z·S)` against `z³`, and `T·P` against `arctan z - z`. -/
theorem amk_TP {z S T P : ℝ} (hz : |z| ≤ 1 / 250)
    (eS : |S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eT : |T - z * S| ≤ |z * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hP : |P - amPe (z * z)| ≤ 1 / 2 ^ 51) (hPb : |P| ≤ 35 / 100) :
    |T * P - (arctan z - z)| ≤ |z| * (z * z) / 2 ^ 50 + 1 / 2 ^ 990 ∧
      |T * P| ≤ |z| * (z * z) * (35 / 100) + 1 / 2 ^ 990 := by
  set s := z * z with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg z
  have hs1 : s ≤ 1 / 62500 := by
    rw [hsd, ← abs_mul_abs_self z]
    exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hsa : |s| = s := abs_of_nonneg hs0
  have hA : 0 ≤ |z| * s := mul_nonneg (abs_nonneg z) hs0
  have hzs : |z * s| = |z| * s := by rw [abs_mul, hsa]
  rw [hsa] at eS
  have k1 : |z * S - z * s| ≤ |z| * s / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [← mul_sub, abs_mul]
    have t := mul_le_mul_of_nonneg_left eS (abs_nonneg z)
    have t2 := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
    linarith only [t, t2]
  have bzS : |z * S| ≤ |z| * s * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (z * S) (z * s)
    rw [hzs] at this; linarith only [this, k1, hA]
  have k2 : |T - z * s| ≤ |z| * s * (21 / 10 / 2 ^ 52) + 1 / 2 ^ 998 := by
    have := abs_sub_le T (z * S) (z * s)
    linarith only [this, eT, k1, bzS, hA]
  have hPe : |amPe s| ≤ 3334 / 10000 := by
    unfold amPe; rw [abs_le]; constructor <;> nlinarith only [hs0, hs1]
  have hser := am_series hz
  rw [← hsd] at hser
  have m1 : |(T - z * s) * P| ≤ (|z| * s * (21 / 10 / 2 ^ 52) + 1 / 2 ^ 998) * (35 / 100) :=
    am_mul k2 hPb
  have m2 : |z * s * (P - amPe s)| ≤ |z| * s * (1 / 2 ^ 51) := am_mul hzs.le hP
  have m3 : |z * s * amPe s| ≤ |z| * s * (3334 / 10000) := am_mul hzs.le hPe
  have key : |T * P - z * s * amPe s| ≤ |z| * s * (28 / 10 / 2 ^ 52) + 1 / 2 ^ 998 := by
    rw [show T * P - z * s * amPe s = (T - z * s) * P + z * s * (P - amPe s) by ring]
    have := abs_add_le ((T - z * s) * P) (z * s * (P - amPe s))
    linarith only [this, m1, m2, hA]
  constructor
  · rw [show T * P - (arctan z - z) = (T * P - z * s * amPe s) -
        (arctan z - (z + z * s * amPe s)) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [key, hser, hA]
  · have := abs_sub_abs_le_abs_sub (T * P) (z * s * amPe s)
    linarith only [this, key, m3, hA]

/-- **The Taylor branch**: `q + L` against `arctan (q + d)`. -/
theorem amk_taylor {q d S T P v L : ℝ} (hq0 : 1 / 2 ^ 500 ≤ q) (hq1 : q ≤ 129 / 32768)
    (hd : |d| ≤ q / 2 ^ 48)
    (eS : |S - q * q| ≤ |q * q| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eT : |T - q * S| ≤ |q * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hP : |P - amPe (q * q)| ≤ 1 / 2 ^ 51) (hPb : |P| ≤ 35 / 100)
    (ev : |v - (-S * d + d)| ≤ |-S * d + d| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eL : |L - (T * P + v)| ≤ |T * P + v| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |q + L - arctan (q + d)| ≤ arctan (q + d) / 2 ^ 64 ∧ |L| ≤ arctan (q + d) / 2 ^ 16 := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hq0
  have hqa : |q| = q := abs_of_pos hq
  have hz : |q| ≤ 1 / 250 := by rw [hqa]; linarith only [hq1]
  obtain ⟨hTP, hTPb⟩ := amk_TP hz eS eT hP hPb
  rw [hqa] at hTP hTPb
  have hqq : q * q ≤ 1555 / 100000000 := by
    have := mul_le_mul hq1 hq1 hq.le (by norm_num); linarith only [this]
  have hqq0 : 0 ≤ q * q := mul_self_nonneg q
  have hs : |q * q| = q * q := abs_of_nonneg hqq0
  rw [hs] at eS
  have q3 : q * (q * q) ≤ q * (1555 / 100000000) := mul_le_mul_of_nonneg_left hqq hq.le
  have q30 : 0 ≤ q * (q * q) := mul_nonneg hq.le hqq0
  have tiny : (1 : ℝ) / 2 ^ 990 ≤ q / 2 ^ 400 := by
    have : (1 : ℝ) / 2 ^ 500 / 2 ^ 400 ≤ q / 2 ^ 400 := by gcongr
    exact le_trans (by norm_num) this
  have tiny' : (1 : ℝ) / 2 ^ 1000 ≤ q / 2 ^ 400 := le_trans (by norm_num) tiny
  have hda := abs_le.1 hd
  -- `v` against `d (1 - q²)`
  have hS : |S| ≤ 1 / 60000 := by
    have := abs_sub_abs_le_abs_sub S (q * q)
    rw [hs] at this; linarith only [this, eS, hqq]
  have bSd : |-S * d + d| ≤ q / 2 ^ 48 * (61 / 60) := by
    have t := abs_add_le (-S * d) d
    have t2 := am_mul (show |-S| ≤ 1 / 60000 by rwa [abs_neg]) hd
    linarith only [t, t2, hd, hq]
  have bv : |v| ≤ q / 2 ^ 47 := by
    have := am_size ev bSd; linarith only [this, tiny', hq]
  have v1 : |v - (-S * d + d)| ≤ q / 2 ^ 99 := by linarith only [ev, bSd, tiny', hq]
  have v2 : |(-S * d + d) - d * (1 - q * q)| ≤ q / 2 ^ 99 := by
    rw [show (-S * d + d) - d * (1 - q * q) = -(d * (S - q * q)) by ring, abs_neg]
    have eS' : |S - q * q| ≤ 1 / 2 ^ 67 := by linarith only [eS, hqq]
    exact (am_mul hd eS').trans (by linarith only [hq])
  -- the arctangent at `q + d`
  have d1 : |d / (1 + q ^ 2) - d * (1 - q * q)| ≤ q / 2 ^ 78 := by
    have hD : (0 : ℝ) < 1 + q ^ 2 := by positivity
    rw [show d / (1 + q ^ 2) - d * (1 - q * q) = d * (q * q * (q * q)) / (1 + q ^ 2) by
      field_simp; ring, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have t : |q * q * (q * q)| ≤ 1 / 2 ^ 31 := by
      rw [abs_of_nonneg (mul_nonneg hqq0 hqq0)]
      exact (mul_le_mul hqq hqq hqq0 (by norm_num)).trans (by norm_num)
    have t2 := am_mul hd t
    have t3 : 0 ≤ q * q ^ 2 := by positivity
    linarith only [t2, t3, hq]
  have hu : -1 < (q + d) * q := by
    have : 0 ≤ (q + d) * q := mul_nonneg (by linarith only [hda.1, hq]) hq.le
    linarith only [this]
  have a1 : |arctan (q + d) - arctan q - d / (1 + q ^ 2)| ≤ q / 2 ^ 78 := by
    rw [Mathri.Real.arctan_sub_eq hu, show q + d - q = d by ring]
    set D := 1 + (q + d) * q with hDd
    have hD1 : 1 ≤ D := by
      have : 0 ≤ (q + d) * q := mul_nonneg (by linarith only [hda.1, hq]) hq.le
      linarith only [this, hDd]
    have hD : 0 < D := by linarith only [hD1]
    have hw : |d / D| ≤ q / 2 ^ 48 := by
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left hD1 (show 0 ≤ q / 2 ^ 48 by positivity)
      linarith only [this, hd]
    have hw1 : |d / D| < 1 := by linarith only [hw, hq1]
    have ser := Mathri.Real.atan_series_err hw1 1
    rw [show ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * (d / D) ^ (2 * i + 1) / (2 * i + 1) = d / D by
      simp, pow_one] at ser
    have hw2 : (d / D) ^ 2 ≤ 1 / 2 ^ 96 := by
      rw [← sq_abs]
      have : |d / D| ≤ 1 / 2 ^ 48 := by linarith only [hw, hq1]
      exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num)
    have s1 : |arctan (d / D) - d / D| ≤ q / 2 ^ 140 := by
      refine ser.trans ?_
      rw [div_le_iff₀ (by linarith only [hw2])]
      have t := mul_le_mul hw hw2 (sq_nonneg _) (show 0 ≤ q / 2 ^ 48 by positivity)
      have t2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - (d / D) ^ 2 by
        linarith only [hw2]) (show 0 ≤ q / 2 ^ 140 by positivity)
      linarith only [t, t2, hq]
    have s2 : |d / D - d / (1 + q ^ 2)| ≤ q / 2 ^ 90 := by
      have hD' : (0 : ℝ) < 1 + q ^ 2 := by positivity
      have e : d / D - d / (1 + q ^ 2) = -(d * (d * q)) / (D * (1 + q ^ 2)) := by
        rw [div_sub_div _ _ hD.ne' hD'.ne', hDd]; ring
      rw [e, abs_div, abs_neg, abs_of_pos (mul_pos hD hD'), div_le_iff₀ (mul_pos hD hD')]
      have t1 := am_mul hd (am_mul hd hqa.le)
      have t2 : 1 ≤ D * (1 + q ^ 2) := by
        have := mul_le_mul hD1 (show 1 ≤ 1 + q ^ 2 by nlinarith only [hq]) (by norm_num) hD.le
        linarith only [this]
      have t3 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ q / 2 ^ 90 by positivity)
      have t4 : q / 2 ^ 48 * (q / 2 ^ 48 * q) ≤ q / 2 ^ 90 := by
        have := mul_le_mul_of_nonneg_left (show q * q ≤ 1 by linarith only [hqq]) hq.le
        linarith only [this, hq]
      linarith only [t1, t3, t4]
    have := abs_sub_le (arctan (d / D)) (d / D) (d / (1 + q ^ 2))
    linarith only [this, s1, s2, hq]
  have ser := am_series hz
  rw [hqa] at ser
  have eP : |q * (q * q) * amPe (q * q) - T * P| ≤ q * (q * q) / 2 ^ 49 + q / 2 ^ 390 := by
    have t := abs_sub_le (T * P) (arctan q - q) (q * (q * q) * amPe (q * q))
    rw [abs_sub_comm]
    have s' : |arctan q - q - q * (q * q) * amPe (q * q)| ≤ q * (q * q) / 2 ^ 60 := by
      rw [sub_sub]; exact ser
    linarith only [t, hTP, s', tiny, q30]
  have bTPv : |T * P + v| ≤ q / 2 ^ 17 := by
    have t := abs_add_le (T * P) v
    linarith only [t, hTPb, bv, q3, tiny, hq]
  have eL' : |L - (T * P + v)| ≤ q / 2 ^ 68 := by linarith only [eL, bTPv, tiny', hq]
  have bL : |L| ≤ q / 2 ^ 16 * (3 / 4) := by
    have := abs_sub_abs_le_abs_sub L (T * P + v)
    linarith only [this, eL', bTPv, hq]
  have main : |q + L - arctan (q + d)| ≤ q / 2 ^ 64 * (3 / 4) := by
    have k1 := abs_le.1 eL'
    have k2 := abs_le.1 v1
    have k3 := abs_le.1 v2
    have k4 := abs_le.1 d1
    have k5 := abs_le.1 a1
    have k6 := abs_le.1 eP
    have k7 := abs_le.1 ser
    rw [abs_le]
    constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, k6.1,
      k6.2, k7.1, k7.2, q3, q30, hq]
  have hA : q * (3 / 4) ≤ arctan (q + d) := by
    have x0 : 0 ≤ q + d := by linarith only [hda.1, hq]
    have x1 : q + d ≤ 1 / 200 := by linarith only [hda.2, hq1, hq]
    have := Mathri.Real.div_one_add_sq_le_arctan x0
    refine le_trans ?_ this
    rw [le_div_iff₀ (by positivity)]
    have x2 : (q + d) ^ 2 ≤ 1 / 100 := by
      exact (pow_le_pow_left₀ x0 x1 2).trans (by norm_num)
    have t := mul_le_mul_of_nonneg_left x2 (show 0 ≤ q * (3 / 4) by positivity)
    linarith only [t, hda.1, hq]
  exact ⟨by linarith only [main, hA], by linarith only [bL, hA]⟩

end Mathri.Atan
