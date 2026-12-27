/-
The real-number bounds of `Mathri.Atan.F64.AnyMode.KernelErr`, `KernelTab` and `KernelRed` with the
FMAs of the kernel that do not cancel replaced by a product and a sum: each errs by an ulp of the
product more.
-/
module

public import Mathri.Atan.F64.AnyMode.KernelErr
import Mathri.Atan.F64.CR.XKerR

@[expose] public section

namespace Mathri.Atan

open _root_.Real

set_option exponentiation.threshold 2000

/-- A rounded value `x` of `z`, `|z| ≤ b`: its error. -/
private theorem am_err {x z b : ℝ} (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000) (hz : |z| ≤ b) :
    |x - z| ≤ b / 2 ^ 52 + 1 / 2 ^ 1000 := by
  linarith only [h, hz]

/-- **The polynomial**: `P` against `amPe(z²)`. -/
theorem anfk_poly {z S S2 a9 a5 P C3 C5 C7 C9 : ℝ} (hz : |z| ≤ 1 / 250)
    (hc3 : |C3 - -1 / 3| ≤ 1 / 2 ^ 55) (hc5 : |C5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc7 : |C7 - -1 / 7| ≤ 1 / 2 ^ 55) (hc9 : |C9 - 1 / 9| ≤ 1 / 2 ^ 55)
    (eS : |S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eS2 : |S2 - S * S| ≤ |S * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e9 : |a9 - (S * C9 + C7)| ≤ |S * C9 + C7| / 2 ^ 52 + |S * C9| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000)
    (e5 : |a5 - (S * C5 + C3)| ≤ |S * C5 + C3| / 2 ^ 52 + |S * C5| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000)
    (eP : |P - (S2 * a9 + a5)| ≤ |S2 * a9 + a5| / 2 ^ 52 + |S2 * a9| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000) :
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
  have p9 : |S * C9| ≤ 1 / 2 ^ 16 := (am_mul hSa c9).trans (by norm_num)
  have p5 : |S * C5| ≤ 1 / 2 ^ 16 := (am_mul hSa c5).trans (by norm_num)
  have a9b : |a9| ≤ 17 / 100 := by
    have := abs_sub_abs_le_abs_sub a9 (S * C9 + C7)
    linarith only [this, e9, b9, p9]
  have a5b : |a5| ≤ 3402 / 10000 := by
    have := abs_sub_abs_le_abs_sub a5 (S * C5 + C3)
    linarith only [this, e5, b5, p5]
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
    linarith only [this, k1, e5, b5, p5]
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
      linarith only [this, k1, e9, b9, p9]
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
    linarith only [this, k1, eP, bP2, b29]
  · have := abs_sub_abs_le_abs_sub P (S2 * a9 + a5)
    linarith only [this, eP, bP2, b29]

/-- **The Taylor branch**: `q + L` against `arctan (q + d)`. -/
theorem anfk_taylor {q d S T P v L : ℝ} (hq0 : 1 / 2 ^ 500 ≤ q) (hq1 : q ≤ 129 / 32768)
    (hd : |d| ≤ q / 2 ^ 48)
    (eS : |S - q * q| ≤ |q * q| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eT : |T - q * S| ≤ |q * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hP : |P - amPe (q * q)| ≤ 1 / 2 ^ 51) (hPb : |P| ≤ 35 / 100)
    (ev : |v - (-S * d + d)| ≤ |-S * d + d| / 2 ^ 52 + |-S * d| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000)
    (eL : |L - (T * P + v)| ≤ |T * P + v| / 2 ^ 52 + |T * P| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000) :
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
  have pSd : |-S * d| ≤ q / 2 ^ 60 :=
    (am_mul (show |-S| ≤ 1 / 60000 by rwa [abs_neg]) hd).trans (by linarith only [hq])
  have bv : |v| ≤ q / 2 ^ 47 := by
    have := abs_sub_abs_le_abs_sub v (-S * d + d)
    linarith only [this, ev, bSd, pSd, tiny', hq]
  have v1 : |v - (-S * d + d)| ≤ q / 2 ^ 99 := by linarith only [ev, bSd, pSd, tiny', hq]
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
  have pTP : |T * P| ≤ q / 2 ^ 17 * (3 / 4) := by
    linarith only [hTPb, q3, tiny, hq]
  have eL' : |L - (T * P + v)| ≤ q / 2 ^ 68 := by linarith only [eL, bTPv, pTP, tiny', hq]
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

/-- **The reduction.** -/
theorem anfk_red {q d t dh c dl R zh r1 r1' res : ℝ} (hq0 : 129 / 32768 ≤ q) (hq1 : q < 255)
    (hQt : |q - t| ≤ q / 2 ^ 7) (ht0 : 1 / 256 < t) (ht1 : t ≤ 256) (hd : |d| ≤ q / 2 ^ 48)
    (edh : |dh - (q * t + 1)| ≤ |q * t + 1| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ec : |c - (q * t + (1 - dh))| ≤ |q * t + (1 - dh)| / 2 ^ 52 + 1 / 2 ^ 1000)
    (edl : |dl - (d * t + c)| ≤ |d * t + c| / 2 ^ 52 + |d * t| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000)
    (eR : |R - 1 / dh| ≤ |1 / dh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ez : |zh - (q - t) * R| ≤ |(q - t) * R| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e1 : |r1 - (-zh * dh + (q - t))| ≤ |-zh * dh + (q - t)| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e1' : |r1' - (r1 + d)| ≤ |r1 + d| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er : |res - (-zh * dl + r1')| ≤ |-zh * dl + r1'| / 2 ^ 52 + |-zh * dl| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000) :
    |zh - (q - t) / (1 + q * t)| ≤ |(q - t) / (1 + q * t)| / 2 ^ 50 + 1 / 2 ^ 200 ∧
      |(q + d - t) / (1 + (q + d) * t) - zh| ≤ 11 / 10 * arctan q / 2 ^ 48 ∧
      |zh + R * res - (q + d - t) / (1 + (q + d) * t)| ≤ arctan q / 2 ^ 92 := by
  have hq : 0 < q := by linarith only [hq0]
  have ht : 0 < t := by linarith only [ht0]
  obtain ⟨n, hn⟩ : ∃ n, n = q - t := ⟨_, rfl⟩
  rw [← hn] at ez e1 hQt ⊢
  obtain ⟨D0, hD0⟩ : ∃ D0, D0 = q * t + 1 := ⟨_, rfl⟩
  rw [← hD0] at edh
  rw [show q * t + (1 - dh) = D0 - dh by rw [hD0]; ring] at ec
  rw [show 1 + q * t = D0 by rw [hD0]; ring,
    show 1 + (q + d) * t = D0 + d * t by rw [hD0]; ring, show q + d - t = n + d by rw [hn]; ring]
  have hqt : 0 < q * t := mul_pos hq ht
  have D01 : 1 ≤ D0 := by linarith only [hqt, hD0]
  have D0p : 0 < D0 := by linarith only [D01]
  have D0m : D0 ≤ 2 ^ 17 := by
    have := mul_le_mul (le_of_lt hq1) ht1 ht.le (by norm_num)
    linarith only [this, hD0]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ D0 / 2 ^ 900 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900) (by gcongr)
  -- the arctangent at `q`
  have hA := Mathri.Real.div_one_add_sq_le_arctan hq.le
  have q2 : (0 : ℝ) < 1 + q ^ 2 := by positivity
  have qA : q ≤ arctan q * (1 + q ^ 2) := (div_le_iff₀ q2).1 hA
  have A0 : 1 / 2 ^ 9 ≤ arctan q := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ q2]
    have k : q ^ 2 ≤ 255 * q := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hq1.le hq.le
    linarith only [k, hq0]
  have Ap : 0 < arctan q := lt_of_lt_of_le (by positivity) A0
  obtain ⟨t1, t2⟩ := abs_le.1 hQt
  rw [hn] at t1 t2
  have tq : 127 / 128 * q ≤ t := by linarith only [t2]
  have D0q : 127 / 128 * (1 + q ^ 2) ≤ D0 := by
    have := mul_le_mul_of_nonneg_left tq hq.le
    rw [hD0]; linarith only [this]
  have qD : q / D0 ≤ 128 / 127 * arctan q := by
    rw [div_le_iff₀ D0p]
    have := mul_le_mul_of_nonneg_left D0q Ap.le
    linarith only [this, qA]
  -- `h0 = n/D0`
  set h0 := n / D0 with h0d
  have nh : n = h0 * D0 := by rw [h0d, div_mul_cancel₀ _ D0p.ne']
  have h0A : |h0| ≤ arctan q / 127 := by
    rw [h0d, abs_div, abs_of_pos D0p, div_le_iff₀ D0p]
    have k := (div_le_iff₀ D0p).1 qD
    linarith only [k, hQt]
  have h0s : |h0| ≤ 1 / 250 := by
    have k := (Mathri.Atan.kx_Hb hq (show |q - t| ≤ q / 2 ^ 7 by rw [← hn]; exact hQt)).2
    rw [← hn, show 1 + q * t = D0 by rw [hD0]; ring, ← h0d] at k
    exact k.trans (by norm_num)
  -- `dh`, `dl`
  have hd' := abs_le.1 hd
  have dt : |d * t| ≤ D0 / 2 ^ 48 := by
    have := am_mul hd (abs_of_pos ht).le
    refine this.trans ?_
    rw [div_mul_eq_mul_div]; gcongr; linarith only [hD0]
  have D0a : |D0| = D0 := abs_of_pos D0p
  have edh' : |dh - D0| ≤ D0 / 2 ^ 52 + 1 / 2 ^ 1000 := am_err edh D0a.le
  have ddh : |D0 - dh| ≤ D0 / 2 ^ 51 := by
    rw [abs_sub_comm]; linarith only [edh', tiny, D0p]
  have dhl : D0 * (1 - 1 / 2 ^ 51) ≤ dh := by
    have := (abs_le.1 ddh).2; linarith only [this]
  have dhu : dh ≤ D0 * (1 + 1 / 2 ^ 51) := by
    have := (abs_le.1 ddh).1; linarith only [this]
  have dhp : 0 < dh := lt_of_lt_of_le (by linarith only [D0p]) dhl
  have dh1 : 1 / 2 ≤ dh := by linarith only [dhl, D01]
  have ec' : |c - (D0 - dh)| ≤ D0 / 2 ^ 102 := by
    have := am_err ec ddh
    have tc : (1 : ℝ) / 2 ^ 1000 ≤ D0 / 2 ^ 104 := le_trans (by norm_num :
      (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 104) (by gcongr)
    linarith only [this, tc, D0p]
  have cb : |c| ≤ D0 / 2 ^ 48 := by
    have := abs_sub_abs_le_abs_sub c (D0 - dh)
    linarith only [this, ec', ddh, D0p]
  have bdc : |d * t + c| ≤ D0 / 2 ^ 47 := by
    have := abs_add_le (d * t) c
    linarith only [this, dt, cb]
  have edl' : |dl - (d * t + c)| ≤ D0 / 2 ^ 99 + D0 / 2 ^ 99 + 1 / 2 ^ 1000 := by
    linarith only [edl, bdc, dt, D0p]
  have dlD : |dh + dl - (D0 + d * t)| ≤ D0 / 2 ^ 97 := by
    rw [show dh + dl - (D0 + d * t) = (c - (D0 - dh)) + (dl - (d * t + c)) by ring]
    have := abs_add_le (c - (D0 - dh)) (dl - (d * t + c))
    linarith only [this, ec', edl', tiny, D0p]
  have dlb : |dl| ≤ D0 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub dl (d * t + c)
    linarith only [this, edl', bdc, tiny, D0p]
  -- `R`
  have Rdh : |R * dh - 1| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 980 := by
    have a1 : |1 / dh| = 1 / dh := abs_of_pos (by positivity)
    rw [a1] at eR
    have e : R * dh - 1 = (R - 1 / dh) * dh := by field_simp
    rw [e, abs_mul, abs_of_pos dhp]
    have := mul_le_mul_of_nonneg_right eR dhp.le
    refine this.trans ?_
    have e2 : (1 / dh / 2 ^ 52 + 1 / 2 ^ 1000) * dh = 1 / 2 ^ 52 + dh / 2 ^ 1000 := by
      field_simp
    have dh20 : dh ≤ 2 ^ 20 := by linarith only [dhu, D0m]
    have : dh / 2 ^ 1000 ≤ 1 / 2 ^ 980 := by
      refine le_trans (div_le_div_of_nonneg_right dh20 (by positivity)) (by norm_num)
    linarith only [e2, this]
  have RD0 : |R * D0 - 1| ≤ 101 / 100 / 2 ^ 51 := by
    obtain ⟨r1, r2⟩ := abs_le.1 Rdh
    obtain ⟨s1, s2⟩ := abs_le.1 ddh
    have e : (R * D0 - 1) * dh = (R * dh - 1) * D0 + (D0 - dh) := by ring
    have k : |(R * D0 - 1) * dh| ≤ D0 * (1 / 2 ^ 51 + 1 / 2 ^ 890) := by
      rw [e]
      have t := abs_add_le ((R * dh - 1) * D0) (D0 - dh)
      have t2 := am_mul Rdh D0a.le
      have s := abs_sub_comm D0 dh
      linarith only [t, t2, s, edh', tiny, D0p]
    rw [abs_mul, abs_of_pos dhp] at k
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) dhp
    have := mul_le_mul_of_nonneg_left dhl (show (0 : ℝ) ≤ 101 / 100 / 2 ^ 51 by positivity)
    linarith only [this, k, ‹101 / 100 / 2 ^ 51 * dh < |R * D0 - 1| * dh›, D0p]
  have Rb : |R| ≤ 101 / 100 / D0 := by
    rw [le_div_iff₀ D0p, ← D0a, ← abs_mul]
    have := abs_sub_abs_le_abs_sub (R * D0) 1
    rw [abs_one] at this
    linarith only [this, RD0]
  -- `zh`
  have nR : |n * R - h0| ≤ |h0| * (101 / 100 / 2 ^ 51) := by
    rw [show n * R - h0 = h0 * (R * D0 - 1) by rw [nh]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left RD0 (abs_nonneg _)
  have bnR : |(q - t) * R| ≤ |h0| * (1 + 1 / 2 ^ 50) := by
    rw [← hn]
    have := abs_sub_abs_le_abs_sub (n * R) h0
    have h00 := abs_nonneg h0
    linarith only [this, nR, h00]
  rw [← hn] at bnR
  have ez' : |zh - h0| ≤ |h0| / 2 ^ 50 + 1 / 2 ^ 999 := by
    have := am_err ez bnR
    have t := abs_sub_le zh (n * R) h0
    have h00 := abs_nonneg h0
    linarith only [this, t, nR, h00]
  have zhb : |zh| ≤ arctan q / 126 := by
    have := abs_sub_abs_le_abs_sub zh h0
    linarith only [this, ez', h0A, A0]
  -- `H` against `h0`
  have Dp : 0 < D0 + d * t := by
    have := (abs_le.1 dt).1; linarith only [this, D0p]
  have Hh0 : |(n + d) / (D0 + d * t) - h0| ≤ 101 / 100 * arctan q / 2 ^ 48 := by
    have e : (n + d) / (D0 + d * t) - h0 = d * (1 + t ^ 2) / ((D0 + d * t) * D0) := by
      rw [h0d, div_sub_div _ _ Dp.ne' D0p.ne',
        show (n + d) * D0 - (D0 + d * t) * n = d * (1 + t ^ 2) by rw [hD0, hn]; ring]
    have t2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [e, abs_div, abs_mul, abs_of_pos t2, abs_of_pos (mul_pos Dp D0p),
      div_le_iff₀ (mul_pos Dp D0p)]
    -- `(1 + t²)(1 + q²) = D0² + n²`
    have id1 : (1 + t ^ 2) * (1 + q ^ 2) = D0 ^ 2 + n ^ 2 := by rw [hD0, hn]; ring
    have n2 : n ^ 2 ≤ D0 ^ 2 / 1000 := by
      have k : |n| ≤ D0 / 250 := by
        rw [nh, abs_mul, D0a]
        have := mul_le_mul_of_nonneg_right h0s D0p.le
        linarith only [this]
      have := pow_le_pow_left₀ (abs_nonneg _) k 2
      rw [sq_abs] at this
      have d2 : 0 ≤ D0 ^ 2 := sq_nonneg _
      linarith only [this, d2]
    have k1 : q * (1 + t ^ 2) ≤ arctan q * (D0 ^ 2 * (1001 / 1000)) := by
      have := mul_le_mul_of_nonneg_right qA t2.le
      have i : arctan q * (1 + q ^ 2) * (1 + t ^ 2) = arctan q * (D0 ^ 2 + n ^ 2) := by
        rw [← id1]; ring
      have m := mul_le_mul_of_nonneg_left n2 Ap.le
      linarith only [this, i, m]
    have k2 : D0 * (1 - 1 / 2 ^ 48) ≤ D0 + d * t := by
      have := (abs_le.1 dt).1; linarith only [this]
    have k3 := mul_le_mul_of_nonneg_right hd t2.le
    have k4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k2 D0p.le)
      (show 0 ≤ 101 / 100 * arctan q / 2 ^ 48 by positivity)
    have k5 : 0 ≤ arctan q * D0 ^ 2 := mul_nonneg Ap.le (sq_nonneg _)
    linarith only [k1, k3, k4, k5]
  have Hz : |(n + d) / (D0 + d * t) - zh| ≤ 11 / 10 * arctan q / 2 ^ 48 := by
    have t1 := abs_sub_le ((n + d) / (D0 + d * t)) h0 zh
    rw [abs_sub_comm h0 zh] at t1
    linarith only [t1, Hh0, ez', h0A, A0]
  refine ⟨?_, Hz, ?_⟩
  · have : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [ez', this]
  -- the residual
  have na : |n| = |h0| * D0 := by rw [nh, abs_mul, D0a]
  have zdh : |-zh * dh + n| ≤ |n| / 2 ^ 49 + D0 / 2 ^ 900 := by
    have e : -zh * dh + n = -((zh - n * R) * dh + n * (R * dh - 1)) := by ring
    have bz : |zh - n * R| ≤ |h0| / 2 ^ 51 + 1 / 2 ^ 1000 := by
      refine le_trans (am_err ez bnR) ?_
      have h00 := abs_nonneg h0
      linarith only [h00]
    have k1 := am_mul bz (abs_of_pos dhp).le
    have k2 := am_mul (le_refl |n|) Rdh
    have k3 : (|h0| / 2 ^ 51 + 1 / 2 ^ 1000) * dh ≤ |n| / 2 ^ 50 + D0 / 2 ^ 900 := by
      have h00 := abs_nonneg h0
      have := mul_le_mul_of_nonneg_left dhu
        (show 0 ≤ |h0| / 2 ^ 51 + 1 / 2 ^ 1000 by positivity)
      have d1 : D0 / 2 ^ 999 ≤ D0 / 2 ^ 900 := by gcongr <;> norm_num
      have m : 0 ≤ |h0| * D0 := mul_nonneg h00 D0p.le
      linarith only [this, d1, m, na, D0p]
    rw [e, abs_neg]
    have t := abs_add_le ((zh - n * R) * dh) (n * (R * dh - 1))
    have n0 := abs_nonneg n
    linarith only [t, k1, k2, k3, n0]
  have n0 := abs_nonneg n
  have r1b : |r1 - (-zh * dh + n)| ≤ |n| / 2 ^ 101 + D0 / 2 ^ 899 := by
    have := am_err e1 zdh
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [this, d1, tiny, n0]
  have br1 : |r1 + d| ≤ |n| / 2 ^ 48 + |d| + D0 / 2 ^ 890 := by
    have t := abs_add_le r1 d
    have t2 := abs_sub_abs_le_abs_sub r1 (-zh * dh + n)
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [t, t2, r1b, zdh, n0, d1]
  have r1b' : |r1' - (r1 + d)| ≤ |n| / 2 ^ 100 + |d| / 2 ^ 52 + D0 / 2 ^ 899 := by
    have := am_err e1' br1
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [this, d1, tiny]
  have zdl : |-zh * dl| ≤ |n| / 2 ^ 45 + D0 / 2 ^ 900 := by
    have bz : |zh| ≤ |h0| * 2 + 1 / 2 ^ 999 := by
      have := abs_sub_abs_le_abs_sub zh h0
      have h00 := abs_nonneg h0
      linarith only [this, ez', h00]
    have := am_mul (show |-zh| ≤ |h0| * 2 + 1 / 2 ^ 999 by rwa [abs_neg]) dlb
    refine this.trans ?_
    have d1 : D0 / 2 ^ 1047 ≤ D0 / 2 ^ 900 := by gcongr <;> norm_num
    linarith only [d1, na]
  have zdl' : |-zh * dl + r1'| ≤ |n| / 2 ^ 44 + 2 * |d| + D0 / 2 ^ 880 := by
    have t := abs_add_le (-zh * dl) r1'
    have t2 := abs_sub_abs_le_abs_sub r1' (r1 + d)
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    have d0 := abs_nonneg d
    linarith only [t, t2, zdl, r1b', br1, n0, d0, d1]
  have rb : |res - (-zh * dl + r1')| ≤ |n| / 2 ^ 95 + |d| / 2 ^ 51 + D0 / 2 ^ 899 := by
    have : |res - (-zh * dl + r1')| ≤ (|n| / 2 ^ 44 + 2 * |d| + D0 / 2 ^ 880) / 2 ^ 52 +
        (|n| / 2 ^ 45 + D0 / 2 ^ 900) * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000 := by
      linarith only [er, zdl, zdl']
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [this, d1, tiny, abs_nonneg n, abs_nonneg d, D0p]
  obtain ⟨e, he⟩ : ∃ e, e = res - (n + d - zh * (dh + dl)) := ⟨_, rfl⟩
  have eb : |e| ≤ |n| / 2 ^ 94 + |d| / 2 ^ 49 + D0 / 2 ^ 870 := by
    have e2 : e = (res - (-zh * dl + r1')) + (r1' - (r1 + d)) + (r1 - (-zh * dh + n)) := by
      rw [he]; ring
    rw [e2]
    have t1 := abs_add_le (res - (-zh * dl + r1') + (r1' - (r1 + d))) (r1 - (-zh * dh + n))
    have t2 := abs_add_le (res - (-zh * dl + r1')) (r1' - (r1 + d))
    have d0 := abs_nonneg d
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [t1, t2, rb, r1b', r1b, n0, d0, d1]
  -- the sum `zh + R·res`
  obtain ⟨H, hH⟩ : ∃ H, H = (n + d) / (D0 + d * t) := ⟨_, rfl⟩
  rw [← hH] at Hz ⊢
  have HD : H * (D0 + d * t) = n + d := by rw [hH, div_mul_cancel₀ _ Dp.ne']
  have key : zh + R * res - H = (R * (D0 + d * t) - 1) * (H - zh) +
      R * zh * ((D0 + d * t) - (dh + dl)) + R * e := by
    have : res = n + d - zh * (dh + dl) + e := by rw [he]; ring
    rw [this, ← HD]; ring
  have RD : |R * (D0 + d * t) - 1| ≤ 1 / 2 ^ 47 := by
    rw [show R * (D0 + d * t) - 1 = (R * D0 - 1) + R * (d * t) by ring]
    have t1 := abs_add_le (R * D0 - 1) (R * (d * t))
    have t2 := am_mul Rb dt
    have e3 : 101 / 100 / D0 * (D0 / 2 ^ 48) = 101 / 100 / 2 ^ 48 := by field_simp
    linarith only [t1, t2, e3, RD0]
  have m1 := am_mul RD Hz
  have m2 : |R * zh * ((D0 + d * t) - (dh + dl))| ≤ arctan q / 2 ^ 102 := by
    have t1 := am_mul (am_mul Rb zhb) (show |(D0 + d * t) - (dh + dl)| ≤ D0 / 2 ^ 97 by
      rwa [abs_sub_comm])
    have e3 : 101 / 100 / D0 * (arctan q / 126) * (D0 / 2 ^ 97) =
        101 / 100 / 126 * arctan q / 2 ^ 97 := by field_simp
    linarith only [t1, e3, Ap]
  have m3 : |R * e| ≤ arctan q / 2 ^ 94 * (3 / 2) := by
    have t1 := am_mul Rb eb
    have e3 : 101 / 100 / D0 * (|n| / 2 ^ 94 + |d| / 2 ^ 49 + D0 / 2 ^ 870) =
        101 / 100 * (|h0| / 2 ^ 94 + |d| / D0 / 2 ^ 49 + 1 / 2 ^ 870) := by
      rw [na]; field_simp
    have dD : |d| / D0 ≤ q / D0 / 2 ^ 48 := by
      rw [div_right_comm q]; exact div_le_div_of_nonneg_right hd D0p.le
    linarith only [t1, e3, dD, qD, h0A, A0]
  rw [key]
  have t1 := abs_add_le ((R * (D0 + d * t) - 1) * (H - zh) +
    R * zh * ((D0 + d * t) - (dh + dl))) (R * e)
  have t2 := abs_add_le ((R * (D0 + d * t) - 1) * (H - zh))
    (R * zh * ((D0 + d * t) - (dh + dl)))
  linarith only [t1, t2, m1, m2, m3, Ap]

/-- **The sum**: `s + L` against `arctan (q + d)`. -/
theorem anfk_tail {q d t R zh res S T P th tl r r2 s es e L : ℝ} (hq0 : 129 / 32768 ≤ q)
    (hQt : |q - t| ≤ q / 2 ^ 7) (ht0 : 1 / 256 < t) (hd : |d| ≤ q / 2 ^ 48)
    (hTab : |th + tl - arctan t| ≤ arctan t / 2 ^ 100) (hTl : |tl| ≤ th / 2 ^ 52)
    (hz : |zh - (q - t) / (1 + q * t)| ≤ |(q - t) / (1 + q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hHz : |(q + d - t) / (1 + (q + d) * t) - zh| ≤ 11 / 10 * arctan q / 2 ^ 48)
    (hzz : |zh + R * res - (q + d - t) / (1 + (q + d) * t)| ≤ arctan q / 2 ^ 92)
    (eS : |S - zh * zh| ≤ |zh * zh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eT : |T - zh * S| ≤ |zh * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hP : |P - amPe (zh * zh)| ≤ 1 / 2 ^ 51) (hPb : |P| ≤ 35 / 100)
    (er : |r - (R * res + tl)| ≤ |R * res + tl| / 2 ^ 52 + |R * res| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000)
    (er2 : |r2 - (T * P + r)| ≤ |T * P + r| / 2 ^ 52 + |T * P| * (1001 / 1000) / 2 ^ 52 + 1 / 2 ^ 1000)
    (es0 : |s - (th + zh)| ≤ |th + zh| / 2 ^ 52 + 1 / 2 ^ 1000) (hes : es = th - s)
    (ee : |e - (es + zh)| ≤ |es + zh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eL : |L - (r2 + e)| ≤ |r2 + e| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |s + L - arctan (q + d)| ≤ arctan (q + d) / 2 ^ 63 ∧ |L| ≤ arctan (q + d) / 2 ^ 16 := by
  have hq : 0 < q := by linarith only [hq0]
  have ht : 0 < t := by linarith only [ht0]
  obtain ⟨-, -, hzT, -, A0, A1⟩ := Mathri.Atan.kx_pre hq0 hQt hTab hTl hz
  obtain ⟨hHA, hH1⟩ := Mathri.Atan.kx_Hb hq hQt
  obtain ⟨h0, h0d⟩ : ∃ h0, h0 = (q - t) / (1 + q * t) := ⟨_, rfl⟩
  rw [← h0d] at hz hHA hH1
  have zhs : |zh| ≤ 1 / 250 := by
    have := abs_sub_abs_le_abs_sub zh h0
    have : |zh| ≤ 51 / 100 / 2 ^ 7 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
      linarith only [this, hz, hH1]
    exact this.trans (by norm_num)
  have Ap : 0 < arctan q := lt_of_lt_of_le (by positivity) A0
  have zhA : |zh| ≤ arctan q / 120 := by
    have := abs_sub_abs_le_abs_sub zh h0
    have h00 := abs_nonneg h0
    linarith only [this, hz, hHA, A0]
  obtain ⟨hTP, hTPb⟩ := amk_TP zhs eS eT hP hPb
  have zz : zh * zh ≤ 1 / 62500 := by
    rw [← abs_mul_abs_self zh]
    exact (mul_le_mul zhs zhs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have z3 : |zh| * (zh * zh) ≤ arctan q / 2 ^ 22 := by
    have := mul_le_mul zhA zz (mul_self_nonneg _) (by positivity)
    linarith only [this, Ap]
  have z30 : 0 ≤ |zh| * (zh * zh) := mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
  have tiny : (1 : ℝ) / 2 ^ 990 ≤ arctan q / 2 ^ 200 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 9 / 2 ^ 200)
      (div_le_div_of_nonneg_right A0 (by positivity))
  have tiny' : (1 : ℝ) / 2 ^ 1000 ≤ arctan q / 2 ^ 200 := le_trans (by norm_num) tiny
  have one100 : (1 : ℝ) / 2 ^ 100 ≤ arctan q / 2 ^ 91 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 9 / 2 ^ 91)
      (div_le_div_of_nonneg_right A0 (by positivity))
  -- the table
  have At : arctan t ≤ 8 / 5 := by
    have := arctan_lt_pi_div_two t
    linarith only [this, pi_lt_d2]
  have At0 : 0 ≤ arctan t := arctan_nonneg.2 ht.le
  have tab : |th + tl - arctan t| ≤ 8 / 5 / 2 ^ 100 := by linarith only [hTab, At]
  have thb : |th| ≤ 17 / 10 := by
    have h1 := abs_le.1 tab
    have h2 := abs_le.1 hTl
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, At, At0]
  have tlb : |tl| ≤ 2 / 2 ^ 52 := by
    have := le_abs_self th; linarith only [hTl, this, thb]
  -- `R·res`, `r`, `r2`
  obtain ⟨H, hH⟩ : ∃ H, H = (q + d - t) / (1 + (q + d) * t) := ⟨_, rfl⟩
  rw [← hH] at hHz hzz
  have Rr : |R * res| ≤ arctan q * (12 / 10) / 2 ^ 48 := by
    rw [show R * res = (zh + R * res - H) + (H - zh) by ring]
    have := abs_add_le (zh + R * res - H) (H - zh)
    linarith only [this, hzz, hHz, Ap]
  have one51 : (2 : ℝ) / 2 ^ 52 ≤ arctan q / 2 ^ 42 :=
    le_trans (by norm_num : (2 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 9 / 2 ^ 42)
      (div_le_div_of_nonneg_right A0 (by positivity))
  have br : |R * res + tl| ≤ arctan q / 2 ^ 41 := by
    have := abs_add_le (R * res) tl
    linarith only [this, Rr, tlb, one51, Ap]
  have er' : |r - (R * res + tl)| ≤ arctan q / 2 ^ 92 := by
    linarith only [er, br, Rr, tiny', Ap]
  have rb : |r| ≤ arctan q / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub r (R * res + tl)
    linarith only [this, er', br, Ap]
  have bTP : |T * P + r| ≤ arctan q / 2 ^ 23 := by
    have := abs_add_le (T * P) r
    linarith only [this, hTPb, z3, tiny, rb, Ap]
  have er2' : |r2 - (T * P + r)| ≤ arctan q / 2 ^ 74 := by
    linarith only [er2, bTP, hTPb, z3, tiny, tiny', Ap]
  have r2b : |r2| ≤ arctan q / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub r2 (T * P + r)
    linarith only [this, er2', bTP, Ap]
  -- Fast2Sum
  have tz : |th + zh| ≤ 2 := by
    have := abs_add_le th zh
    linarith only [this, thb, zhs]
  have es1 : |es + zh| ≤ 3 / 2 ^ 52 := by
    rw [hes, show th - s + zh = -(s - (th + zh)) by ring, abs_neg]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [es0, tz, this]
  have ee' : |e - (es + zh)| ≤ 1 / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 102 := by norm_num
    linarith only [ee, es1, this]
  have eb : |e| ≤ 4 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub e (es + zh)
    have h2 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [this, ee', es1, h2]
  have one49 : (4 : ℝ) / 2 ^ 52 ≤ arctan q / 2 ^ 40 :=
    le_trans (by norm_num : (4 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 9 / 2 ^ 40)
      (div_le_div_of_nonneg_right A0 (by positivity))
  have br2e : |r2 + e| ≤ arctan q / 2 ^ 21 := by
    have := abs_add_le r2 e
    linarith only [this, r2b, eb, one49, Ap]
  have eL' : |L - (r2 + e)| ≤ arctan q / 2 ^ 72 := by
    linarith only [eL, br2e, tiny', Ap]
  have Lb : |L| ≤ arctan q / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub L (r2 + e)
    linarith only [this, eL', br2e, Ap]
  -- the arctangent
  have dt : -1 < (q + d) * t := by
    have hd' := (abs_le.1 hd).1
    have : 0 ≤ (q + d) * t := mul_nonneg (by linarith only [hd', hq]) ht.le
    linarith only [this]
  have At' : arctan (q + d) = arctan t + arctan H := by
    have := Mathri.Real.arctan_sub_eq dt
    rw [← hH] at this; linarith only [this]
  have Hs : |H| ≤ 1 / 249 := by
    have := abs_sub_abs_le_abs_sub H zh
    have A8 : 11 / 10 * arctan q / 2 ^ 48 ≤ 1 / 2 ^ 40 := by linarith only [A1]
    have : |H| ≤ 1 / 250 + 1 / 2 ^ 40 := by linarith only [this, hHz, A8, zhs]
    exact this.trans (by norm_num)
  have pert : |arctan H - arctan zh - (H - zh)| ≤ |H - zh| / 59000 := by
    have hp : |H * zh| ≤ 1 / 249 * (1 / 250) := am_mul Hs zhs
    have hp' := abs_le.1 hp
    have hD : 0 < 1 + H * zh := by linarith only [hp'.1]
    rw [Mathri.Real.arctan_sub_eq (by linarith only [hp'.1])]
    set w := (H - zh) / (1 + H * zh) with hw
    have wb : |w| ≤ |H - zh| * (101 / 100) := by
      rw [hw, abs_div, abs_of_pos hD, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left (show 100 / 101 ≤ 1 + H * zh by
        linarith only [hp'.1]) (abs_nonneg (H - zh))
      linarith only [this]
    have Hzs : |H - zh| ≤ 1 / 2 ^ 40 := by linarith only [hHz, A1]
    have w1 : |w| ≤ 1 / 2 ^ 39 := by linarith only [wb, Hzs]
    have ser := Mathri.Real.atan_series_err (show |w| < 1 by linarith only [w1]) 1
    rw [show ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * w ^ (2 * i + 1) / (2 * i + 1) = w by simp,
      pow_one] at ser
    have w2 : w ^ 2 ≤ 1 / 2 ^ 78 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) w1 2).trans (by norm_num)
    have s1 : |arctan w - w| ≤ |H - zh| / 2 ^ 60 := by
      refine ser.trans ?_
      rw [div_le_iff₀ (by linarith only [w2])]
      have k := mul_le_mul wb w2 (sq_nonneg _) (by positivity)
      have k2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - w ^ 2 by linarith only [w2])
        (show 0 ≤ |H - zh| / 2 ^ 60 by positivity)
      have := abs_nonneg (H - zh)
      linarith only [k, k2, this]
    have s2 : |w - (H - zh)| ≤ |H - zh| / 59000 * (99 / 100) := by
      have e3 : w - (H - zh) = -(w * (H * zh)) := by
        have : w * (1 + H * zh) = H - zh := by rw [hw, div_mul_cancel₀ _ hD.ne']
        linear_combination this
      rw [e3, abs_neg]
      refine (am_mul wb hp).trans ?_
      have := abs_nonneg (H - zh)
      linarith only [this]
    have := abs_sub_le (arctan w) w (H - zh)
    have h0' := abs_nonneg (H - zh)
    linarith only [this, s1, s2, h0']
  have Ad : arctan q * (1 - 1 / 2 ^ 47) ≤ arctan (q + d) := by
    have hd' := abs_le.1 hd
    have qd : -1 < (q + d) * q := by
      have : 0 ≤ (q + d) * q := mul_nonneg (by linarith only [hd'.1, hq]) hq.le
      linarith only [this]
    have k := Mathri.Real.abs_arctan_sub_le qd
    rw [show q + d - q = d by ring] at k
    have hA := Mathri.Real.div_one_add_sq_le_arctan hq.le
    have q2 : (0 : ℝ) < 1 + q ^ 2 := by positivity
    have qA : q ≤ arctan q * (1 + q ^ 2) := (div_le_iff₀ q2).1 hA
    have D : 0 < 1 + (q + d) * q := by linarith only [qd]
    have k2 : |d| / (1 + (q + d) * q) ≤ arctan q / 2 ^ 47 := by
      rw [div_le_iff₀ D]
      have m : (1 + q ^ 2) / 2 ≤ 1 + (q + d) * q := by
        have := mul_le_mul_of_nonneg_right hd'.1 hq.le
        have q20 : 0 ≤ q * q := mul_self_nonneg q
        linarith only [this, q20]
      have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ arctan q / 2 ^ 47 by positivity)
      linarith only [m', qA, hd, hq]
    have := (abs_le.1 (k.trans k2)).1
    linarith only [this]
  have main : |s + L - arctan (q + d)| ≤ arctan q / 2 ^ 63 * (8 / 10) := by
    have zzH := abs_le.1 hzz
    have p := abs_le.1 pert
    have tab' : |th + tl - arctan t| ≤ 1 / 2 ^ 99 := by
      exact tab.trans (by norm_num)
    have k1 := abs_le.1 eL'
    have k2 := abs_le.1 er2'
    have k3 := abs_le.1 er'
    have k4 := abs_le.1 ee'
    have k5 := abs_le.1 hTP
    have k6 := abs_le.1 tab'
    have Hz' := hHz
    rw [At', abs_le]
    have one99 : (1 : ℝ) / 2 ^ 99 ≤ arctan q / 2 ^ 90 :=
      le_trans (by norm_num : (1 : ℝ) / 2 ^ 99 ≤ 1 / 2 ^ 9 / 2 ^ 90)
        (div_le_div_of_nonneg_right A0 (by positivity))
    constructor <;> linarith only [zzH.1, zzH.2, p.1, p.2, Hz', k1.1, k1.2, k2.1, k2.2, k3.1,
      k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2, hes, z3, tiny, one100, one99, Ap]
  exact ⟨by linarith only [main, Ad, Ap], by linarith only [Lb, Ad, Ap]⟩

end Mathri.Atan
