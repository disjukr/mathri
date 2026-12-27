/-
The Horner scheme of the small path of `Mathri.Sinh.shaCR`, on real numbers (`shaCR_poly`), and
the Taylor bound of `sinh` it is compared with (`sinh_taylor11`).
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Finset

open Finset

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- The computed Horner scheme `q` of the small path of `sinh` against the Taylor sum at `t`. -/
theorem shaCR_poly {C3 C5 C7 C9 C11 s t q9 q7 q5 q : ℝ}
    (h3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 56) (h5 : |C5 - 1 / 120| ≤ 1 / 2 ^ 60)
    (h7 : |C7 - 1 / 5040| ≤ 1 / 2 ^ 65) (h9 : |C9 - 1 / 362880| ≤ 1 / 2 ^ 70)
    (h11 : |C11 - 1 / 39916800| ≤ 1 / 2 ^ 75)
    (t0 : 0 < t) (t2 : t ≤ 1 / 64) (s0 : 0 < s) (s3 : s ≤ 1 / 63)
    (hs : |s - t| ≤ 1 / 4503599627370496 * t + 1 / 2 ^ 199)
    (C110 : 0 ≤ C11) (n9 : 0 ≤ q9) (n7 : 0 ≤ q7) (_n5 : 0 ≤ q5)
    (b9 : q9 ≤ 1 / 300000) (b7 : q7 ≤ 1 / 4900) (_b5 : q5 ≤ 1 / 110) (sq5 : s * q5 ≤ 1 / 6900)
    (hq9 : |q9 - (s * C11 + C9)| ≤ 1 / 4503599627370496 * |s * C11 + C9| + 1 / 2 ^ 199)
    (hq7 : |q7 - (s * q9 + C7)| ≤ 1 / 4503599627370496 * |s * q9 + C7| + 1 / 2 ^ 199)
    (hq5 : |q5 - (s * q7 + C5)| ≤ 1 / 4503599627370496 * |s * q7 + C5| + 1 / 2 ^ 199)
    (hq : |q - (s * q5 + C3)| ≤ 1 / 4503599627370496 * (s * q5 + C3) + 1 / 2 ^ 199) :
    |q - (1 / 6 + t / 120 + t ^ 2 / 5040 + t ^ 3 / 362880 + t ^ 4 / 39916800)| ≤
      31 / 100 / 2 ^ 52 := by
  have c3 := abs_le.1 h3
  have c5 := abs_le.1 h5
  have c7 := abs_le.1 h7
  have c9 := abs_le.1 h9
  have c11 := abs_le.1 h11
  have hq' := abs_le.1 hq
  set P := 1 / 6 + t / 120 + t ^ 2 / 5040 + t ^ 3 / 362880 + t ^ 4 / 39916800 with hP
  have dq : |q - P| ≤ 31 / 100 / 2 ^ 52 := by
    have d9 : |q9 - (s * C11 + C9)| ≤ 1 / 2 ^ 70 := by
      have h := hq9
      have v0 : 0 ≤ s * C11 + C9 := add_nonneg (mul_nonneg s0.le C110) (by linarith only [c9.1])
      have := mul_le_mul s3 (show C11 ≤ 1 / 30000000 by linarith only [c11.2]) C110 (by norm_num)
      rw [abs_of_nonneg v0] at h
      linarith only [h, this, c9.2]
    have d7 : |q7 - (s * q9 + C7)| ≤ 1 / 2 ^ 64 := by
      have h := hq7
      rw [abs_of_nonneg (add_nonneg (mul_nonneg s0.le n9) (by linarith only [c7.1]))] at h
      have := mul_le_mul s3 b9 n9 (by norm_num)
      linarith only [h, this, c7.2]
    have d5 : |q5 - (s * q7 + C5)| ≤ 1 / 2 ^ 58 := by
      have h := hq5
      rw [abs_of_nonneg (add_nonneg (mul_nonneg s0.le n7) (by linarith only [c5.1]))] at h
      have := mul_le_mul s3 b7 n7 (by norm_num)
      linarith only [h, this, c5.2]
    have d3 : |q - (s * q5 + C3)| ≤ 1669 / 10000 / 2 ^ 52 := by
      rw [abs_le]; constructor <;> linarith only [hq'.1, hq'.2, c3.2, sq5]
    -- the computed scheme against the exact one with the rounded coefficients
    set R := C3 + s * (C5 + s * (C7 + s * (C9 + s * C11))) with hR
    have dR : |q - R| ≤ 168 / 1000 / 2 ^ 52 := by
      have e : q - R = (q - (s * q5 + C3)) + s * (q5 - (s * q7 + C5)) +
          s ^ 2 * (q7 - (s * q9 + C7)) + s ^ 3 * (q9 - (s * C11 + C9)) := by rw [hR]; ring
      have m1 : ∀ {d D c : ℝ}, |d| ≤ D → 0 ≤ c → c ≤ 1 → |c * d| ≤ D := by
        intro d D c h c0 c1
        rw [abs_mul, abs_of_nonneg c0]
        exact (mul_le_mul c1 h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have s1' : s ≤ 1 := by linarith only [s3]
      have a5 : |s * (q5 - (s * q7 + C5))| ≤ 1 / 2 ^ 63 := by
        rw [abs_mul, abs_of_pos s0]
        have := mul_le_mul s3 d5 (abs_nonneg _) (by norm_num)
        linarith only [this]
      have a7 := m1 d7 (pow_nonneg s0.le 2) (pow_le_one₀ s0.le s1')
      have a9 := m1 d9 (pow_nonneg s0.le 3) (pow_le_one₀ s0.le s1')
      rw [e]
      have b1 := abs_add_le ((q - (s * q5 + C3)) + s * (q5 - (s * q7 + C5)) +
        s ^ 2 * (q7 - (s * q9 + C7))) (s ^ 3 * (q9 - (s * C11 + C9)))
      have b2 := abs_add_le ((q - (s * q5 + C3)) + s * (q5 - (s * q7 + C5)))
        (s ^ 2 * (q7 - (s * q9 + C7)))
      have b3 := abs_add_le (q - (s * q5 + C3)) (s * (q5 - (s * q7 + C5)))
      linarith only [b1, b2, b3, d3, a5, a7, a9]
    set S := 1 / 6 + s * (1 / 120 + s * (1 / 5040 + s * (1 / 362880 + s * (1 / 39916800))))
      with hS
    have dS : |R - S| ≤ 1 / 2 ^ 55 := by
      have e : R - S = (C3 - 1 / 6) + s * (C5 - 1 / 120) + s ^ 2 * (C7 - 1 / 5040) +
          s ^ 3 * (C9 - 1 / 362880) + s ^ 4 * (C11 - 1 / 39916800) := by rw [hR, hS]; ring
      have m1 : ∀ {d D c : ℝ}, |d| ≤ D → 0 ≤ c → c ≤ 1 → |c * d| ≤ D := by
        intro d D c h c0 c1
        rw [abs_mul, abs_of_nonneg c0]
        exact (mul_le_mul c1 h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have s1' : s ≤ 1 := by linarith only [s3]
      have a5 := m1 h5 s0.le s1'
      have a7 := m1 h7 (pow_nonneg s0.le 2) (pow_le_one₀ s0.le s1')
      have a9 := m1 h9 (pow_nonneg s0.le 3) (pow_le_one₀ s0.le s1')
      have a11 := m1 h11 (pow_nonneg s0.le 4) (pow_le_one₀ s0.le s1')
      rw [e]
      have b1 := abs_add_le ((C3 - 1 / 6) + s * (C5 - 1 / 120) + s ^ 2 * (C7 - 1 / 5040) +
        s ^ 3 * (C9 - 1 / 362880)) (s ^ 4 * (C11 - 1 / 39916800))
      have b2 := abs_add_le ((C3 - 1 / 6) + s * (C5 - 1 / 120) + s ^ 2 * (C7 - 1 / 5040))
        (s ^ 3 * (C9 - 1 / 362880))
      have b3 := abs_add_le ((C3 - 1 / 6) + s * (C5 - 1 / 120)) (s ^ 2 * (C7 - 1 / 5040))
      have b4 := abs_add_le (C3 - 1 / 6) (s * (C5 - 1 / 120))
      linarith only [b1, b2, b3, b4, h3, a5, a7, a9, a11]
    have dP : |S - P| ≤ 1 / 100 / 2 ^ 52 := by
      set K := 1 / 120 + (s + t) / 5040 + (s ^ 2 + s * t + t ^ 2) / 362880 +
        (s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3) / 39916800 with hK
      have e : S - P = (s - t) * K := by rw [hS, hP, hK]; ring
      have K0 : 0 ≤ K := by rw [hK]; positivity
      have K1 : K ≤ 1 / 100 := by
        have s4 : s ≤ 1 := by linarith only [s3]
        have t4 : t ≤ 1 / 63 := by linarith only [t2]
        have p2 : s ^ 2 + s * t + t ^ 2 ≤ 1 := by
          have a := mul_le_mul s3 s3 s0.le (by norm_num : (0 : ℝ) ≤ 1 / 63)
          have b := mul_le_mul s3 t4 t0.le (by norm_num : (0 : ℝ) ≤ 1 / 63)
          have c := mul_le_mul t4 t4 t0.le (by norm_num : (0 : ℝ) ≤ 1 / 63)
          rw [sq, sq]; linarith only [a, b, c]
        have p3 : s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3 ≤ 1 := by
          have hs3 := pow_le_pow_left₀ s0.le s3 3
          have ht3 := pow_le_pow_left₀ t0.le t4 3
          have hs2 := pow_le_pow_left₀ s0.le s3 2
          have ht2 := pow_le_pow_left₀ t0.le t4 2
          have m1 := mul_le_mul hs2 t4 t0.le (by positivity)
          have m2 := mul_le_mul s3 ht2 (by positivity) (by norm_num)
          norm_num at hs3 ht3 m1 m2
          linarith only [hs3, ht3, m1, m2]
        rw [hK]; linarith only [s3, t4, p2, p3]
      rw [e, abs_mul, abs_of_nonneg K0]
      have dst : |s - t| ≤ 1 / 2 ^ 57 := by
        linarith only [hs, t2]
      exact (mul_le_mul dst K1 K0 (by norm_num)).trans (by norm_num)
    have e : q - P = (q - R) + (R - S) + (S - P) := by ring
    rw [e]
    have b1 := abs_add_le ((q - R) + (R - S)) (S - P)
    have b2 := abs_add_le (q - R) (R - S)
    linarith only [b1, b2, dR, dS, dP]
  exact dq

/-- `sinh a` against its Taylor polynomial of degree 11, for `0 ≤ a ≤ 1`. -/
theorem sinh_taylor11 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880 +
      a ^ 11 / 39916800)| ≤ a ^ 13 / 2 ^ 32 := by
  have e1 := Real.exp_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1) (n := 13) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 13)
    (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at e1 e2
  rw [abs_of_nonneg h0] at e1
  rw [abs_neg, abs_of_nonneg h0] at e2
  norm_num at e1 e2
  have h13 : 0 ≤ a ^ 13 := by positivity
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  rw [Real.sinh_eq, abs_le]
  constructor <;> linear_combination (norm := (ring_nf; skip)) (0 : ℝ) * h13
  all_goals nlinarith only [a1.1, a1.2, a2.1, a2.2, h13]

end Mathri.Sinh
