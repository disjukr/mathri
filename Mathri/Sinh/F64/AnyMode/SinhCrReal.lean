/-
The small path of `Mathri.Sinh.shaCR` on real numbers, every operation within `2^-52·|v| + 2^-199`
of its exact result `v`: the double-double is within its width of `sinh x` (`shaCR_small_real`).
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhCrPoly
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

/-- **The small path of `sinh`**: `x + l` against `sinh x` for `2^-26 ≤ |x| ≤ 1/8`. -/
theorem shaCR_small_real {x C3 C5 C7 C9 C11 s q9 q7 q5 q p l r w : ℝ}
    (h1 : 1 / 2 ^ 26 ≤ |x|) (h2 : |x| ≤ 1 / 8)
    (h3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 56) (h5 : |C5 - 1 / 120| ≤ 1 / 2 ^ 60)
    (h7 : |C7 - 1 / 5040| ≤ 1 / 2 ^ 65) (h9 : |C9 - 1 / 362880| ≤ 1 / 2 ^ 70)
    (h11 : |C11 - 1 / 39916800| ≤ 1 / 2 ^ 75)
    (hs : |s - x * x| ≤ 1 / 4503599627370496 * |x * x| + 1 / 2 ^ 199)
    (hq9 : |q9 - (s * C11 + C9)| ≤ 1 / 4503599627370496 * |s * C11 + C9| + 1 / 2 ^ 199)
    (hq7 : |q7 - (s * q9 + C7)| ≤ 1 / 4503599627370496 * |s * q9 + C7| + 1 / 2 ^ 199)
    (hq5 : |q5 - (s * q7 + C5)| ≤ 1 / 4503599627370496 * |s * q7 + C5| + 1 / 2 ^ 199)
    (hq : |q - (s * q5 + C3)| ≤ 1 / 4503599627370496 * |s * q5 + C3| + 1 / 2 ^ 199)
    (hp : |p - s * q| ≤ 1 / 4503599627370496 * |s * q| + 1 / 2 ^ 199)
    (hl : |l - x * p| ≤ 1 / 4503599627370496 * |x * p| + 1 / 2 ^ 199)
    (hr : |r - (s * (5 / 2 ^ 54) + 1 / 2 ^ 101)| ≤
      1 / 4503599627370496 * |s * (5 / 2 ^ 54) + 1 / 2 ^ 101| + 1 / 2 ^ 199)
    (hw : |w - |x| * r| ≤ 1 / 4503599627370496 * |(|x| * r)| + 1 / 2 ^ 199) :
    |x + l - Real.sinh x| ≤ 9 / 10 * (|x| * (x * x)) / 2 ^ 52 ∧ |l| ≤ 1 ∧ |w| ≤ 1 ∧
      9 / 10 * (|x| * (x * x)) / 2 ^ 52 + (|l| + w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ w := by
  set a := |x| with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) h1
  have hxx : x * x = a * a := by rw [ha, abs_mul_abs_self]
  rw [hxx] at hs ⊢
  set t := a * a with ht
  have t1 : 1 / 2 ^ 52 ≤ t := by
    have := mul_le_mul h1 h1 (by norm_num) ha0.le
    linarith only [this, ht]
  have t2 : t ≤ 1 / 64 := by
    have := mul_le_mul h2 h2 ha0.le (by norm_num)
    linarith only [this, ht]
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) t1
  rw [abs_of_pos t0] at hs
  have hs' := abs_le.1 hs
  have s1 : 99 / 100 * t ≤ s := by linarith only [hs'.1, t1]
  have s2 : s ≤ 101 / 100 * t := by linarith only [hs'.2, t1]
  have s0 : 0 < s := lt_of_lt_of_le (by linarith only [t0]) s1
  have s3 : s ≤ 1 / 63 := by linarith only [s2, t2]
  -- one step of Horner's scheme
  have step : ∀ {y q c B Bc : ℝ}, |y - (s * q + c)| ≤ 1 / 4503599627370496 * |s * q + c| +
      1 / 2 ^ 199 → 0 ≤ q → q ≤ B → 0 ≤ c → c ≤ Bc → 0 ≤ y - (s * q + c) + (s * q + c) * 1 →
      |y - (s * q + c)| ≤ (B / 63 + Bc) / 4503599627370496 + 1 / 2 ^ 199 := by
    intro y q c B Bc h q0 qB c0 cB _
    have u0 : 0 ≤ s * q + c := add_nonneg (mul_nonneg s0.le q0) c0
    rw [abs_of_nonneg u0] at h
    have := mul_le_mul s3 qB q0 (by norm_num)
    linarith only [h, this, cB]
  have c3 := abs_le.1 h3
  have c5 := abs_le.1 h5
  have c7 := abs_le.1 h7
  have c9 := abs_le.1 h9
  have c11 := abs_le.1 h11
  have pos : ∀ {y q c : ℝ}, |y - (s * q + c)| ≤ 1 / 4503599627370496 * |s * q + c| +
      1 / 2 ^ 199 → 0 ≤ q → 1 / 2 ^ 60 ≤ c → 0 ≤ y ∧ y ≤ 101 / 100 * (s * q + c) := by
    intro y q c h q0 c0
    have u0 : 1 / 2 ^ 60 ≤ s * q + c := le_add_of_nonneg_of_le (mul_nonneg s0.le q0) c0
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) u0)] at h
    have h' := abs_le.1 h
    constructor <;> linarith only [h'.1, h'.2, u0]
  have C110 : 0 ≤ C11 := by linarith only [c11.1]
  obtain ⟨n9, -⟩ := pos hq9 C110 (by linarith only [c9.1])
  obtain ⟨n7, -⟩ := pos hq7 n9 (by linarith only [c7.1])
  obtain ⟨n5, -⟩ := pos hq5 n7 (by linarith only [c5.1])
  have b9 : q9 ≤ 1 / 300000 := by
    have := (pos hq9 C110 (by linarith only [c9.1])).2
    have := mul_le_mul s3 (show C11 ≤ 1 / 30000000 by linarith only [c11.2]) C110 (by norm_num)
    linarith only [this, c9.2, (pos hq9 C110 (by linarith only [c9.1])).2]
  have b7 : q7 ≤ 1 / 4900 := by
    have h := (pos hq7 n9 (by linarith only [c7.1])).2
    have := mul_le_mul s3 b9 n9 (by norm_num)
    linarith only [this, c7.2, h]
  have b5 : q5 ≤ 1 / 110 := by
    have h := (pos hq5 n7 (by linarith only [c5.1])).2
    have := mul_le_mul s3 b7 n7 (by norm_num)
    linarith only [this, c5.2, h]
  have u0 : 0 ≤ s * q5 + C3 := add_nonneg (mul_nonneg s0.le n5) (by linarith only [c3.1])
  have sq5 : s * q5 ≤ 1 / 6900 := by
    have := mul_le_mul s3 b5 n5 (by norm_num)
    linarith only [this]
  rw [abs_of_nonneg u0] at hq
  have hq' := abs_le.1 hq
  have q1 : 166 / 1000 ≤ q := by
    linarith only [hq'.1, c3.1, c3.2, mul_nonneg s0.le n5, sq5]
  have q2 : q ≤ 1669 / 10000 := by linarith only [hq'.2, c3.2, sq5]
  have q0 : 0 ≤ q := by linarith only [q1]
  set P := 1 / 6 + t / 120 + t ^ 2 / 5040 + t ^ 3 / 362880 + t ^ 4 / 39916800 with hP
  have dq : |q - P| ≤ 31 / 100 / 2 ^ 52 :=
    shaCR_poly h3 h5 h7 h9 h11 t0 t2 s0 s3 hs C110 n9 n7 n5 b9 b7 b5 sq5 hq9 hq7 hq5 hq
  have sq0 : 0 ≤ s * q := mul_nonneg s0.le q0
  have sqt : s * q ≤ 17 / 100 * t := by
    have := mul_le_mul s2 q2 q0 (by linarith only [t0])
    linarith only [this, t0]
  rw [abs_of_nonneg sq0] at hp
  have dp : |p - t * P| ≤ 66 / 100 * t / 2 ^ 52 := by
    have e : p - t * P = (p - s * q) + (s - t) * q + t * (q - P) := by ring
    have b1 : |(s - t) * q| ≤ (t / 4503599627370496 + 1 / 2 ^ 199) * (1669 / 10000) := by
      rw [abs_mul, abs_of_nonneg q0]
      exact mul_le_mul (hs.trans_eq (by ring)) q2 q0 (by positivity)
    have b2 : |t * (q - P)| ≤ t * (31 / 100 / 2 ^ 52) := by
      rw [abs_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left dq t0.le
    rw [e]
    have a1 := abs_add_le ((p - s * q) + (s - t) * q) (t * (q - P))
    have a2 := abs_add_le (p - s * q) ((s - t) * q)
    linarith only [a1, a2, b1, b2, hp, sqt, t1]
  have dp' := abs_le.1 dp
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have P1 : P ≤ 168 / 1000 := by
    have p2 := pow_le_pow_left₀ t0.le t2 2
    have p3 := pow_le_pow_left₀ t0.le t2 3
    have p4 := pow_le_pow_left₀ t0.le t2 4
    norm_num at p2 p3 p4
    rw [hP]; linarith only [t2, p2, p3, p4]
  have tP : t * P ≤ 168 / 1000 * t := by
    have := mul_le_mul_of_nonneg_left P1 t0.le
    linarith only [this]
  have tP0 : 0 ≤ t * P := mul_nonneg t0.le P0
  have pa : |p| ≤ 169 / 1000 * t := by
    rw [abs_le]; constructor <;> linarith only [dp'.1, dp'.2, tP, tP0, t0]
  have at0 : 0 < a * t := mul_pos ha0 t0
  have at1 : 1 / 2 ^ 78 ≤ a * t := by
    have := mul_le_mul h1 t1 (by norm_num) ha0.le
    linarith only [this]
  have xp : |x * p| ≤ 169 / 1000 * (a * t) := by
    rw [abs_mul, ← ha]
    have := mul_le_mul_of_nonneg_left pa ha0.le
    linarith only [this]
  have dl : |l - x * (t * P)| ≤ 83 / 100 * (a * t) / 2 ^ 52 := by
    have e : l - x * (t * P) = (l - x * p) + x * (p - t * P) := by ring
    have b : |x * (p - t * P)| ≤ a * (66 / 100 * t / 2 ^ 52) := by
      rw [abs_mul, ← ha]; exact mul_le_mul_of_nonneg_left dp ha0.le
    rw [e]
    have a1 := abs_add_le (l - x * p) (x * (p - t * P))
    have b1 : |l - x * p| ≤ 1 / 4503599627370496 * (169 / 1000 * (a * t)) + 1 / 2 ^ 199 :=
      hl.trans (by linarith only [xp])
    linarith only [a1, b, b1, at1]
  have htay : |x + x * (t * P) - Real.sinh x| ≤ a * t / 2 ^ 60 := by
    have h := sinh_taylor11 ha0.le (by linarith only [h2])
    have e : |x + x * (t * P) - Real.sinh x| = |a + a * (t * P) - Real.sinh a| := by
      rcases abs_choice x with hx | hx
      · rw [ha, hx]
      · have : x = -a := by rw [ha, hx, neg_neg]
        rw [this, Real.sinh_neg, ← abs_neg (a + a * (t * P) - Real.sinh a)]; ring_nf
    rw [e, abs_sub_comm,
      show a + a * (t * P) = a + a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880 +
        a ^ 11 / 39916800 by rw [hP, ht]; ring]
    refine h.trans ?_
    have e13 : a ^ 13 = a * t * t ^ 5 := by rw [ht]; ring
    have p5 := pow_le_pow_left₀ t0.le t2 5
    norm_num at p5
    have := mul_le_mul_of_nonneg_left p5 at0.le
    rw [e13]; linarith only [this, at0]
  have herr : |x + l - Real.sinh x| ≤ 9 / 10 * (a * t) / 2 ^ 52 := by
    have e : x + l - Real.sinh x = (l - x * (t * P)) + (x + x * (t * P) - Real.sinh x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [dl, htay, at0]
  have la : |l| ≤ 17 / 100 * (a * t) := by
    have e : l = (l - x * (t * P)) + x * (t * P) := by ring
    have b : |x * (t * P)| ≤ a * (168 / 1000 * t) := by
      rw [abs_mul, ← ha, abs_of_nonneg tP0]; exact mul_le_mul_of_nonneg_left tP ha0.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [dl, b, at0]
  have at2 : a * t ≤ 1 / 512 := by
    have := mul_le_mul h2 t2 t0.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith only [this]
  have r0 : 0 ≤ s * (5 / 2 ^ 54) + 1 / 2 ^ 101 := by positivity
  rw [abs_of_nonneg r0] at hr
  have hr' := abs_le.1 hr
  have r1 : 123 / 100 * t / 2 ^ 52 ≤ r := by linarith only [hr'.1, s1, t1]
  have r2 : r ≤ 10 * t / 2 ^ 52 := by linarith only [hr'.2, s2, t1]
  have rp : 0 ≤ r := le_trans (by positivity) r1
  have ar0 : 0 ≤ a * r := mul_nonneg ha0.le rp
  have ar1 : 123 / 100 * (a * t) / 2 ^ 52 ≤ a * r := by
    have := mul_le_mul_of_nonneg_left r1 ha0.le
    linarith only [this]
  have ar2 : a * r ≤ 10 * (a * t) / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left r2 ha0.le
    linarith only [this]
  rw [abs_of_nonneg ar0] at hw
  have hw' := abs_le.1 hw
  have w1 : 122 / 100 * (a * t) / 2 ^ 52 ≤ w := by linarith only [hw'.1, ar1, ar2, at1]
  have w2 : w ≤ 11 * (a * t) / 2 ^ 52 := by linarith only [hw'.2, ar1, ar2, at1]
  refine ⟨herr, by linarith only [la, at2], ?_, by linarith only [la, w1, w2, at1]⟩
  rw [abs_le]; constructor <;> linarith only [w1, w2, at0, at2]

end Mathri.Sinh
