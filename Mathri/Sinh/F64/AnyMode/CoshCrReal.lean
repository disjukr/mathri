/-
The small path of `Mathri.Sinh.chaCR` on real numbers, every operation within `2^-52·|v| + 2^-199`
of its exact result `v`: the double-double is within its width of `cosh a` (`chaCR_small_real`).
-/
module

public import Mathri.Sinh.F64.AnyMode.CoshErr
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Finset

set_option exponentiation.threshold 2000

/-- **The small path of `cosh`**: `1 + l` against `cosh a` on `[2^-26, 2^-11]`. -/
theorem chaCR_small_real {a C s q l w : ℝ} (h1 : 1 / 2 ^ 26 ≤ a) (h2 : a ≤ 1 / 2 ^ 11)
    (hC : |C - 1 / 24| ≤ 1 / 2 ^ 56)
    (hs : |s - a * a| ≤ 1 / 4503599627370496 * |a * a| + 1 / 2 ^ 199)
    (hq : |q - (s * C + 1 / 2)| ≤ 1 / 4503599627370496 * |s * C + 1 / 2| + 1 / 2 ^ 199)
    (hl : |l - s * q| ≤ 1 / 4503599627370496 * |s * q| + 1 / 2 ^ 199)
    (hw : |w - (s * (1 / 2 ^ 49) + 1 / 2 ^ 100)| ≤
      1 / 4503599627370496 * |s * (1 / 2 ^ 49) + 1 / 2 ^ 100| + 1 / 2 ^ 199) :
    |1 + l - Real.cosh a| ≤ 5 / 4 * (a * a) / 2 ^ 50 ∧ |l| ≤ a * a ∧ |w| ≤ 1 ∧
      5 / 4 * (a * a) / 2 ^ 50 + (|l| + w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ w := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) h1
  set t := a * a with ht
  have t1 : 1 / 2 ^ 52 ≤ t := by
    have := mul_le_mul h1 h1 (by norm_num) ha0.le
    linarith only [this, ht]
  have t2 : t ≤ 1 / 2 ^ 22 := by
    have := mul_le_mul h2 h2 ha0.le (by norm_num)
    linarith only [this, ht]
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) t1
  rw [abs_of_pos t0] at hs
  have hs' := abs_le.1 hs
  have s1 : 99 / 100 * t ≤ s := by linarith only [hs'.1, t1]
  have s2 : s ≤ 101 / 100 * t := by linarith only [hs'.2, t1]
  have s0 : 0 < s := lt_of_lt_of_le (by linarith only [t0]) s1
  have hC' := abs_le.1 hC
  have C0 : 0 ≤ C := by linarith only [hC'.1]
  have C1 : C ≤ 1 / 20 := by linarith only [hC'.2]
  have sC0 : 0 ≤ s * C := mul_nonneg s0.le C0
  have sC1 : s * C ≤ t / 19 := by
    have := mul_le_mul s2 C1 C0 (by linarith only [t0])
    linarith only [this, t0]
  rw [abs_of_pos (show 0 < s * C + 1 / 2 by linarith only [sC0])] at hq
  have hq' := abs_le.1 hq
  have q1 : 49 / 100 ≤ q := by linarith only [hq'.1, sC0, sC1, t2]
  have q2 : q ≤ 51 / 100 := by linarith only [hq'.2, sC0, sC1, t2]
  -- `q` against `1/2 + t/24`
  have dq : |q - (1 / 2 + t / 24)| ≤ 51 / 100 / 2 ^ 52 := by
    have hsC : |s * (C - 1 / 24)| ≤ 101 / 100 * t / 2 ^ 56 := by
      rw [abs_mul, abs_of_pos s0]
      have := mul_le_mul s2 hC (abs_nonneg _) (by linarith only [t0])
      linarith only [this]
    have e : q - (1 / 2 + t / 24) = (q - (s * C + 1 / 2)) + s * (C - 1 / 24) + (s - t) / 24 := by
      ring
    have hst : |(s - t) / 24| ≤ t / 2 ^ 56 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      linarith only [hs, t1]
    rw [e]
    have a1 := abs_add_le ((q - (s * C + 1 / 2)) + s * (C - 1 / 24)) ((s - t) / 24)
    have a2 := abs_add_le (q - (s * C + 1 / 2)) (s * (C - 1 / 24))
    linarith only [a1, a2, hq, hsC, hst, sC1, t2]
  have sq0 : 0 ≤ s * q := mul_nonneg s0.le (by linarith only [q1])
  have sq1 : s * q ≤ 52 / 100 * t := by
    have := mul_le_mul s2 q2 (by linarith only [q1]) (by linarith only [t0])
    linarith only [this, t0]
  rw [abs_of_nonneg sq0] at hl
  have dl : |l - (t / 2 + t * t / 24)| ≤ 17 / 10 * t / 2 ^ 52 := by
    have e : l - (t / 2 + t * t / 24) = (l - s * q) + (s - t) * q + t * (q - (1 / 2 + t / 24)) := by
      ring
    have b1 : |(s - t) * q| ≤ (t / 4503599627370496 + 1 / 2 ^ 199) * (51 / 100) := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) q1)]
      exact mul_le_mul (hs.trans_eq (by ring)) q2 (by linarith only [q1])
        (by positivity)
    have b2 : |t * (q - (1 / 2 + t / 24))| ≤ t * (51 / 100 / 2 ^ 52) := by
      rw [abs_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left dq t0.le
    rw [e]
    have a1 := abs_add_le ((l - s * q) + (s - t) * q) (t * (q - (1 / 2 + t / 24)))
    have a2 := abs_add_le (l - s * q) ((s - t) * q)
    linarith only [a1, a2, b1, b2, hl, sq1, t1]
  have htt : t * t ≤ t / 2 ^ 22 := by
    have := mul_le_mul_of_nonneg_left t2 t0.le
    linarith only [this]
  have ht3 : t * t * t ≤ t / 2 ^ 44 := by
    have := mul_le_mul_of_nonneg_right htt t0.le
    linarith only [this, htt]
  have hcosh := cosh_taylor4 (a := a) (by rw [abs_of_pos ha0]; linarith only [h2])
  rw [abs_of_pos ha0, show a ^ 2 = t by rw [ht]; ring, show a ^ 4 = t * t by rw [ht]; ring,
    show a ^ 6 = t * t * t by rw [ht]; ring] at hcosh
  have herr : |1 + l - Real.cosh a| ≤ 5 / 4 * t / 2 ^ 50 := by
    have e : 1 + l - Real.cosh a =
        (l - (t / 2 + t * t / 24)) - (Real.cosh a - (1 + t / 2 + t * t / 24)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [dl, hcosh, ht3, t0]
  have dl' := abs_le.1 dl
  have l0 : 0 ≤ l := by linarith only [dl'.1, t1, mul_nonneg t0.le t0.le]
  have l1 : l ≤ t := by linarith only [dl'.2, htt, t0]
  have hl1 : |l| ≤ t := by rw [abs_of_nonneg l0]; exact l1
  have w0 : 0 ≤ s * (1 / 2 ^ 49) + 1 / 2 ^ 100 := by positivity
  rw [abs_of_nonneg w0] at hw
  have hw' := abs_le.1 hw
  have w1 : 98 / 100 * t / 2 ^ 49 ≤ w := by linarith only [hw'.1, s1, t1]
  have w2 : w ≤ 4 * t / 2 ^ 49 := by linarith only [hw'.2, s2, t1]
  refine ⟨herr, hl1, ?_, by linarith only [hl1, w1, w2, t1]⟩
  rw [abs_le]; constructor <;> linarith only [w1, w2, t2, t0]

end Mathri.Sinh
