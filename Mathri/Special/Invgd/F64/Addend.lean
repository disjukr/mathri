/-
The addend `c` of the logarithm in the binary64 `invgd` (`Mathri.Special.Invgd.F64.cF`):
`m·(1 + c) = tan((v + l)/2)` to first order in what `m` lost and in `l`.
-/
module

public import Mathri.Special.Invgd.F64.Small
import Mathri.F64.Tight
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 Mathri.Atan Mathri.Real Mathri.Special.Logcosh.F64 FloatLib.Floats
open Mathri.Special.Invgd (invgd)
open FloatLib.Floats.Formats.BinaryInterchange Mathri.Real.Cheb

variable {fu : Bool}

/-! ## The arm from `0.79` on -/

/-- **The addend**: `cF v l` is `(ml + (l/2)·(1 + m²))/m`, up to `2^-97`, and tiny. -/
theorem c_spec {V L : Binary64} (fl : Fin64 L) (fm : Fin64 (mF fu V)) (fml : Fin64 (mlF fu V))
    (m0 : 1 / 2 ^ 55 ≤ val (mF fu V)) (mup : val (mF fu V) ≤ 42 / 100)
    (mlm : |val (mlF fu V)| ≤ val (mF fu V) * (1 / 2 ^ 52)) (lm : |val L| ≤ val (mF fu V) / 2 ^ 51) :
    Fin64 (cF fu V L) ∧
      |val (cF fu V L) - (val (mlF fu V) + val L / 2 * (1 + val (mF fu V) * val (mF fu V))) / val (mF fu V)| ≤
        1 / 2 ^ 97 ∧
      |(val (mlF fu V) + val L / 2 * (1 + val (mF fu V) * val (mF fu V))) / val (mF fu V)| ≤ 1 / 2 ^ 50 ∧
      |val (cF fu V L)| ≤ 1 / 2 ^ 49 := by
  obtain ⟨fc, vc⟩ := v_half
  set m := val (mF fu V) with hm
  set ml := val (mlF fu V) with hml
  set l := val L with hle
  have m00 : 0 < m := lt_of_lt_of_le (by norm_num) m0
  have tinym : (1 : ℝ) / 2 ^ 200 ≤ m * (1 / 2 ^ 145) := by
    have n : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 55 * (1 / 2 ^ 145) := by norm_num
    rw [n]; exact mul_le_mul_of_nonneg_right m0 (by positivity)
  have hl1 : |l| ≤ 1 := by
    have := div_le_div_of_nonneg_right mup (show (0 : ℝ) ≤ 2 ^ 51 by positivity)
    exact lm.trans (this.trans (by norm_num))
  replace m0 := m00
  obtain ⟨fo, vo⟩ := v_one
  obtain ⟨fk, vk⟩ := mul_ok fc fl (by
    rw [vc, ← hle, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_trans (mul_le_mul_of_nonneg_left hl1 (by norm_num)) (by norm_num))
  rw [vc, ← hle] at vk
  set K := d64 wHalfI * L with hK
  have kl : |val K| ≤ m * (1 / 2 ^ 51) := by
    have r := rn_abs_le (1 / 2 * l)
    rw [← vk] at r
    have := abs_sub_abs_le_abs_sub (val K) (1 / 2 * l)
    have e : |1 / 2 * l| = |l| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have lm' : |l| ≤ m * (1 / 2 ^ 51) := lm.trans_eq (by ring)
    linarith only [this, r, e, lm']
  have ke : |val K - l / 2| ≤ m * (1 / 2 ^ 103) := by
    rw [vk, show l / 2 = 1 / 2 * l by ring]
    refine (rn_err _).trans ?_
    have e : |1 / 2 * l| = |l| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [e]
    have a1 : |l| / 2 / 2 ^ 53 ≤ m / 2 ^ 51 / 2 / 2 ^ 53 := by gcongr
    have n : (1 : ℝ) / 2 ^ 51 / 2 / 2 ^ 53 + 1 / 2 ^ 145 ≤ 1 / 2 ^ 103 := by norm_num
    have := mul_le_mul_of_nonneg_left n m0.le
    linarith only [a1, tinym, this]
  have m2 : m * m ≤ 1764 / 10000 := (mul_le_mul mup mup m0.le (by norm_num)).trans (by norm_num)
  obtain ⟨fsq, vsq⟩ := mul_ok fm fm (by
    rw [← hm, abs_of_nonneg (mul_self_nonneg m)]; exact m2.trans (by norm_num))
  rw [← hm] at vsq
  have sq0 : 0 ≤ val (mF fu V * mF fu V) := by rw [vsq]; exact rn_nonneg (mul_self_nonneg m)
  have sqe : |val (mF fu V * mF fu V) - m * m| ≤ 1 / 2 ^ 54 := by
    rw [vsq]
    refine (rn_half (-1) (by norm_num) ?_).trans (by norm_num)
    rw [abs_of_nonneg (mul_self_nonneg m)]; exact m2.trans (by norm_num)
  have sq1 : val (mF fu V * mF fu V) ≤ 18 / 100 := by
    have := (abs_le.1 sqe).2
    have n : (1 : ℝ) / 2 ^ 54 ≤ 3 / 1000 := by norm_num
    linarith only [this, m2, n]
  have os : |val (d64 wOne64) + val (mF fu V * mF fu V)| ≤ 2 := by
    rw [vo, abs_of_nonneg (add_nonneg zero_le_one sq0)]; linarith only [sq1]
  obtain ⟨fn, vn⟩ := add_ok fo fsq (os.trans (by norm_num))
  rw [vo] at vn
  set O := d64 wOne64 + mF fu V * mF fu V with hO
  have oe : |val O - (1 + m * m)| ≤ 1 / 2 ^ 51 := by
    have r : |val O - (1 + val (mF fu V * mF fu V))| ≤ 1 / 2 ^ 52 := by
      rw [vn]
      refine (rn_half 1 (by norm_num) ?_).trans (by norm_num)
      rw [← vo]; exact os.trans (by norm_num)
    have := abs_sub_le (val O) (1 + val (mF fu V * mF fu V)) (1 + m * m)
    rw [show (1 + val (mF fu V * mF fu V)) - (1 + m * m) = val (mF fu V * mF fu V) - m * m by ring] at this
    have n : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 54 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [this, r, sqe, n]
  have o0 : 0 ≤ val O := by rw [vn]; exact rn_nonneg (add_nonneg zero_le_one sq0)
  have o2 : val O ≤ 12 / 10 := by
    have := (abs_le.1 oe).2
    have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
    linarith only [this, m2, n]
  have kob : |val K * val O| ≤ m * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_of_nonneg o0]
    refine (mul_le_mul kl o2 o0 (by positivity)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) m0.le
  have mb1 : m * (1 / 2 ^ 50) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right mup (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
    exact this.trans (by norm_num)
  obtain ⟨fpr, vpr⟩ := mul_ok fk fn (kob.trans (mb1.trans (by norm_num)))
  have pe : |val (K * O) - l / 2 * (1 + m * m)| ≤ m * (1 / 2 ^ 100) := by
    have r : |val (K * O) - val K * val O| ≤ m * (1 / 2 ^ 102) := by
      rw [vpr]; refine (rn_err _).trans ?_
      have a1 : |val K * val O| / 2 ^ 53 ≤ m * (1 / 2 ^ 50) / 2 ^ 53 := by gcongr
      have n : (1 : ℝ) / 2 ^ 50 / 2 ^ 53 + 1 / 2 ^ 145 ≤ 1 / 2 ^ 102 := by norm_num
      have := mul_le_mul_of_nonneg_left n m0.le
      linarith only [a1, tinym, this]
    have id : val (K * O) - l / 2 * (1 + m * m) = (val (K * O) - val K * val O) +
        (val K - l / 2) * val O + l / 2 * (val O - (1 + m * m)) := by ring
    have b2 : |(val K - l / 2) * val O| ≤ m * (1 / 2 ^ 103) * (12 / 10) := by
      rw [abs_mul, abs_of_nonneg o0]; exact mul_le_mul ke o2 o0 (by positivity)
    have b3 : |l / 2 * (val O - (1 + m * m))| ≤ m / 2 ^ 51 / 2 * (1 / 2 ^ 51) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (div_le_div_of_nonneg_right lm (by norm_num)) oe (abs_nonneg _) (by positivity)
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add r b2)) b3).trans ?_)
    have n : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 103 * (12 / 10) + 1 / 2 ^ 51 / 2 * (1 / 2 ^ 51) ≤ 1 / 2 ^ 100 := by
      norm_num
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left n m0.le)
  have pb : |val (K * O)| ≤ m * (1 / 2 ^ 49) := by
    have r := rn_abs_le (val K * val O)
    rw [← vpr] at r
    have tri := abs_sub_abs_le_abs_sub (val (K * O)) (val K * val O)
    have n : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 49 := by norm_num
    have k := mul_le_mul_of_nonneg_left n m0.le
    linarith only [tri, r, kob, k]
  have nb : |ml + val (K * O)| ≤ m * (1 / 2 ^ 48) := by
    refine (abs_add_le _ _).trans ((add_le_add mlm pb).trans ?_)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) m0.le
  have mb2 : m * (1 / 2 ^ 48) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right mup (show (0 : ℝ) ≤ 1 / 2 ^ 48 by positivity)
    exact this.trans (by norm_num)
  obtain ⟨fs, vs⟩ := add_ok fml fpr (by rw [← hml]; exact nb.trans (mb2.trans (by norm_num)))
  rw [← hml] at vs
  set S := mlF fu V + K * O with hS
  have se : |val S - (ml + val (K * O))| ≤ m * (1 / 2 ^ 100) := by
    rw [vs]; refine (rn_err _).trans ?_
    have a1 : |ml + val (K * O)| / 2 ^ 53 ≤ m * (1 / 2 ^ 48) / 2 ^ 53 := by gcongr
    have n : (1 : ℝ) / 2 ^ 48 / 2 ^ 53 + 1 / 2 ^ 145 ≤ 1 / 2 ^ 100 := by norm_num
    have := mul_le_mul_of_nonneg_left n m0.le
    linarith only [a1, tinym, this]
  have sb : |val S / m| ≤ 1 / 2 ^ 47 := by
    rw [abs_div, abs_of_pos m0, div_le_iff₀ m0]
    have tri := abs_sub_abs_le_abs_sub (val S) (ml + val (K * O))
    have n : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 48 ≤ 1 / 2 ^ 47 := by norm_num
    have k := mul_le_mul_of_nonneg_left n m0.le
    linarith only [tri, se, nb, k]
  obtain ⟨fcc, vcc⟩ := div_ok fs fm (by rw [← hm]; exact m0.ne') (by
    rw [← hm]; exact sb.trans (by norm_num))
  rw [← hm] at vcc
  have eC : cF fu V L = S / mF fu V := rfl
  set c0 := (ml + l / 2 * (1 + m * m)) / m with hc0
  have cc : |val (cF fu V L) - c0| ≤ 1 / 2 ^ 97 := by
    have r : |val (cF fu V L) - val S / m| ≤ 1 / 2 ^ 99 := by
      rw [eC, vcc]; refine (rn_err _).trans ?_
      have a1 : |val S / m| / 2 ^ 53 ≤ 1 / 2 ^ 47 / 2 ^ 53 := by gcongr
      have n : (1 : ℝ) / 2 ^ 47 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 99 := by norm_num
      linarith only [a1, n]
    have d : |val S / m - c0| ≤ 1 / 2 ^ 99 := by
      rw [hc0, div_sub_div_same, abs_div, abs_of_pos m0, div_le_iff₀ m0]
      have := abs_sub_le (val S) (ml + val (K * O)) (ml + l / 2 * (1 + m * m))
      rw [show ml + val (K * O) - (ml + l / 2 * (1 + m * m)) = val (K * O) - l / 2 * (1 + m * m) by ring]
        at this
      have n : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 100 = 1 / 2 ^ 99 := by norm_num
      rw [← n, add_mul, mul_comm _ m, mul_comm (1 / 2 ^ 100 : ℝ)]
      linarith only [this, se, pe]
    have := abs_sub_le (val (cF fu V L)) (val S / m) c0
    have n : (1 : ℝ) / 2 ^ 99 + 1 / 2 ^ 99 ≤ 1 / 2 ^ 97 := by norm_num
    linarith only [this, r, d, n]
  have c0b : |c0| ≤ 1 / 2 ^ 50 := by
    rw [hc0, abs_div, abs_of_pos m0, div_le_iff₀ m0]
    refine (abs_add_le _ _).trans ?_
    have b : |l / 2 * (1 + m * m)| ≤ m / 2 ^ 51 / 2 * (12 / 10) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (add_nonneg zero_le_one (mul_self_nonneg m))]
      refine mul_le_mul (div_le_div_of_nonneg_right lm (by norm_num)) ?_
        (add_nonneg zero_le_one (mul_self_nonneg m)) (by positivity)
      linarith only [m2]
    have n : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 51 / 2 * (12 / 10) ≤ 1 / 2 ^ 50 := by norm_num
    have := mul_le_mul_of_nonneg_left n m0.le
    linarith only [mlm, b, this]
  have cval : |val (cF fu V L)| ≤ 1 / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val (cF fu V L)) c0
    have n : (1 : ℝ) / 2 ^ 97 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 49 := by norm_num
    linarith only [this, cc, c0b, n]
  exact ⟨eC ▸ fcc, cc, c0b, cval⟩

end Mathri.Special.Invgd.F64
