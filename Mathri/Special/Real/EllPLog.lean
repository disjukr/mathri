/-
The logarithm of the pole's term of `Π`, sharply: `Λ = log((D + Y)²/|D² - Y²|)/2` against `H = D Y/|D² - Y²|` (`lam_le`, `lam_big`), and how far
`log |w|` is off when `|w|` is replaced by a number near it that is not too small (`log_near`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

variable {C v w D Y : ℝ}

private theorem log23 : log 23 ≤ 316 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have a := Real.exp_one_gt_d9
  have e : Real.exp (316 / 100) = Real.exp 1 ^ 3 * Real.exp (16 / 100) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have b := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 16 / 100 by norm_num)
  have c : (2718 / 1000 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [a]) 3
  rw [e]
  refine le_trans ?_ (mul_le_mul c b (by norm_num) (by positivity))
  norm_num

/-- **The clamp, sharply.** `C = cos²φ`. -/
theorem log_near (C0 : 0 < C) (w0 : 0 < w) (h : |v - w| ≤ (879 / 10000 * C + 401 / 10000 * w) / 2 ^ 53) (hv : 78 / 10000 * C / 2 ^ 53 ≤ v) :
    0 < v ∧ (|log v - log w| ≤ (890 / 10000 * (C / w) + 406 / 10000) / 2 ^ 53 ∨
      2 ^ 48 ≤ C / w ∧ |log v - log w| ≤ 571 / 1000 * (C / w) / 2 ^ 53) := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  refine ⟨v0, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = C / w := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have Cx : C = x * w := by rw [hx]; field_simp
  rw [← hx]
  obtain ⟨r, hr⟩ : ∃ r, r = (879 / 10000 * x + 401 / 10000) / 2 ^ 53 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have h : |v - w| ≤ r * w := h.trans (le_of_eq (by rw [hr, Cx]; ring))
  have a := abs_le.1 h
  have up : log v - log w ≤ r := by
    rw [← Real.log_div v0.ne' w0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos v0 w0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ w0]; linarith only [a.2]
  have lo : ∀ c, 0 < c → c ≤ v / w → log w - log v ≤ 1 / c - 1 := fun c c0 hc => by
    rw [← Real.log_div w0.ne' v0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos w0 v0)).trans ?_
    have : w / v ≤ 1 / c := by rw [div_le_div_iff₀ v0 c0]; rw [le_div_iff₀ w0] at hc; linarith only [hc]
    linarith only [this]
  have q : 1 - r ≤ v / w := by rw [le_div_iff₀ w0]; linarith only [a.1]
  have key : r ≤ 1 / 100 → log w - log v ≤ 100 / 99 * r := fun h8 => by
    refine (lo (1 - r) (by linarith only [h8]) q).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [h8])]
    have := mul_nonneg r0.le (by linarith only [h8] : 0 ≤ 1 / 100 - r)
    linarith only [this]
  rcases le_or_gt r (1 / 100) with h8 | h8
  · left
    have := key h8
    rw [abs_le]
    constructor <;> rw [hr] at this up r0 <;> linarith only [this, up, r0, x0]
  · right
    have x1 : 2 ^ 48 ≤ x := by rw [hr] at h8; norm_num at h8 ⊢; linarith only [h8]
    refine ⟨x1, ?_⟩
    have r1 : r ≤ 1 / 2 → log w - log v ≤ 2 * r := fun h2 => by
      refine (lo (1 - r) (by linarith only [h2]) q).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [h2])]
      have := mul_nonneg r0.le (by linarith only [h2] : 0 ≤ 1 / 2 - r)
      linarith only [this]
    have hr' : r ≤ 8901 / 100000 * x / 2 ^ 53 := by rw [hr]; norm_num at x1 ⊢; linarith only [x1]
    rw [abs_le]
    refine ⟨?_, by linarith only [up, hr', x0]⟩
    rcases le_or_gt r (1 / 2) with h2 | h2
    · linarith only [r1 h2, hr', x0]
    · have : w / v ≤ 23 := by
        rw [div_le_iff₀ v0]
        have : 1 * w ≤ 2 * r * w := mul_le_mul_of_nonneg_right (by linarith only [h2]) w0.le
        have t := mul_le_mul_of_nonneg_right hr' w0.le
        rw [Cx] at hv
        linarith only [this, t, hv, mul_pos x0 w0]
      have l := (Real.log_le_log (div_pos w0 v0) this).trans log23
      rw [Real.log_div w0.ne' v0.ne'] at l
      linarith only [l, h2, hr']

section
variable (D0 : 0 < D) (Y0 : 0 < Y) (hn : D ^ 2 - Y ^ 2 ≠ 0)
include D0 Y0 hn

/-- `Λ ≤ H`. -/
theorem lam_le : log ((D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) / 2 ≤ D * Y / |D ^ 2 - Y ^ 2| := by
  have P0 := abs_pos.2 hn
  have S0 : 0 < D + Y := add_pos D0 Y0
  -- `log x ≤ (x - 1/x)/2`
  have L : ∀ {x : ℝ}, 1 ≤ x → log x ≤ (x - 1 / x) / 2 := fun {x} h1 => by
    have x0 : 0 < x := by linarith only [h1]
    have := Real.self_le_sinh_iff.2 (Real.log_nonneg h1)
    rwa [Real.sinh_log x0, ← one_div] at this
  have fac : |D ^ 2 - Y ^ 2| = |D - Y| * (D + Y) := by rw [show D ^ 2 - Y ^ 2 = (D - Y) * (D + Y) by ring, abs_mul, abs_of_pos S0]
  have d0 : 0 < |D - Y| := by rw [fac] at P0; exact (pos_iff_pos_of_mul_pos P0).2 S0
  have e : (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2| = (D + Y) / |D - Y| := by rw [fac]; field_simp
  rw [e]
  have h1 : 1 ≤ (D + Y) / |D - Y| := by rw [one_le_div d0, abs_le]; constructor <;> linarith only [D0, Y0]
  have := L h1
  refine (div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
  rw [fac]
  have s : |D - Y| * |D - Y| = (D - Y) * (D - Y) := abs_mul_abs_self _
  field_simp
  linarith only [s]

/-- Where the logarithm is used. -/
theorem lam_mid (h : 23 / 10 ≤ (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) :
    log ((D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) / 2 ≤ 95 / 100 * (D * Y / |D ^ 2 - Y ^ 2|) := by
  have P0 := abs_pos.2 hn
  have S0 : 0 < D + Y := add_pos D0 Y0
  have fac : |D ^ 2 - Y ^ 2| = |D - Y| * (D + Y) := by rw [show D ^ 2 - Y ^ 2 = (D - Y) * (D + Y) by ring, abs_mul, abs_of_pos S0]
  have d0 : 0 < |D - Y| := by rw [fac] at P0; exact (pos_iff_pos_of_mul_pos P0).2 S0
  have e : (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2| = (D + Y) / |D - Y| := by rw [fac]; field_simp
  have s : |D - Y| * |D - Y| = (D - Y) * (D - Y) := abs_mul_abs_self _
  have k : D * Y / |D ^ 2 - Y ^ 2| = ((D + Y) / |D - Y| - 1 / ((D + Y) / |D - Y|)) / 4 := by
    rw [fac]; field_simp; linarith only [s]
  rw [k]
  rw [e] at h ⊢
  generalize (D + Y) / |D - Y| = x at *
  have x0 : 0 < x := by linarith only [h]
  have l1 : log x ≤ 8932 / 10000 + (x / (24 / 10) - 1) := by
    have a := Real.log_le_sub_one_of_pos (show 0 < x / (24 / 10) by positivity)
    rw [Real.log_div x0.ne' (by norm_num), show (24 / 10 : ℝ) = 2 * (12 / 10) by norm_num, Real.log_mul (by norm_num) (by norm_num)] at a
    have b := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 / 10 by norm_num)
    rw [show (24 / 10 : ℝ) = 2 * (12 / 10) by norm_num]
    linarith only [a, b, Real.log_two_lt_d9]
  have l2 : 1 / x ≤ 10 / 23 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [h]
  linarith only [l1, l2, h]

/-- For a large `H`, much less. -/
theorem lam_big (h : 1000 ≤ D * Y / |D ^ 2 - Y ^ 2|) (hq : 4145 / 10000 * max D Y ≤ min D Y) :
    log ((D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) / 2 ≤ 1 / 10 * (D * Y / |D ^ 2 - Y ^ 2|) := by
  have P0 := abs_pos.2 hn
  have S : (D + Y) * (D + Y) ≤ 9 * (D * Y) := by
    rcases le_total D Y with k | k
    · rw [max_eq_right k, min_eq_left k] at hq
      nlinarith only [mul_nonneg (by linarith only [hq] : 0 ≤ D - 4145 / 10000 * Y) Y0.le, mul_nonneg (by linarith only [k] : 0 ≤ Y - D) D0.le]
    · rw [max_eq_left k, min_eq_right k] at hq
      nlinarith only [mul_nonneg (by linarith only [hq] : 0 ≤ Y - 4145 / 10000 * D) D0.le, mul_nonneg (by linarith only [k] : 0 ≤ D - Y) Y0.le]
  obtain ⟨H, hH⟩ : ∃ H, H = D * Y / |D ^ 2 - Y ^ 2| := ⟨_, rfl⟩
  have e : (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2| ≤ 9 * H := by
    rw [hH, mul_div_assoc']; exact div_le_div_of_nonneg_right S P0.le
  rw [← hH] at h ⊢
  have x0 : 0 < (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2| := by positivity
  refine (div_le_div_of_nonneg_right (Real.log_le_log x0 e) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have R0 : 0 < √(9 * H) := Real.sqrt_pos.2 (by linarith only [h])
  have R2 : √(9 * H) ^ 2 = 9 * H := Real.sq_sqrt (by linarith only [h])
  have a := Real.log_le_sub_one_of_pos R0
  rw [← R2, Real.log_pow]
  have : 90 ≤ √(9 * H) := Real.le_sqrt_of_sq_le (by linarith only [h])
  push_cast
  nlinarith only [a, this, R2]
end

end Mathri.Real
