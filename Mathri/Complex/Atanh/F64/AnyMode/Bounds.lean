/-
The real analysis of the parts of the directed modes' `catanh`: `atanh (X + iY)` below `2^-28` is
`X + iY`, and from `2^500` up `X / |z|² + iπ/2`, both to `2^-50`.
-/
module

public import Mathri.Complex.Atanh.Real
public import Mathri.Complex.Sqrt.Scale
public import Mathri.Complex.Sqrt.Real

@[expose] public section

namespace Mathri.Complex.Atanh

set_option exponentiation.threshold 1000

open Hypot (norm)

variable {X Y : ℝ}

/-- `reA` below `2^-28`. -/
theorem reA_tiny (x0 : 0 ≤ X) (xs : X ≤ 1 / 2 ^ 28) (ys : |Y| ≤ 1 / 2 ^ 28) :
    |X - reA X Y| ≤ 1 / 2 ^ 52 * reA X Y := by
  have ax : |X| = X := abs_of_nonneg x0
  have y2 : Y ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ys 2
  have x2 : X ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ x0 xs 2
  have s55 : (1 / 2 ^ 28 : ℝ) ^ 2 + (1 / 2 ^ 28) ^ 2 = 1 / 2 ^ 55 := by norm_num
  have r0 : 0 ≤ X ^ 2 + Y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have rs : X ^ 2 + Y ^ 2 ≤ 1 / 2 ^ 55 := s55 ▸ add_le_add x2 y2
  have p : 0 < 1 + X ^ 2 + Y ^ 2 := by linarith only [r0]
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * X / (1 + X ^ 2 + Y ^ 2) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ div_nonneg (by linarith only [x0]) p.le
  have uX : u ≤ 2 * X := by
    rw [hu]; exact div_le_self (by linarith only [x0]) (by linarith only [r0])
  have us : u ≤ 1 / 2 ^ 27 := uX.trans (by
    refine (mul_le_mul_of_nonneg_left xs (by norm_num)).trans (by norm_num))
  have u1 : u < 1 := us.trans_lt (by norm_num)
  have m1 : 0 < 1 - u := by linarith only [u1]
  have p1 : 0 < 1 + u := by linarith only [u0]
  have d1 : 0 < (1 - X) ^ 2 + Y ^ 2 := by
    have : 0 < 1 - X := by
      have : (1 : ℝ) / 2 ^ 28 < 1 := by norm_num
      linarith only [this, xs]
    exact add_pos_of_pos_of_nonneg (pow_pos this 2) (sq_nonneg _)
  have q : 1 + qA X Y = (1 + u) / (1 - u) := by
    have e1 : (1 - X) ^ 2 + Y ^ 2 = (1 + X ^ 2 + Y ^ 2) * (1 - u) := by
      rw [hu]; field_simp; ring
    have e2 : (1 - X) ^ 2 + Y ^ 2 + 4 * X = (1 + X ^ 2 + Y ^ 2) * (1 + u) := by
      rw [hu]; field_simp; ring
    unfold qA
    rw [ax, one_add_div d1.ne', e2, e1, mul_div_mul_left _ _ p.ne']
  -- `log y` between `2u` and `(y - 1/y)/2`
  have lo : 2 * u ≤ Real.log (1 + qA X Y) := by
    have a := Real.le_log_one_add_of_nonneg (qA_nonneg X Y)
    have e : 2 * qA X Y / (qA X Y + 2) = 2 * u := by
      have e3 : qA X Y = (1 + u) / (1 - u) - 1 := by rw [← q]; ring
      rw [e3, div_sub_one m1.ne', div_add' _ _ _ m1.ne', ← mul_div_assoc,
        div_div_div_cancel_right₀ m1.ne', show 1 + u - (1 - u) + 2 * (1 - u) = 2 by ring]
      ring
    rwa [e] at a
  have hi : Real.log (1 + qA X Y) ≤ 2 * u / (1 - u ^ 2) := by
    have y0 : 0 < (1 + u) / (1 - u) := div_pos p1 m1
    have y1 : 1 ≤ (1 + u) / (1 - u) := by
      rw [one_le_div m1]; linarith only [u0]
    rw [q]
    have a := (Real.self_le_sinh_iff).2 (Real.log_nonneg y1)
    rw [Real.sinh_log y0] at a
    have m2 : 1 - u ^ 2 ≠ 0 := by
      have : 0 < 1 - u ^ 2 := by
        have e : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
        rw [e]; exact mul_pos m1 p1
      exact this.ne'
    refine a.trans (le_of_eq ?_)
    have m3 := m1.ne'
    have p3 := p1.ne'
    rw [inv_div, show 2 * u / (1 - u ^ 2) = ((1 + u) / (1 - u) - (1 - u) / (1 + u)) / 2 by
      rw [div_sub_div _ _ m3 p3, show (1 - u) * (1 + u) = 1 - u ^ 2 by ring,
        show (1 + u) * (1 + u) - (1 - u) * (1 - u) = 4 * u by ring]
      ring]
  have uq : u ^ 2 ≤ 1 / 2 ^ 54 := by
    have := pow_le_pow_left₀ u0 us 2
    exact this.trans (by norm_num)
  have low : X * (1 - 1 / 2 ^ 55) ≤ u / 2 := by
    rw [hu, show 2 * X / (1 + X ^ 2 + Y ^ 2) / 2 = X / (1 + X ^ 2 + Y ^ 2) by ring,
      le_div_iff₀ p]
    have c : (1 - 1 / 2 ^ 55) * (1 + X ^ 2 + Y ^ 2) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (show 1 + X ^ 2 + Y ^ 2 ≤ 1 + 1 / 2 ^ 55 by
        linarith only [rs]) (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 55 by norm_num)
      exact h.trans (by norm_num)
    rw [mul_assoc]
    exact mul_le_of_le_one_right x0 c
  have high : u / (2 * (1 - u ^ 2)) ≤ X * (1 + 1 / 2 ^ 53) := by
    have m2 : 0 < 1 - u ^ 2 := by
      have : (1 : ℝ) / 2 ^ 54 < 1 := by norm_num
      linarith only [this, uq]
    rw [div_le_iff₀ (mul_pos two_pos m2)]
    have c : 1 ≤ (1 + 1 / 2 ^ 53) * (1 - u ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 54 ≤ 1 - u ^ 2 by
        linarith only [uq]) (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 53 by norm_num)
      exact le_trans (by norm_num) h
    refine uX.trans ?_
    have e : X * (1 + 1 / 2 ^ 53) * (2 * (1 - u ^ 2)) =
        2 * X * ((1 + 1 / 2 ^ 53) * (1 - u ^ 2)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith only [x0]) c
  have rl : u / 2 ≤ reA X Y := by unfold reA; linarith only [lo]
  have rh : reA X Y ≤ u / (2 * (1 - u ^ 2)) := by
    unfold reA
    have e : u / (2 * (1 - u ^ 2)) = 2 * u / (1 - u ^ 2) / 4 := by
      rw [div_mul_eq_div_div_swap]; ring
    rw [e]; linarith only [hi]
  have a := low.trans rl
  have b := rh.trans high
  have c : X * (1 - 1 / 2 ^ 55) = X - X / 2 ^ 55 := by ring
  have d : X * (1 + 1 / 2 ^ 53) = X + X / 2 ^ 53 := by ring
  have e1 : X / 2 ^ 55 = X / 2 ^ 53 / 4 := by ring
  have q0 : 0 ≤ X / 2 ^ 53 := div_nonneg x0 (by positivity)
  have big : X / 2 ^ 53 ≤ 1 / 2 ^ 52 * reA X Y := by
    have h : X / 2 ≤ reA X Y := by
      refine le_trans ?_ (a)
      rw [c]
      have : X / 2 ^ 55 ≤ X / 2 := div_le_div_of_nonneg_left x0 (by norm_num) (by norm_num)
      linarith only [this]
    have e : X / 2 ^ 53 = 1 / 2 ^ 52 * (X / 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [abs_le]
  constructor <;> linarith only [a, b, c, d, e1, q0, big]

/-- `ang (1 - |z|²) (2Y) / 2` below `2^-28`. -/
theorem ang_tiny (x0 : 0 ≤ X) (xs : X ≤ 1 / 2 ^ 28) (y0 : 0 < Y) (ys : Y ≤ 1 / 2 ^ 28) :
    |Y - ang ((1 - X) * (1 + X) - Y ^ 2) (2 * Y) / 2| ≤
      1 / 2 ^ 52 * (ang ((1 - X) * (1 + X) - Y ^ 2) (2 * Y) / 2) := by
  have x2 : X ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ x0 xs 2
  have y2 : Y ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ y0.le ys 2
  have s55 : (1 / 2 ^ 28 : ℝ) ^ 2 + (1 / 2 ^ 28) ^ 2 = 1 / 2 ^ 55 := by norm_num
  have r0 : 0 ≤ X ^ 2 + Y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have rs : X ^ 2 + Y ^ 2 ≤ 1 / 2 ^ 55 := s55 ▸ add_le_add x2 y2
  obtain ⟨N, hN⟩ : ∃ N, N = (1 - X) * (1 + X) - Y ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have eN : N = 1 - (X ^ 2 + Y ^ 2) := by rw [hN]; ring
  have Nl : 1 - 1 / 2 ^ 55 ≤ N := by linarith only [eN, rs]
  have N0 : 0 < N := lt_of_lt_of_le (by norm_num) Nl
  have N1 : N ≤ 1 := by linarith only [eN, r0]
  have w0 : 0 < 2 * Y := by linarith only [y0]
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * Y / N := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos w0 N0
  have e : ang N (2 * Y) = Real.arctan t := by
    unfold ang
    rw [ht, show N / (2 * Y) = (2 * Y / N)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos w0 N0)]
    ring
  rw [e]
  have tl : 2 * Y ≤ t := by
    rw [ht, le_div_iff₀ N0]; exact mul_le_of_le_one_right w0.le N1
  have th : t ≤ 2 * Y * (1 + 1 / 2 ^ 54) := by
    rw [ht, div_le_iff₀ N0]
    have c : 1 ≤ (1 + 1 / 2 ^ 54) * N := by
      have := mul_le_mul_of_nonneg_left Nl (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 54 by norm_num)
      exact le_trans (by norm_num) this
    rw [mul_assoc]
    exact le_mul_of_one_le_right w0.le c
  have t2 : t ^ 2 ≤ 1 / 2 ^ 53 := by
    have a : t ≤ 1 / 2 ^ 27 * (1 + 1 / 2 ^ 54) := by
      refine th.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
      exact (mul_le_mul_of_nonneg_left ys (by norm_num)).trans (by norm_num)
    exact (pow_le_pow_left₀ t0.le a 2).trans (by norm_num)
  have ah : Real.arctan t ≤ t := by
    have h0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 t0.le
    have := Real.le_tan h0 (Real.arctan_lt_pi_div_two t)
    rwa [Real.tan_arctan] at this
  have al : t / (1 + t ^ 2) ≤ Real.arctan t := by
    have h0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 t0.le
    have a := Real.sin_le h0
    rw [Real.sin_arctan] at a
    refine le_trans ?_ a
    have p : 1 ≤ 1 + t ^ 2 := by linarith only [sq_nonneg t]
    exact div_le_div_of_nonneg_left t0.le (Real.sqrt_pos.2 (by linarith only [p]))
      (Real.sqrt_le_iff.2 ⟨by linarith only [p], le_self_pow₀ p two_ne_zero⟩)
  have lo : Y * (1 - 1 / 2 ^ 53) ≤ Real.arctan t / 2 := by
    have a : t * (1 - 1 / 2 ^ 53) ≤ t / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have c : (1 - 1 / 2 ^ 53) * (1 + t ^ 2) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (show 1 + t ^ 2 ≤ 1 + 1 / 2 ^ 53 by
          linarith only [t2]) (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num)
        exact this.trans (by norm_num)
      rw [mul_assoc]
      exact mul_le_of_le_one_right t0.le c
    have b := mul_le_mul_of_nonneg_right tl (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num)
    have e2 : 2 * Y * (1 - 1 / 2 ^ 53) = 2 * (Y * (1 - 1 / 2 ^ 53)) := by ring
    linarith only [a, al, b, e2]
  have hi : Real.arctan t / 2 ≤ Y * (1 + 1 / 2 ^ 54) := by
    have e2 : 2 * Y * (1 + 1 / 2 ^ 54) = 2 * (Y * (1 + 1 / 2 ^ 54)) := by ring
    linarith only [ah, th, e2]
  generalize Real.arctan t / 2 = v at *
  have e1 : Y * (1 - 1 / 2 ^ 53) = Y - Y / 2 ^ 53 := by ring
  have e2 : Y * (1 + 1 / 2 ^ 54) = Y + Y / 2 ^ 53 / 2 := by ring
  have q0 : 0 ≤ Y / 2 ^ 53 := div_nonneg y0.le (by positivity)
  have big : Y / 2 ^ 53 ≤ 1 / 2 ^ 52 * v := by
    have h : Y / 2 ≤ v := by
      refine le_trans ?_ lo
      have : Y / 2 ^ 53 ≤ Y / 2 := div_le_div_of_nonneg_left y0.le (by norm_num) (by norm_num)
      linarith only [this, e1]
    have e : Y / 2 ^ 53 = 1 / 2 ^ 52 * (Y / 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [abs_le]
  constructor <;> linarith only [lo, hi, e1, e2, q0, big]

/-- `reA` from `2^500` up. -/
theorem reA_huge (x0 : 0 ≤ X) (hn : 2 ^ 500 ≤ norm X Y) :
    |reA X Y - X / norm X Y ^ 2| ≤ 1 / 2 ^ 400 * (X / norm X Y ^ 2) := by
  have ax : |X| = X := abs_of_nonneg x0
  have nsq : norm X Y ^ 2 = X ^ 2 + Y ^ 2 := norm_sq _ _
  have xn : X ≤ norm X Y := le_trans (le_of_eq ax.symm) (abs_le_norm X Y)
  generalize hh : norm X Y = h at *
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hn
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ 2 := ⟨_, rfl⟩
  rw [← hH] at nsq ⊢
  have H0 : 0 < H := hH ▸ pow_pos h0 2
  have big : (2 : ℝ) ^ 500 * h ≤ H := by
    rw [hH, sq]; exact mul_le_mul_of_nonneg_right hn h0.le
  have one_h : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by norm_num)) hn
  -- `D = (1 - X)² + Y²`
  obtain ⟨D, hD⟩ : ∃ D, D = (1 - X) ^ 2 + Y ^ 2 := ⟨_, rfl⟩
  have eD : D = H - 2 * X + 1 := by rw [hD, nsq]; ring
  have small : 3 * h ≤ H / 2 ^ 450 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ big
    have c : (3 : ℝ) * 2 ^ 450 ≤ 2 ^ 500 := by
      rw [show (500 : ℕ) = 450 + 50 by norm_num, pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_right c h0.le
    exact le_of_eq_of_le (by ring) this
  have d : |D - H| ≤ H / 2 ^ 450 := by
    refine le_trans ?_ small
    rw [eD, abs_le]; constructor <;> linarith only [x0, xn, one_h]
  have H450 : H / 2 ^ 450 ≤ H / 2 := div_le_div_of_nonneg_left H0.le (by norm_num)
    (le_self_pow₀ (by norm_num) (by norm_num))
  have D0 : H / 2 ≤ D := by
    have := (abs_le.1 d).1
    linarith only [this, H450]
  have Dp : 0 < D := lt_of_lt_of_le (by positivity) D0
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * X / D := ⟨_, rfl⟩
  have eq : qA X Y = q := by unfold qA; rw [ax, hq, hD]
  have q0 : 0 ≤ q := hq ▸ div_nonneg (by linarith only [x0]) Dp.le
  have qs : q ≤ 1 / 2 ^ 450 := by
    rw [hq, div_le_iff₀ Dp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left D0 (by positivity))
    have c : 4 * X ≤ 4 * h := mul_le_mul_of_nonneg_left xn (by norm_num)
    refine c.trans ?_
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine le_trans ?_ big
    have c2 : (4 : ℝ) * 2 ^ 450 * 2 ≤ 2 ^ 500 := by
      rw [show (500 : ℕ) = 450 + 3 + 47 by norm_num, pow_add, pow_add,
        show (4 : ℝ) * 2 ^ 450 * 2 = 2 ^ 450 * 2 ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have := mul_le_mul_of_nonneg_right c2 h0.le
    exact le_of_eq_of_le (by ring) this
  -- `log (1 + q)` is `q` to `q²`
  have lo : q - q ^ 2 ≤ Real.log (1 + q) := by
    have a := Real.le_log_one_add_of_nonneg q0
    refine le_trans ?_ a
    rw [le_div_iff₀ (by linarith only [q0])]
    have e : (q - q ^ 2) * (q + 2) = 2 * q - (q ^ 2 + q ^ 3) := by ring
    have : 0 ≤ q ^ 2 + q ^ 3 := add_nonneg (sq_nonneg _) (pow_nonneg q0 3)
    linarith only [e, this]
  have hi : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith only [q0])
    linarith only [this]
  have t : |q / 4 - X / H| ≤ 1 / 2 ^ 440 * (X / H) := by
    have e : q / 4 - X / H = X / H * ((H - D) / D) := by
      rw [hq]; field_simp
    rw [e, abs_mul, abs_of_nonneg (div_nonneg x0 H0.le), mul_comm (1 / 2 ^ 440)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg x0 H0.le)
    rw [abs_div, abs_of_pos Dp, div_le_iff₀ Dp, abs_sub_comm]
    refine d.trans ?_
    have c := mul_le_mul_of_nonneg_left D0 (show (0 : ℝ) ≤ 1 / 2 ^ 440 by positivity)
    refine le_trans ?_ c
    rw [one_div_mul_eq_div, show H / 2 / 2 ^ 440 = H / (2 * 2 ^ 440) by rw [div_div],
      ← pow_succ']
    exact div_le_div_of_nonneg_left H0.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have XH : 0 ≤ X / H := div_nonneg x0 H0.le
  have qX : q ≤ 8 * (X / H) := by
    rw [hq, div_le_iff₀ Dp]
    have c := mul_le_mul_of_nonneg_left D0 (show (0 : ℝ) ≤ 8 * (X / H) by positivity)
    refine le_trans (le_of_eq ?_) c
    field_simp; ring
  have q2 : q ^ 2 ≤ 1 / 2 ^ 440 * (X / H) := by
    have a := mul_le_mul qs qX q0 (by positivity)
    rw [sq]
    refine a.trans ?_
    have c : (1 : ℝ) / 2 ^ 450 * 8 ≤ 1 / 2 ^ 440 := by
      rw [show (450 : ℕ) = 440 + 10 by norm_num, pow_add, one_div_mul_eq_div,
        div_le_iff₀ (by positivity), one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      rw [mul_comm ((2 : ℝ) ^ 440)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_right c XH
    exact le_of_eq_of_le (by ring) this
  unfold reA; rw [eq]
  have t' := abs_le.1 t
  have s : (1 : ℝ) / 2 ^ 440 + 1 / 2 ^ 440 ≤ 1 / 2 ^ 400 := by
    have a : (1 : ℝ) / 2 ^ 440 + 1 / 2 ^ 440 = 1 / 2 ^ 439 := by
      rw [show (440 : ℕ) = 439 + 1 by norm_num, pow_succ]; ring
    rw [a]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s' := mul_le_mul_of_nonneg_right s XH
  rw [add_mul] at s'
  have q4 : 0 ≤ q ^ 2 := sq_nonneg q
  have z : 0 ≤ 1 / 2 ^ 440 * (X / H) := mul_nonneg (by positivity) XH
  rw [abs_le]; constructor <;> linarith only [lo, hi, t'.1, t'.2, q2, s', q4, z]

/-- `ang (1 - |z|²) (2Y) / 2` from `2^500` up. -/
theorem ang_huge (y0 : 0 < Y) (hn : 2 ^ 500 ≤ norm X Y) :
    |Real.pi / 2 - ang ((1 - X) * (1 + X) - Y ^ 2) (2 * Y) / 2| ≤ 1 / 2 ^ 400 := by
  have nsq : norm X Y ^ 2 = X ^ 2 + Y ^ 2 := norm_sq _ _
  have yn : Y ≤ norm X Y := (le_abs_self _).trans (abs_le_norm' X Y)
  generalize norm X Y = h at *
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hn
  have one_h : (2 : ℝ) ≤ h :=
    le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hn
  obtain ⟨N, hN⟩ : ∃ N, N = (1 - X) * (1 + X) - Y ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have eN : -N = h ^ 2 - 1 := by rw [hN, nsq]; ring
  have h2 : h * 2 ≤ h ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left one_h h0.le
  have M : h ^ 2 / 2 ≤ -N := by
    have : 4 ≤ h ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) one_h 2
      linarith only [this]
    linarith only [eN, this]
  have M0 : 0 < -N := lt_of_lt_of_le (by positivity) M
  have w0 : 0 < 2 * Y := by linarith only [y0]
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * Y / -N := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos w0 M0
  have e : ang N (2 * Y) = Real.pi - Real.arctan t := by
    unfold ang
    rw [ht, show N / (2 * Y) = -(2 * Y / -N)⁻¹ by rw [inv_div, neg_div, neg_neg], Real.arctan_neg,
      Real.arctan_inv_of_pos (div_pos w0 M0)]
    ring
  rw [e]
  have ts : t ≤ 4 / h := by
    rw [ht, div_le_div_iff₀ M0 h0]
    have a := mul_le_mul_of_nonneg_right yn (show 0 ≤ 2 * h by positivity)
    have b := mul_le_mul_of_nonneg_left M (show (0 : ℝ) ≤ 4 by norm_num)
    have e1 : 2 * Y * h = Y * (2 * h) := by ring
    have e2 : h * (2 * h) = 4 * (h ^ 2 / 2) := by ring
    linarith only [a, b, e1, e2]
  have ah : Real.arctan t ≤ t := by
    have h0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 t0.le
    have := Real.le_tan h0 (Real.arctan_lt_pi_div_two t)
    rwa [Real.tan_arctan] at this
  have a0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 t0.le
  have s : 4 / h ≤ 1 / 2 ^ 400 := by
    rw [div_le_div_iff₀ h0 (by positivity), one_mul]
    refine le_trans ?_ hn
    rw [show (500 : ℕ) = 400 + 2 + 98 by norm_num, pow_add, pow_add,
      show (4 : ℝ) * 2 ^ 400 = 2 ^ 400 * 2 ^ 2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [ah, ts, s, a0, show (0 : ℝ) ≤ 1 / 2 ^ 400 by positivity]

/-- The angle is at least `min Y 1 / 2`. -/
theorem ang_ge {N : ℝ} (y0 : 0 < Y) (hN : N ≤ 1) : min Y 1 / 2 ≤ ang N (2 * Y) := by
  have w0 : 0 < 2 * Y := by linarith only [y0]
  have a : ang 1 (2 * Y) ≤ ang N (2 * Y) := by
    unfold ang
    have := Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hN w0.le)
    linarith only [this]
  have e : ang 1 (2 * Y) = Real.arctan (2 * Y) := by
    unfold ang
    rw [one_div, Real.arctan_inv_of_pos w0]; ring
  rw [e] at a
  refine le_trans ?_ a
  obtain ⟨s, hs⟩ : ∃ s, s = min Y 1 := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ lt_min y0 one_pos
  have s1 : s ≤ 1 := hs ▸ min_le_right _ _
  have sY : s ≤ Y := hs ▸ min_le_left _ _
  rw [← hs]
  have m := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left sY (by norm_num : (0 : ℝ) ≤ 2))
  refine le_trans ?_ m
  have h0 : 0 ≤ Real.arctan (2 * s) := Real.arctan_nonneg.2 (by linarith only [s0])
  have b := Real.sin_le h0
  rw [Real.sin_arctan] at b
  refine le_trans ?_ b
  have r : √(1 + (2 * s) ^ 2) ≤ 4 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := pow_le_pow_left₀ s0.le s1 2
    rw [one_pow] at this
    have e2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    linarith only [this, e2]
  refine le_trans (le_of_eq (show s / 2 = 2 * s / 4 by ring)) ?_
  exact div_le_div_of_nonneg_left (by linarith only [s0]) (Real.sqrt_pos.2 (by positivity)) r

end Mathri.Complex.Atanh
