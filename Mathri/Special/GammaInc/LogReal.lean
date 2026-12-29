/-
`r - log(1 + r)` for `r = y + l`, `|y| ≤ 0.0086`, `l` much smaller, against `y²(1/2 + y·V + l·v) + 2y·l·b`, the form in which the program
computes it: `V` a polynomial of degree 9, `v` and `b` the rounded values of `V` and of the bracket.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

/-- `r - log(1 + r)`. -/
noncomputable def lgr (r : ℝ) : ℝ := r - Real.log (1 + r)

theorem lgr_add {y l : ℝ} (hy : |y| ≤ 1 / 100) (hl : |l| ≤ 1 / 100) : |lgr (y + l) - (lgr y + l * (y - y ^ 2 + y ^ 3))| ≤ 2 * |l| * |y| ^ 4 + 2 * l ^ 2 := by
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have p : 0 < 1 + y := by linarith only [y1]
  set q := l / (1 + y)
  have e : l = q * (1 + y) := by simp only [q]; field_simp
  have aq : |q| ≤ 102 / 100 * |l| := by
    simp only [q]; rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    have := mul_le_mul_of_nonneg_left (by linarith only [y1] : (99 / 100 : ℝ) ≤ 1 + y) (by positivity : 0 ≤ 102 / 100 * |l|)
    linarith only [this, abs_nonneg l]
  have q1 : |q| ≤ 11 / 1000 := aq.trans (by linarith only [hl])
  obtain ⟨q2, q3⟩ := abs_le.1 q1
  have lg : Real.log (1 + (y + l)) = Real.log (1 + y) + Real.log (1 + q) := by
    rw [← Real.log_mul p.ne' (by linarith only [q2])]; congr 1; linear_combination e
  have a : |Real.log (1 + q) - q| ≤ 103 / 100 * q ^ 2 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -q) (by rw [abs_neg]; linarith only [q1]) 1
    simp only [Finset.sum_range_one, abs_neg, sub_neg_eq_add] at h
    norm_num at h
    rw [show Real.log (1 + q) - q = -q + Real.log (1 + q) by ring]
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith only [q1])]
    have := mul_le_mul_of_nonneg_left (by linarith only [q1] : (989 / 1000 : ℝ) ≤ 1 - |q|) (by positivity : 0 ≤ 103 / 100 * q ^ 2)
    linarith only [this, sq_nonneg q]
  have e2 : lgr (y + l) - (lgr y + l * (y - y ^ 2 + y ^ 3)) = -(Real.log (1 + q) - q) + -(q * y ^ 4) := by
    unfold lgr; rw [lg]; linear_combination (1 - y + y ^ 2 - y ^ 3) * e
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul, abs_pow]
  have b1 := mul_le_mul_of_nonneg_right aq (by positivity : 0 ≤ |y| ^ 4)
  have b2 : q ^ 2 ≤ (102 / 100 * |l|) ^ 2 := by rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg _) aq 2
  rw [mul_pow, sq_abs] at b2
  linarith only [a, b1, b2, sq_nonneg l, mul_nonneg (abs_nonneg l) (by positivity : 0 ≤ |y| ^ 4)]

/-- The bracket of `r²`, to `r^12`. -/
noncomputable def lgS (y : ℝ) : ℝ :=
  1 / 2 + y * (-(1 / 3) + y * ((y ^ 2) ^ 2 * ((y ^ 2) ^ 2 * (1 / 12) + (y ^ 2 * (y * (-(1 / 11)) + 1 / 10) + (y * (-(1 / 9)) + 1 / 8))) +
    (y ^ 2 * (y * (-(1 / 7)) + 1 / 6) + (y * (-(1 / 5)) + 1 / 4))))

theorem lgr_near {y : ℝ} (hy : |y| ≤ 86 / 10000) : |lgr y - y ^ 2 * lgS y| ≤ 1 / 2 ^ 74 * y ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith only [hy]) 12
  rw [abs_neg, sub_neg_eq_add] at h
  have e : lgr y - y ^ 2 * lgS y = -(∑ i ∈ Finset.range 12, (-y) ^ (i + 1) / (i + 1) + Real.log (1 + y)) := by
    unfold lgr lgS; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e, abs_neg]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith only [hy])]
  have a : |y| ^ 11 ≤ (86 / 10000) ^ 11 := pow_le_pow_left₀ (abs_nonneg _) hy 11
  have b : (86 / 10000 : ℝ) ^ 11 ≤ 1 / 2 ^ 75 := by norm_num
  have c := mul_le_mul_of_nonneg_left (a.trans b) (sq_nonneg y)
  have d := mul_le_mul_of_nonneg_left (by linarith only [hy] : (1 / 2 : ℝ) ≤ 1 - |y|) (by positivity : 0 ≤ 1 / 2 ^ 74 * y ^ 2)
  rw [show |y| ^ (12 + 1) = |y| ^ 2 * |y| ^ 11 by ring, sq_abs]
  refine c.trans (le_trans (le_of_eq ?_) d); ring

/-- The polynomial with the program's coefficients and `w` for `y²`. -/
noncomputable def lgP (c12 c11 c10 c9 c8 c7 c6 c5 c4 w y : ℝ) : ℝ :=
  w * w * (w * w * c12 + (w * (y * c11 + c10) + (y * c9 + c8))) + (w * (y * c7 + c6) + (y * c5 + c4))

theorem lgP_near {c12 c11 c10 c9 c8 c7 c6 c5 c4 w y ρ : ℝ} (h12 : |c12 - 1 / 12| ≤ 1 / 2 ^ 56) (h11 : |c11 - -(1 / 11)| ≤ 1 / 2 ^ 56)
    (h10 : |c10 - 1 / 10| ≤ 1 / 2 ^ 56) (h9 : |c9 - -(1 / 9)| ≤ 1 / 2 ^ 56) (h8 : |c8 - 1 / 8| ≤ 1 / 2 ^ 56) (h7 : |c7 - -(1 / 7)| ≤ 1 / 2 ^ 56)
    (h6 : |c6 - 1 / 6| ≤ 1 / 2 ^ 56) (h5 : |c5 - -(1 / 5)| ≤ 1 / 2 ^ 56) (h4 : |c4 - 1 / 4| ≤ 1 / 2 ^ 56) (hy : |y| ≤ ρ) (hρ : ρ ≤ 86 / 10000)
    (hw : |w - y ^ 2| ≤ 1 / 2 ^ 52 * ρ ^ 2) :
    |lgP c12 c11 c10 c9 c8 c7 c6 c5 c4 w y - lgP (1 / 12) (-(1 / 11)) (1 / 10) (-(1 / 9)) (1 / 8) (-(1 / 7)) (1 / 6) (-(1 / 5)) (1 / 4) (y ^ 2) y| ≤
      1 / 2 ^ 55 := by
  have r0 : 0 ≤ ρ := (abs_nonneg _).trans hy
  have r2 : ρ ^ 2 ≤ 1 / 10000 := by nlinarith only [r0, hρ]
  have hy' : |y| ≤ 1 / 100 := by linarith only [hy, hρ]
  have y2 : y ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hy' 2).trans (by norm_num)
  have hd : |w - y ^ 2| ≤ 1 / 2 ^ 65 := hw.trans (by linarith only [r2])
  have w1 : |w| ≤ 11 / 100000 := by
    have := abs_add_le (w - y ^ 2) (y ^ 2)
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg y)] at this
    have : (1 : ℝ) / 2 ^ 65 ≤ 1 / 100000 := by norm_num
    linarith only [‹|w| ≤ _›, hd, y2, this]
  -- the coefficients
  have s1 : ∀ {a b c : ℝ}, |a| ≤ 1 / 100 → |b - c| ≤ 1 / 2 ^ 56 → |a * b - a * c| ≤ 1 / 100 * (1 / 2 ^ 56) := fun ha hb => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have ww : |w * w| ≤ 1 / 100 := by
    rw [abs_mul]; exact (mul_le_mul w1 w1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have pr : ∀ {b0 b1 c0 c1 : ℝ}, |b0 - c0| ≤ 1 / 2 ^ 56 → |b1 - c1| ≤ 1 / 2 ^ 56 → |(y * b1 + b0) - (y * c1 + c0)| ≤ 101 / 100 * (1 / 2 ^ 56) :=
    fun h0 h1 => by
      have := (abs_add_le _ _).trans (add_le_add (s1 hy' h1) h0)
      refine (le_of_eq ?_).trans (this.trans (by norm_num)); congr 1; ring
  have mid : ∀ {W X Y δ : ℝ}, |W| ≤ 1 / 100 → |X - Y| ≤ δ → |W * X - W * Y| ≤ 1 / 100 * δ := fun hW h => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hW h (abs_nonneg _) (by norm_num)
  have wl : |w| ≤ 1 / 100 := by linarith only [w1]
  have p1 := pr h10 h11
  have p2 := pr h8 h9
  have p3 := pr h6 h7
  have p4 := pr h4 h5
  have k1 := (abs_add_le _ _).trans (add_le_add (mid ww h12) ((abs_add_le _ _).trans (add_le_add (mid wl p1) p2)))
  have k2 := (abs_add_le _ _).trans (add_le_add (mid wl p3) p4)
  have k1' : |(w * w * c12 + (w * (y * c11 + c10) + (y * c9 + c8))) - (w * w * (1 / 12) + (w * (y * (-(1 / 11)) + 1 / 10) + (y * (-(1 / 9)) + 1 / 8)))| ≤
      104 / 100 * (1 / 2 ^ 56) := by
    refine (le_of_eq ?_).trans (k1.trans (by norm_num)); congr 1; ring
  have k := (abs_add_le _ _).trans (add_le_add (mid ww k1') k2)
  have A : |lgP c12 c11 c10 c9 c8 c7 c6 c5 c4 w y - lgP (1 / 12) (-(1 / 11)) (1 / 10) (-(1 / 9)) (1 / 8) (-(1 / 7)) (1 / 6) (-(1 / 5)) (1 / 4) w y| ≤
      104 / 100 * (1 / 2 ^ 56) := by
    refine (le_of_eq ?_).trans (k.trans (by norm_num)); congr 1; unfold lgP; ring
  -- `w` for `y²`
  have B : |lgP (1 / 12) (-(1 / 11)) (1 / 10) (-(1 / 9)) (1 / 8) (-(1 / 7)) (1 / 6) (-(1 / 5)) (1 / 4) w y -
      lgP (1 / 12) (-(1 / 11)) (1 / 10) (-(1 / 9)) (1 / 8) (-(1 / 7)) (1 / 6) (-(1 / 5)) (1 / 4) (y ^ 2) y| ≤ 1 * (1 / 2 ^ 65) := by
    obtain ⟨a1, a2⟩ := abs_le.1 w1
    obtain ⟨b1, b2⟩ := abs_le.1 hy'
    have b0 := sq_nonneg y
    have e : lgP (1 / 12) (-(1 / 11)) (1 / 10) (-(1 / 9)) (1 / 8) (-(1 / 7)) (1 / 6) (-(1 / 5)) (1 / 4) w y -
        lgP (1 / 12) (-(1 / 11)) (1 / 10) (-(1 / 9)) (1 / 8) (-(1 / 7)) (1 / 6) (-(1 / 5)) (1 / 4) (y ^ 2) y =
        ((w + y ^ 2) * (w * w + y ^ 2 * y ^ 2) * (1 / 12) + ((w * w + w * y ^ 2 + y ^ 2 * y ^ 2) * (y * (-(1 / 11)) + 1 / 10) +
          ((w + y ^ 2) * (y * (-(1 / 9)) + 1 / 8) + (y * (-(1 / 7)) + 1 / 6)))) * (w - y ^ 2) := by unfold lgP; ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ hd (abs_nonneg _) zero_le_one
    generalize y ^ 2 = Y at *
    have Yl : |Y| ≤ 1 / 100 := by rw [abs_of_nonneg b0]; linarith only [y2]
    have sm : ∀ {p q : ℝ}, |p| ≤ 1 / 50 → |q| ≤ 1 → |p * q| ≤ 1 / 50 := fun hp hq => by
      rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have m1 : ∀ {p q : ℝ}, |p| ≤ 1 / 100 → |q| ≤ 1 / 100 → |p * q| ≤ 1 / 10000 := fun hp hq => by
      rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have t1 : |w + Y| ≤ 1 / 50 := (abs_add_le _ _).trans (by linarith only [wl, Yl])
    have t2 : |w * w + Y * Y| ≤ 1 := (abs_add_le _ _).trans (by linarith only [m1 wl wl, m1 Yl Yl])
    have t3 : |w * w + w * Y + Y * Y| ≤ 1 / 50 := (abs_add_three _ _ _).trans (by linarith only [m1 wl wl, m1 wl Yl, m1 Yl Yl])
    have l1 : ∀ {b0' b1' : ℝ}, |b0'| ≤ 1 / 5 → |b1'| ≤ 1 / 5 → |y * b1' + b0'| ≤ 1 / 4 := @fun b0' b1' h0 h1 => by
      have : |y * b1'| ≤ 1 / 100 * (1 / 5) := by rw [abs_mul]; exact mul_le_mul hy' h1 (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (by linarith only [this, h0])
    have u1 := l1 (b0' := 1 / 10) (b1' := -(1 / 11)) (by norm_num) (by norm_num)
    have u2 := l1 (b0' := 1 / 8) (b1' := -(1 / 9)) (by norm_num) (by norm_num)
    have u3 := l1 (b0' := 1 / 6) (b1' := -(1 / 7)) (by norm_num) (by norm_num)
    have g1 := sm (sm t1 t2 |>.trans (by norm_num : (1 : ℝ) / 50 ≤ 1 / 50)) (by norm_num : |(1 : ℝ) / 12| ≤ 1)
    have g2 := sm t3 (u1.trans (by norm_num))
    have g3 := sm t1 (u2.trans (by norm_num))
    refine (abs_add_le _ _).trans ((add_le_add g1 ((abs_add_le _ _).trans (add_le_add g2 ((abs_add_le _ _).trans (add_le_add g3 u3))))).trans ?_)
    norm_num
  exact (abs_sub_le _ _ _).trans ((add_le_add A B).trans (by norm_num))

end Mathri.Special.GammaInc
