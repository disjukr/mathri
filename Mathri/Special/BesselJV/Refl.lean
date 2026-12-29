/-
The Wronskian `J_v·x·Y_v' - Y_v·x·J_v' = 2/π` of real order (`wr_jv`), and what it says of `f = c·J_v - s·Y_v`, as the functions of the order `-v` are:
`c·2/π = f·xY' - x·f'·Y`, `s·2/π = f·xJ' - x·f'·J`. So errors `δJ`, `δY` of `J`, `Y` give one of at most `π/2·(δJ·m_Y + δY·m_J)·(|f| + 2|x·f'|)`,
`m = max(|x·F'|, |F|/2)`, for every `c`, `s` (`refl_err`, `refl_two`): no cancellation has to be looked at. `aL` is what the rounding leaves for it.
-/
module

public import Mathri.Special.BesselJV.Hankel
import Mathri.Special.BesselJV.KInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Filter Topology Mathri.Special.BesselN

private theorem prod_lim {A B U V : ℝ → ℝ} {a : ℝ} (hU : Tendsto (fun x => U x - a * A x) atTop (𝓝 0)) (hV : Tendsto (fun x => V x - a * B x) atTop (𝓝 0))
    (hA : ∀ x, |A x| ≤ 1) (hB : ∀ x, |B x| ≤ 1) : Tendsto (fun x => U x * V x - a ^ 2 * (A x * B x)) atTop (𝓝 0) := by
  have m := (hU.abs.mul (hV.abs.add_const |a|)).add (hV.abs.const_mul |a|)
  simp only [abs_zero, zero_add, zero_mul, mul_zero, add_zero] at m
  refine squeeze_zero_norm (fun x => ?_) m
  rw [Real.norm_eq_abs, show U x * V x - a ^ 2 * (A x * B x) = (U x - a * A x) * ((V x - a * B x) + a * B x) + a * A x * (V x - a * B x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hB x)) _)) (abs_nonneg _)
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hA x)) (abs_nonneg _)

/-- **The Wronskian.** -/
theorem wr_jv {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : jV v x * yD v x - yV v x * jD v x = 2 / Real.pi := by
  refine const_inf (f := fun x => jV v x * yD v x - yV v x * jD v x) (fun x hx => ?_) ?_ hx
  · have y := yV_eq (.inl hv) hx
    exact (((jV_has v hx).mul y.2).sub (y.1.mul (jD_has v hx))).congr_deriv (by ring)
  · have v1 := add_nonneg hv zero_le_one
    have h1 := prod_lim (asy_jV v1) (asy_yV hv) (fun x => Real.abs_cos_le_one _) (fun x => Real.abs_cos_le_one _)
    have h2 := prod_lim (asy_jV hv) (asy_yV v1) (fun x => Real.abs_cos_le_one _) (fun x => Real.abs_cos_le_one _)
    have a2 : √(2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by have := Real.pi_pos; positivity)
    have s := (h1.sub h2).add_const (2 / Real.pi)
    rw [sub_zero, zero_add] at s
    refine s.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have q := Real.sq_sqrt hx.le
    have r := Real.sin_sq_add_cos_sq (x + (-(Real.pi / 4) - v * (Real.pi / 2)))
    rw [show x + (-(Real.pi / 4) - (v + 1) * (Real.pi / 2)) = x + (-(Real.pi / 4) - v * (Real.pi / 2)) - Real.pi / 2 by ring,
      show x + (-(Real.pi / 4) - v * (Real.pi / 2) - Real.pi / 2) = x + (-(Real.pi / 4) - v * (Real.pi / 2)) - Real.pi / 2 by ring,
      show x + (-(Real.pi / 4) - (v + 1) * (Real.pi / 2) - Real.pi / 2) = x + (-(Real.pi / 4) - v * (Real.pi / 2)) - Real.pi by ring,
      Real.cos_sub_pi_div_two, Real.cos_sub_pi, a2, jD, yD]
    linear_combination (jV (v + 1) x * yV v x - jV v x * yV (v + 1) x) * q - 2 / Real.pi * r

/-- `max(|x·F'|, |F|/2)`. -/
noncomputable def mF (F D : ℝ) : ℝ := max |D| (|F| / 2)

private theorem pair_le (f g F D : ℝ) : |f * D - g * F| ≤ mF F D * (|f| + 2 * |g|) := by
  have a := abs_sub (f * D) (g * F)
  rw [abs_mul, abs_mul] at a
  have b := mul_le_mul_of_nonneg_left (le_max_left |D| (|F| / 2)) (abs_nonneg f)
  have c := mul_le_mul_of_nonneg_left (le_max_right |D| (|F| / 2)) (abs_nonneg g)
  rw [mF]; linarith only [a, b, c]

/-- What one rounding of binary32 leaves for the error before it, in units of `2^-25`: `f` the value, `d = x·f'`. It is `|f| + |d|` or `2|d|`, and not
`|f| + 2|d|`, as the rounded value can be in the next binade, where the grid is twice as wide (`Mathri.Special.BesselJV.F32.rnd_al`). -/
noncomputable def aL (f d : ℝ) : ℝ := max (|f| + |d|) (2 * |d|)

theorem aL_1 (f d : ℝ) : |f| + |d| ≤ aL f d := le_max_left _ _
theorem aL_2 (f d : ℝ) : 2 * |d| ≤ aL f d := le_max_right _ _
theorem aL_nonneg (f d : ℝ) : 0 ≤ aL f d := (by positivity : 0 ≤ |f| + |d|).trans (aL_1 f d)
theorem aL_cv (f d : ℝ) : |f| + 2 * |d| ≤ 3 / 2 * aL f d := by linarith only [aL_1 f d, aL_2 f d]

/-- `α·|f| + β·|d|` for `0 ≤ α ≤ ε`, `α + β ≤ 2ε`. -/
theorem aL_mix {α β ε : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ ε) (h2 : α + β ≤ 2 * ε) (f d : ℝ) : α * |f| + β * |d| ≤ ε * aL f d := by
  have p := mul_le_mul_of_nonneg_right h2 (abs_nonneg d)
  rw [aL]
  rcases le_total |d| |f| with h | h
  · rw [max_eq_left (by linarith only [h])]
    linarith only [p, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [max_eq_right (by linarith only [h])]
    linarith only [p, mul_le_mul_of_nonneg_left h h0]

section
variable {J dj Y dy : ℝ} (w : J * dy - Y * dj = 2 / Real.pi)
include w

/-- **The reflected error, any `c` and `s`.** -/
theorem refl_err (c s : ℝ) {eJ eY δJ δY : ℝ} (hJ : |eJ| ≤ δJ) (hY : |eY| ≤ δY) :
    |c * eJ - s * eY| ≤ Real.pi / 2 * (δJ * mF Y dy + δY * mF J dj) * (|c * J - s * Y| + 2 * |c * dj - s * dy|) := by
  have hp := Real.pi_pos
  have w' : Real.pi * (J * dy - Y * dj) = 2 := by rw [w]; field_simp
  have c1 : c = Real.pi / 2 * ((c * J - s * Y) * dy - (c * dj - s * dy) * Y) := by linear_combination (-c / 2) * w'
  have s1 : s = Real.pi / 2 * ((c * J - s * Y) * dj - (c * dj - s * dy) * J) := by linear_combination (-s / 2) * w'
  have hc := pair_le (c * J - s * Y) (c * dj - s * dy) Y dy
  have hs := pair_le (c * J - s * Y) (c * dj - s * dy) J dj
  set A := |c * J - s * Y| + 2 * |c * dj - s * dy|
  have hc' : |c| ≤ Real.pi / 2 * (mF Y dy * A) := by
    have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Real.pi / 2)
    rw [← abs_of_pos (by positivity : 0 < Real.pi / 2), ← abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2), ← c1] at h
    exact h
  have hs' : |s| ≤ Real.pi / 2 * (mF J dj * A) := by
    have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.pi / 2)
    rw [← abs_of_pos (by positivity : 0 < Real.pi / 2), ← abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2), ← s1] at h
    exact h
  have t := abs_sub (c * eJ) (s * eY)
  rw [abs_mul, abs_mul] at t
  have a := mul_le_mul hc' hJ (abs_nonneg _) ((abs_nonneg _).trans hc')
  have b := mul_le_mul hs' hY (abs_nonneg _) ((abs_nonneg _).trans hs')
  linarith only [t, a, b]

/-- The same, `f` and `x·f'` apart. -/
theorem refl_two (c s : ℝ) {eJ eY δJ δY : ℝ} (hJ : |eJ| ≤ δJ) (hY : |eY| ≤ δY) :
    |c * eJ - s * eY| ≤ Real.pi / 2 * ((δJ * |dy| + δY * |dj|) * |c * J - s * Y| + (δJ * |Y| + δY * |J|) * |c * dj - s * dy|) := by
  have hp := Real.pi_pos
  have w' : Real.pi * (J * dy - Y * dj) = 2 := by rw [w]; field_simp
  have e : c * eJ - s * eY = Real.pi / 2 * ((eJ * dy - eY * dj) * (c * J - s * Y) - (eJ * Y - eY * J) * (c * dj - s * dy)) := by
    linear_combination (-(c * eJ - s * eY) / 2) * w'
  have t : ∀ p q : ℝ, |eJ * p - eY * q| ≤ δJ * |p| + δY * |q| := fun p q => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hJ (abs_nonneg _)) (mul_le_mul_of_nonneg_right hY (abs_nonneg _))
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (t _ _) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (t _ _) (abs_nonneg _))

end

/-- One sign or the other: `|f|` or `|x·f'|` is the sum of its parts. -/
theorem signs (c s : ℝ) : (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |c * a + s * b| = |c| * a + |s| * b) ∨ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |c * a - s * b| = |c| * a + |s| * b := by
  rcases le_total 0 c with hc | hc <;> rcases le_total 0 s with hs | hs
  · left; intro a b ha hb; rw [abs_of_nonneg hc, abs_of_nonneg hs, abs_of_nonneg (by positivity)]
  · right; intro a b ha hb; rw [abs_of_nonneg hc, abs_of_nonpos hs, abs_of_nonneg (by linarith only [mul_nonneg hc ha, mul_nonneg (neg_nonneg.2 hs) hb])]; ring
  · right; intro a b ha hb; rw [abs_of_nonpos hc, abs_of_nonneg hs, abs_of_nonpos (by linarith only [mul_nonneg (neg_nonneg.2 hc) ha, mul_nonneg hs hb])]; ring
  · left; intro a b ha hb
    rw [abs_of_nonpos hc, abs_of_nonpos hs, abs_of_nonpos (by linarith only [mul_nonneg (neg_nonneg.2 hc) ha, mul_nonneg (neg_nonneg.2 hs) hb])]; ring

section
variable {J dj Y dy ε : ℝ} {c s : ℝ}

private theorem rel (hJ : 0 < J) {eJ eY K : ℝ} (h : |c| * J + |s| * -Y ≤ K * aL (c * J - s * Y) (c * dj - s * dy))
    (e1 : |eJ| ≤ ε * J) (e2 : |eY| ≤ ε * -Y) : |c * eJ - s * eY| ≤ K * ε * aL (c * J - s * Y) (c * dj - s * dy) := by
  have ε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans e1) hJ
  have t := abs_sub (c * eJ) (s * eY)
  rw [abs_mul, abs_mul] at t
  have a := mul_le_mul_of_nonneg_left e1 (abs_nonneg c)
  have b := mul_le_mul_of_nonneg_left e2 (abs_nonneg s)
  have m := mul_le_mul_of_nonneg_left h ε0
  linarith only [t, a, b, m]

/-- **Small orders and small `x`**, where `x·J'` is no multiple of `J` any more: `c`, `s` are `cos(πa)`, `sin(πa)` for `J_{-a}` and `sin(πa)`,
`-cos(πa)` for `Y_{-a}`. Where `c ≤ |s|` a multiple of `J` in `x·Y' - |x·J'|` is enough, and else one of `J` and `|Y|` in `x·J'` and `x·Y'`. -/
theorem refl_low {eJ eY : ℝ} (hJ : 0 < J) (hY : Y < 0)
    (cs : 0 ≤ c ∧ 0 ≤ s ∨ 0 ≤ c ∧ s ≤ 0 ∧ (c ≤ -s ∧ 1 / 3 * J ≤ dy - |dj| ∨ 1 / 7 * J ≤ dj ∧ 1 / 7 * -Y ≤ dy)) (e1 : |eJ| ≤ ε * J) (e2 : |eY| ≤ ε * -Y) :
    |c * eJ - s * eY| ≤ 7 / 2 * ε * aL (c * J - s * Y) (c * dj - s * dy) := by
  refine rel hJ ?_ e1 e2
  have y0 : 0 ≤ -Y := by linarith only [hY]
  have a1 := aL_1 (c * J - s * Y) (c * dj - s * dy)
  have a2 := aL_2 (c * J - s * Y) (c * dj - s * dy)
  have g0 := abs_nonneg (c * dj - s * dy)
  have f0 := abs_nonneg (c * J - s * Y)
  rcases cs with ⟨hc, hs⟩ | ⟨hc, hs, ⟨h, hd⟩ | ⟨h1, h2⟩⟩
  · rw [abs_of_nonneg hc, abs_of_nonneg hs]
    linarith only [le_abs_self (c * J - s * Y), a1, g0, f0]
  · rw [abs_of_nonneg hc, abs_of_nonpos hs]
    have d0 : 0 ≤ dy := by linarith only [hJ, hd, abs_nonneg dj]
    have b1 := mul_le_mul_of_nonneg_left hd hc
    have b2 := mul_le_mul_of_nonneg_left (neg_abs_le dj) hc
    have b3 := mul_le_mul_of_nonneg_right h d0
    have b : c * (1 / 3 * J) ≤ |c * dj - s * dy| := le_trans (by linarith only [b1, b2, b3]) (le_abs_self _)
    linarith only [neg_abs_le (c * J - s * Y), b, a1, a2]
  · rw [abs_of_nonneg hc, abs_of_nonpos hs]
    have b1 := mul_le_mul_of_nonneg_left h1 hc
    have b2 := mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hs)
    linarith only [b1, b2, le_abs_self (c * dj - s * dy), a2]
end

end Mathri.Special.BesselJV
