/-
`I_x(a, b)` for tiny parameters, by which the binary64 program scales them by `c = 2^300`:

* both tiny: `I_x(c·a, c·b)` is `I_x(a, b)` (`inc_both`);
* `b` alone: `I_x(a, c·b)` is `c·I_x(a, b)` (`inc_one`);
* `a` alone: `I_x(a, b)` is 1, for `c·a` too (`inc_top`),

each within `2^-58`, relative. All of it is `∫_0^x t^(a-1)·(1-t)^(b-1) dt = 1/a` up to 800 (`iJ_near`).
-/
module

public import Mathri.Special.BetaincReg.Spec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set MeasureTheory intervalIntegral

set_option exponentiation.threshold 2000

/-- `∫_0^x t^(a-1)·(1-t)^(b-1) dt`. -/
noncomputable def iJ (a b x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)

section
variable {a b b' x : ℝ}

private theorem ii (ha : 0 < a) (h0 : 0 ≤ x) (h1 : x < 1) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x := by
  refine (intervalIntegrable_rpow' (by linarith only [ha])).mul_continuousOn ?_
  rw [uIcc_of_le h0]
  exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith only [ht.2, h1])

private theorem ip (ha : 0 < a) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x := intervalIntegrable_rpow' (by linarith only [ha])

private theorem pow_int (ha : 0 < a) : ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / a := by
  rw [integral_rpow (Or.inl (by linarith only [ha])), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

theorem iJ_pos (ha : 0 < a) (h0 : 0 < x) (h1 : x < 1) : 0 < iJ a b x :=
  intervalIntegral_pos_of_pos_on (ii ha h0.le h1) (fun t ht => mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith only [ht.2, h1]) _)) h0

/-- `I_x(a, b)` by the two integrals. -/
theorem inc_iJ (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : betainc a b x = iJ a b x / (iJ a b x + iJ b a (1 - x)) := by
  have s := betainc_add_betainc ha hb h0.le h1.le
  have β := ProbabilityTheory.beta_pos ha hb
  have e : ProbabilityTheory.beta b a = ProbabilityTheory.beta a b := by unfold ProbabilityTheory.beta; rw [mul_comm (Real.Gamma b), add_comm b a]
  have s' : iJ a b x / ProbabilityTheory.beta a b + iJ b a (1 - x) / ProbabilityTheory.beta a b = 1 := by unfold betainc at s; rw [e] at s; exact s
  rw [← add_div, div_eq_one_iff_eq β.ne'] at s'
  rw [s']; rfl

theorem iJ_up (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : iJ a b x ≤ 1 / a + -Real.log (1 - x) := by
  have c : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (uIcc 0 x) := by
    rw [uIcc_of_le h0.le]
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht => by linarith only [ht.2, h1]
  have e : ∫ t in (0 : ℝ)..x, (1 - t)⁻¹ = -Real.log (1 - x) := by
    have := integral_comp_sub_left (a := 0) (b := x) (fun u : ℝ => u⁻¹) 1
    rw [this, sub_zero, integral_inv_of_pos (by linarith only [h1]) one_pos, one_div, Real.log_inv]
  refine (integral_mono_on_of_le_Ioo h0.le (ii ha h0.le h1) ((ip ha).add c.intervalIntegrable) fun t ht => ?_).trans ?_
  · have t0 := ht.1
    have z0 : 0 < 1 - t := by linarith only [ht.2, h1]
    have p : t ^ (a - 1) * t ≤ 1 := by
      have := Real.rpow_add_one t0.ne' (a - 1)
      rw [← this, sub_add_cancel]; exact Real.rpow_le_one t0.le (by linarith only [ht.2, h1]) ha.le
    have q : (1 - t) ^ (b - 1) ≤ (1 - t)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge z0 (by linarith only [t0]) (by linarith only [hb])
    refine (mul_le_mul_of_nonneg_left q (Real.rpow_nonneg t0.le _)).trans ?_
    have e : t ^ (a - 1) * (1 - t)⁻¹ = t ^ (a - 1) + t ^ (a - 1) * t * (1 - t)⁻¹ := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right p (inv_pos.2 z0).le
    linarith only [this]
  · rw [integral_add (ip ha) c.intervalIntegrable, pow_int ha, e]
    have := div_le_div_of_nonneg_right (Real.rpow_le_one h0.le h1.le ha.le) ha.le
    linarith only [this]

private theorem pw_low (ha : 0 < a) (h0 : 0 < x) : 1 / a + Real.log x ≤ x ^ a / a := by
  have := Real.add_one_le_exp (Real.log x * a)
  rw [← Real.rpow_def_of_pos h0] at this
  rw [le_div_iff₀ ha, add_mul, one_div, inv_mul_cancel₀ ha.ne']
  linarith only [this]

theorem iJ_lo (ha : 0 < a) (b1 : b ≤ 1) (h0 : 0 < x) (h1 : x < 1) : 1 / a + Real.log x ≤ iJ a b x := by
  refine (pw_low ha h0).trans ?_
  rw [← pow_int ha]
  refine integral_mono_on_of_le_Ioo h0.le (ip ha) (ii ha h0.le h1) fun t ht => ?_
  have q : 1 ≤ (1 - t) ^ (b - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [b1])
  exact le_mul_of_one_le_right (Real.rpow_nonneg ht.1.le _) q

theorem iJ_up1 (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < x) (h1 : x < 1) : iJ a b x ≤ 1 / a := by
  refine (integral_mono_on_of_le_Ioo h0.le (ii ha h0.le h1) (ip ha) fun t ht => ?_).trans ?_
  · exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_le_one (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [hb]))
  · rw [pow_int ha]; exact div_le_div_of_nonneg_right (Real.rpow_le_one h0.le h1.le ha.le) ha.le

theorem iJ_mono {z : ℝ} (ha : 0 < a) (h0 : 0 < z) (hz : z ≤ x) (h1 : x < 1) : iJ a b z ≤ iJ a b x := by
  refine integral_mono_interval le_rfl h0.le hz ?_ (ii ha (h0.le.trans hz) h1)
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith only [ht.2, h1]) _)

theorem iJ_lo1 {z : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < z) (hz : z ≤ x) (h1 : x < 1) (hd : b * z ≤ 1) : 1 / a + Real.log z - 1 ≤ iJ a b x := by
  have z1 : z < 1 := hz.trans_lt h1
  refine le_trans ?_ (iJ_mono ha h0 hz h1)
  have k : ∫ t in (0 : ℝ)..z, (t ^ (a - 1) - b) = z ^ a / a - b * z := by
    rw [integral_sub (ip ha) intervalIntegrable_const, pow_int ha, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have : z ^ a / a - b * z ≤ iJ a b z := by
    rw [← k]
    refine integral_mono_on_of_le_Ioo h0.le ((ip ha).sub intervalIntegrable_const) (ii ha h0.le z1) fun t ht => ?_
    have t0 := ht.1
    have t1 : t < 1 := ht.2.trans z1
    have q1 : 1 + b * -t ≤ (1 + -t) ^ b := one_add_mul_self_le_rpow_one_add (by linarith only [t1]) hb
    have q2 : (1 - t) ^ b ≤ (1 - t) ^ (b - 1) := Real.rpow_le_rpow_of_exponent_ge (by linarith only [t1]) (by linarith only [t0]) (by linarith only)
    have p : t ^ (a - 1) * t ≤ 1 := by
      rw [← Real.rpow_add_one t0.ne' (a - 1), sub_add_cancel]; exact Real.rpow_le_one t0.le t1.le ha.le
    rw [← sub_eq_add_neg] at q1
    have r := mul_le_mul_of_nonneg_left (q1.trans q2) (Real.rpow_nonneg t0.le (a - 1))
    have r2 := mul_le_mul_of_nonneg_left p (by linarith only [hb] : 0 ≤ b)
    change t ^ (a - 1) - b ≤ t ^ (a - 1) * (1 - t) ^ (b - 1)
    linarith only [r, r2]
  have := pw_low ha h0
  linarith only [this, hd, ‹z ^ a / a - b * z ≤ iJ a b z›]

private theorem lg (h0 : 1 / 2 ^ 1074 ≤ x) : -745 ≤ Real.log x := by
  have p : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  refine le_trans ?_ (Real.log_le_log p h0)
  rw [one_div, Real.log_inv, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith only [this]

/-- **The integral is `1/a`**, up to 800. -/
theorem iJ_near (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 2 ^ 1024) (h0 : 1 / 2 ^ 1074 ≤ x) (h1 : 1 / 2 ^ 1074 ≤ 1 - x) : |iJ a b x - 1 / a| ≤ 800 := by
  have p : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have x0 := lt_of_lt_of_le p h0
  have x1 : x < 1 := by linarith only [p, h1]
  have l0 := lg h0
  have l1 := lg h1
  rcases le_total b 1 with c | c
  · have u := iJ_up ha hb x0 x1
    have l := iJ_lo ha c x0 x1
    exact abs_le.2 ⟨by linarith only [l, l0], by linarith only [u, l1]⟩
  · have u := iJ_up1 ha c x0 x1
    have hz : 0 < min x (1 / b) := lt_min x0 (by positivity)
    have l := iJ_lo1 ha c hz (min_le_left _ _) x1 (by
      have := mul_le_mul_of_nonneg_left (min_le_right x (1 / b)) hb.le
      rwa [mul_one_div_cancel hb.ne'] at this)
    have l2 : -745 ≤ Real.log (min x (1 / b)) := lg (le_min h0 (one_div_le_one_div_of_le hb (hb1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
    exact abs_le.2 ⟨by linarith only [l, l2], by linarith only [u]⟩

/-- A larger `b`. -/
theorem iJ_b (ha : 0 < a) (h : b ≤ b') (h0 : 0 < x) (h1 : 1 / 2 ^ 1074 ≤ 1 - x) :
    iJ a b' x ≤ iJ a b x ∧ (1 - 745 * (b' - b)) * iJ a b x ≤ iJ a b' x := by
  have x1 : x < 1 := by linarith only [h1, (by positivity : (0 : ℝ) < 1 / 2 ^ 1074)]
  constructor
  · refine integral_mono_on_of_le_Ioo h0.le (ii ha h0.le x1) (ii ha h0.le x1) fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by linarith only [ht.2, x1]) (by linarith only [ht.1]) (by linarith only [h]))
      (Real.rpow_nonneg ht.1.le _)
  · unfold iJ
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo h0.le ((ii ha h0.le x1).const_mul _) (ii ha h0.le x1) fun t ht => ?_
    have z0 : 0 < 1 - t := by linarith only [ht.2, x1]
    have zx : 1 - x ≤ 1 - t := by linarith only [ht.2]
    have l := (lg h1).trans (Real.log_le_log (by linarith only [x1]) zx)
    have k : 1 - 745 * (b' - b) ≤ (1 - t) ^ (b' - b) := by
      rw [Real.rpow_def_of_pos z0]
      have e := Real.add_one_le_exp (Real.log (1 - t) * (b' - b))
      have := mul_le_mul_of_nonneg_right l (sub_nonneg.2 h)
      linarith only [e, this]
    have e : (1 - t) ^ (b' - 1) = (1 - t) ^ (b' - b) * (1 - t) ^ (b - 1) := by rw [← Real.rpow_add z0]; congr 1; ring
    rw [e]
    have g := mul_nonneg (Real.rpow_nonneg ht.1.le (a - 1)) (Real.rpow_nonneg z0.le (b - 1))
    have := mul_le_mul_of_nonneg_right k g
    linarith only [this]

/-! ## The scalings -/

private theorem nr {c P a d : ℝ} (ha : 0 < a) (hd : 800 * (c * a) ≤ d) (hc : 0 < c) (h : |P - 1 / (c * a)| ≤ 800) : 1 - d ≤ c * a * P ∧ c * a * P ≤ 1 + d := by
  have p := mul_pos hc ha
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e : c * a * (1 / (c * a)) = 1 := mul_one_div_cancel p.ne'
  have k1 := mul_le_mul_of_nonneg_left h1 p.le
  have k2 := mul_le_mul_of_nonneg_left h2 p.le
  constructor <;> linarith only [k1, k2, e, hd]

/-- The value by `a·P` and `b·Q`. -/
private theorem vq {P Q u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hP : 0 < P) (hQ : 0 < Q) : P / (P + Q) = u * P * v / (u * P * v + v * Q * u) := by
  have := mul_pos hu hv
  field_simp

variable {c : ℝ}

/-- **Both parameters tiny.** -/
theorem inc_both (ha : 0 < a) (hb : 0 < b) (hc : 1 ≤ c) (h0 : 1 / 2 ^ 1074 ≤ x) (h1 : 1 / 2 ^ 1074 ≤ 1 - x) (hac : c * a ≤ 1 / 2 ^ 70) (hbc : c * b ≤ 1 / 2 ^ 70) :
    betainc (c * a) (c * b) x ≤ (1 + 1 / 2 ^ 58) * betainc a b x ∧ betainc a b x ≤ (1 + 1 / 2 ^ 58) * betainc (c * a) (c * b) x := by
  have p : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have x0 := lt_of_lt_of_le p h0
  have x1 : x < 1 := by linarith only [p, h1]
  have y0 := lt_of_lt_of_le p h1
  have c0 : 0 < c := by linarith only [hc]
  have k1 := le_mul_of_one_le_left ha.le hc
  have k2 := le_mul_of_one_le_left hb.le hc
  have big : (1 : ℝ) / 2 ^ 70 ≤ 2 ^ 1024 := by norm_num
  have A := mul_pos c0 ha
  have B := mul_pos c0 hb
  have hx' : 1 / 2 ^ 1074 ≤ 1 - (1 - x) := by rw [sub_sub_cancel]; exact h0
  have n1 := nr (c := 1) (d := 800 / 2 ^ 70) ha (by linarith only [k1, hac]) one_pos (by rw [one_mul]; exact iJ_near ha hb (by linarith only [k2, hbc, big]) h0 h1)
  have n2 := nr (c := 1) (d := 800 / 2 ^ 70) hb (by linarith only [k2, hbc]) one_pos (by rw [one_mul]; exact iJ_near hb ha (by linarith only [k1, hac, big]) h1 hx')
  have n3 := nr (d := 800 / 2 ^ 70) ha (by linarith only [hac]) c0 (iJ_near A B (hbc.trans big) h0 h1)
  have n4 := nr (d := 800 / 2 ^ 70) hb (by linarith only [hbc]) c0 (iJ_near B A (hac.trans big) h1 hx')
  rw [one_mul] at n1 n2
  have P := iJ_pos (b := b) ha x0 x1
  have Q := iJ_pos (b := a) hb y0 (by linarith only [x0])
  have P' := iJ_pos (b := c * b) A x0 x1
  have Q' := iJ_pos (b := c * a) B y0 (by linarith only [x0])
  rw [inc_iJ ha hb x0 x1, inc_iJ A B x0 x1, vq ha hb P Q, vq A B P' Q']
  generalize a * iJ a b x = p1 at *
  generalize b * iJ b a (1 - x) = q1 at *
  generalize c * a * iJ (c * a) (c * b) x = p2 at *
  generalize c * b * iJ (c * b) (c * a) (1 - x) = q2 at *
  have l : (99 / 100 : ℝ) ≤ 1 - 800 / 2 ^ 70 := by norm_num
  have e : p2 * (c * b) / (p2 * (c * b) + q2 * (c * a)) = p2 * b / (p2 * b + q2 * a) := by field_simp
  rw [e]
  have gen : ∀ {p q r s : ℝ}, 1 - 800 / 2 ^ 70 ≤ p ∧ p ≤ 1 + 800 / 2 ^ 70 → 1 - 800 / 2 ^ 70 ≤ q ∧ q ≤ 1 + 800 / 2 ^ 70 → 1 - 800 / 2 ^ 70 ≤ r ∧ r ≤ 1 + 800 / 2 ^ 70 →
      1 - 800 / 2 ^ 70 ≤ s ∧ s ≤ 1 + 800 / 2 ^ 70 → p * b / (p * b + q * a) ≤ (1 + 1 / 2 ^ 58) * (r * b / (r * b + s * a)) := by
    intro p q r s ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨r1, r2⟩ ⟨s1, s2⟩
    have p0 : 0 < p := by linarith only [l, p1]
    have q0 : 0 < q := by linarith only [l, q1]
    have r0 : 0 < r := by linarith only [l, r1]
    have s0 : 0 < s := by linarith only [l, s1]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have t1 : p * s ≤ (1 + 800 / 2 ^ 70) * (1 + 800 / 2 ^ 70) := mul_le_mul p2 s2 s0.le (by norm_num)
    have t2 : (1 - 800 / 2 ^ 70) * (1 - 800 / 2 ^ 70) ≤ r * q := mul_le_mul r1 q1 (by norm_num) r0.le
    have t : p * s ≤ (1 + 1 / 2 ^ 58) * (r * q) := by
      refine t1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left t2 (by norm_num)))
      norm_num
    have w1 := mul_le_mul_of_nonneg_right t (mul_pos hb ha).le
    have w2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 58) (mul_pos (mul_pos p0 hb) (mul_pos r0 hb)).le
    linarith only [w1, w2]
  exact ⟨gen n3 n4 n1 n2, gen n1 n2 n3 n4⟩

private theorem side (ha : 1 / 2 ^ 370 ≤ a) (ha1 : a ≤ 2 ^ 1024) (hb : 0 < b) (hb1 : b ≤ 1 / 2 ^ 440) (h0 : 1 / 2 ^ 1074 ≤ x) (h1 : 1 / 2 ^ 1074 ≤ 1 - x) :
    b * iJ a b x ≤ 1 / 2 ^ 65 ∧ 1 - 1 / 2 ^ 65 ≤ b * iJ b a (1 - x) ∧ b * iJ b a (1 - x) ≤ 1 + 1 / 2 ^ 65 := by
  have p : (0 : ℝ) < 1 / 2 ^ 370 := by positivity
  have a0 := lt_of_lt_of_le p ha
  have big : (1 : ℝ) / 2 ^ 440 ≤ 2 ^ 1024 := by norm_num
  have n1 := nr (c := 1) (d := 1 / 2 ^ 65) hb (le_trans (by linarith only [hb1]) (by norm_num : (800 : ℝ) * (1 / 2 ^ 440) ≤ _)) one_pos
    (by rw [one_mul]; exact iJ_near hb a0 ha1 h1 (by rw [sub_sub_cancel]; exact h0))
  rw [one_mul] at n1
  refine ⟨?_, n1⟩
  have k := (abs_le.1 (iJ_near a0 hb (hb1.trans big) h0 h1)).2
  have e : 1 / a ≤ 2 ^ 370 := by rw [one_div_le a0 (by positivity)]; exact ha
  have g : iJ a b x ≤ 2 ^ 371 := le_trans (by linarith only [k, e]) (by norm_num : (2 : ℝ) ^ 370 + 800 ≤ _)
  have P := iJ_pos (b := b) a0 (lt_of_lt_of_le (by positivity) h0) (by linarith only [h1, (by positivity : (0 : ℝ) < 1 / 2 ^ 1074)])
  exact (mul_le_mul hb1 g P.le (by positivity)).trans (by norm_num)

/-- **`b` tiny**: the value is linear in it. -/
theorem inc_one (ha : 1 / 2 ^ 370 ≤ a) (ha1 : a ≤ 2 ^ 1024) (hb : 0 < b) (hc : 1 ≤ c) (hbc : c * b ≤ 1 / 2 ^ 440) (h0 : 1 / 2 ^ 1074 ≤ x) (h1 : 1 / 2 ^ 1074 ≤ 1 - x) :
    betainc a (c * b) x ≤ (1 + 1 / 2 ^ 58) * (c * betainc a b x) ∧ c * betainc a b x ≤ (1 + 1 / 2 ^ 58) * betainc a (c * b) x := by
  have p : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have a0 := lt_of_lt_of_le (by positivity) ha
  have x0 := lt_of_lt_of_le p h0
  have x1 : x < 1 := by linarith only [p, h1]
  have y0 := lt_of_lt_of_le p h1
  have c0 : 0 < c := by linarith only [hc]
  have k2 := le_mul_of_one_le_left hb.le hc
  have B := mul_pos c0 hb
  obtain ⟨s1, s2, s3⟩ := side ha ha1 hb (k2.trans hbc) h0 h1
  obtain ⟨t1, t2, t3⟩ := side ha ha1 B hbc h0 h1
  obtain ⟨m1, m2⟩ := iJ_b a0 k2 x0 h1
  have P := iJ_pos (b := b) a0 x0 x1
  have P' := iJ_pos (b := c * b) a0 x0 x1
  have Q := iJ_pos (b := a) hb y0 (by linarith only [x0])
  have Q' := iJ_pos (b := a) B y0 (by linarith only [x0])
  have m3 : (1 - 1 / 2 ^ 65) * iJ a b x ≤ iJ a (c * b) x := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ P.le) m2
    have : 745 * (c * b - b) ≤ 745 * (1 / 2 ^ 440) := by linarith only [hbc, hb]
    exact sub_le_sub_left (this.trans (by norm_num)) 1
  rw [inc_iJ a0 hb x0 x1, inc_iJ a0 B x0 x1]
  have e1 : c * (iJ a b x / (iJ a b x + iJ b a (1 - x))) = c * b * iJ a b x / (b * iJ a b x + b * iJ b a (1 - x)) := by field_simp
  have e2 : iJ a (c * b) x / (iJ a (c * b) x + iJ (c * b) a (1 - x)) = c * b * iJ a (c * b) x / (c * b * iJ a (c * b) x + c * b * iJ (c * b) a (1 - x)) := by field_simp
  rw [e1, e2]
  have bP := mul_pos hb P
  have bP' := mul_pos B P'
  have M : 0 < c * b * iJ a b x := mul_pos B P
  have m4 := mul_le_mul_of_nonneg_left m1 B.le
  have m5 := mul_le_mul_of_nonneg_left m3 B.le
  have hS : b * iJ a b x ≤ 1 / 2 ^ 65 := s1
  have l : (99 / 100 : ℝ) ≤ 1 - 1 / 2 ^ 65 := by norm_num
  generalize b * iJ b a (1 - x) = q at *
  generalize c * b * iJ (c * b) a (1 - x) = q' at *
  generalize b * iJ a b x = r at *
  generalize hr' : c * b * iJ a (c * b) x = r' at *
  generalize hm : c * b * iJ a b x = m at *
  have m5' : (1 - 1 / 2 ^ 65) * m ≤ r' := by rw [← hm]; linarith only [m5]
  have q0 : 0 < q := by linarith only [l, s2]
  have q0' : 0 < q' := by linarith only [l, t2]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have k : r + q ≤ (1 + 1 / 2 ^ 58) * q' := by
      have : (1 / 2 ^ 65 + (1 + 1 / 2 ^ 65) : ℝ) ≤ (1 + 1 / 2 ^ 58) * (1 - 1 / 2 ^ 65) := by norm_num
      linarith only [this, hS, s3, mul_le_mul_of_nonneg_left t2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 58)]
    have w1 := mul_le_mul m4 k (by positivity) M.le
    have w2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 58) M.le) bP'.le
    linarith only [w1, w2]
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have k : r' + q' ≤ (1 + 1 / 2 ^ 58) * (1 - 1 / 2 ^ 65) * q := by
      have : (1 / 2 ^ 65 + (1 + 1 / 2 ^ 65) : ℝ) ≤ (1 + 1 / 2 ^ 58) * (1 - 1 / 2 ^ 65) * (1 - 1 / 2 ^ 65) := by norm_num
      linarith only [this, t1, t3, mul_le_mul_of_nonneg_left s2 (by norm_num : (0 : ℝ) ≤ (1 + 1 / 2 ^ 58) * (1 - 1 / 2 ^ 65))]
    have w1 := mul_le_mul_of_nonneg_left k M.le
    have w2 := mul_le_mul_of_nonneg_right m5' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 58) q0.le)
    have w3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 58) bP'.le) bP.le
    linarith only [w1, w2, w3]

/-- **`a` tiny**: the value is 1. -/
theorem inc_top (ha : 0 < a) (ha1 : a ≤ 1 / 2 ^ 440) (hb : 1 / 2 ^ 370 ≤ b) (hb1 : b ≤ 2 ^ 1024) (h0 : 1 / 2 ^ 1074 ≤ x) (h1 : 1 / 2 ^ 1074 ≤ 1 - x) :
    1 - 1 / 2 ^ 64 ≤ betainc a b x ∧ betainc a b x ≤ 1 := by
  have p : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have b0 := lt_of_lt_of_le (by positivity) hb
  have x0 := lt_of_lt_of_le p h0
  have x1 : x < 1 := by linarith only [p, h1]
  have y0 := lt_of_lt_of_le p h1
  refine ⟨?_, betainc_le_one ha b0 x0.le x1.le⟩
  have hx' : 1 / 2 ^ 1074 ≤ 1 - (1 - x) := by rw [sub_sub_cancel]; exact h0
  obtain ⟨s1, s2, -⟩ := side hb hb1 ha ha1 h1 hx'
  rw [sub_sub_cancel] at s2
  have P := iJ_pos (b := b) ha x0 x1
  have Q := iJ_pos (b := a) b0 y0 (by linarith only [x0])
  rw [inc_iJ ha b0 x0 x1]
  have e : iJ a b x / (iJ a b x + iJ b a (1 - x)) = a * iJ a b x / (a * iJ a b x + a * iJ b a (1 - x)) := by field_simp
  rw [e]
  have aP := mul_pos ha P
  have aQ := mul_pos ha Q
  generalize a * iJ a b x = r at *
  generalize a * iJ b a (1 - x) = q at *
  rw [le_div_iff₀ (by positivity)]
  have k : (1 : ℝ) / 2 ^ 65 ≤ 1 / 2 ^ 64 * (1 - 1 / 2 ^ 65) := by norm_num
  have k2 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 64)
  have k3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 64) aQ.le
  linarith only [k, k2, k3, s1]

end

end Mathri.Special.BetaincReg.F64
