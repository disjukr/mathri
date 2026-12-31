/-
How large `I_x(a, b)/D` is, `D = x^a (1-x)^b/B(a, b)` its derivative in `log(x/(1-x))`: an error of `log I` moves the root by that much.
`frA`, `frB` for `b ≤ 1` and `1 ≤ b ≤ 2`; `frM` by an exponential above the integrand.
-/
module

public import Mathri.Special.BetaincReg.Cmp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Numerics Mathri.Special.BetaincReg Set

variable {a b x : ℝ}

/-- From a function above on `[0, x]`. -/
private theorem le_above (ha : 0 < a) (h0 : 0 < x) (h1 : x < 1) {G G' : ℝ → ℝ} (cG : ContinuousOn G (Icc 0 x)) (g0 : G 0 = 0)
    (dG : ∀ t ∈ Ioo 0 x, HasDerivAt G (G' t) t) (h : ∀ t ∈ Ioo 0 x, dn a b t / (t * (1 - t)) ≤ G' t) : betainc a b x ≤ G x := by
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => G t - betainc a b t) (G' t - dn a b t / (t * (1 - t))) t := fun t ht =>
    (dG t ht).sub (inc_der ha ht.1 (ht.2.trans h1))
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (cG.sub (inc_cont (b := b) ha h0.le h1))
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      have := h t ht
      change 0 ≤ deriv (fun t => G t - betainc a b t) t
      rw [(hd t ht).deriv]; linarith only [this])
  have m : G 0 - betainc a b 0 ≤ G x - betainc a b x := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
  rw [g0, betainc_zero] at m
  linarith only [m]

/-- With a factor `C` of `D`. -/
theorem le_fac (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {C C' : ℝ → ℝ} (cC : ContinuousOn C (Icc 0 x))
    (dC : ∀ t ∈ Ioo 0 x, HasDerivAt C (C' t) t) (h : ∀ t ∈ Ioo 0 x, 1 ≤ t * (1 - t) * C' t + (a - (a + b) * t) * C t) :
    betainc a b x ≤ dn a b x * C x := by
  refine le_above ha h0 h1 (G := fun t => dn a b t * C t) ((dn_cont ha h1).mul cC) (by simp only [dn_zero ha b, zero_mul])
    (fun t ht => (dn_der (a := a) (b := b) ht.1 (ht.2.trans h1)).mul (dC t ht)) fun t ht => ?_
  have t0 := ht.1
  have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
  have d := dn_pos ha hb t0 (by linarith only [t1])
  have e : dn a b t * (a - (a + b) * t) / (t * (1 - t)) * C t + dn a b t * C' t =
      dn a b t / (t * (1 - t)) * (t * (1 - t) * C' t + (a - (a + b) * t) * C t) := by field_simp; ring
  rw [e]
  exact le_mul_of_one_le_right (div_pos d (mul_pos t0 t1)).le (h t ht)

theorem frA (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) (h0 : 0 < x) (h1 : x < 1) : betainc a b x ≤ dn a b x * (1 / (a * (1 - x))) := by
  refine le_fac ha hb h0 h1 (C := fun t => 1 / (a * (1 - t))) (C' := fun t => 1 / (a * (1 - t) ^ 2)) ?_ (fun t ht => ?_) fun t ht => ?_
  · refine continuousOn_const.div (by fun_prop) fun t ht => ?_
    have : 0 < 1 - t := by linarith only [ht.2, h1]
    positivity
  · have : 0 < 1 - t := by linarith only [ht.2, h1]
    have d := (((hasDerivAt_id t).const_sub 1).const_mul a)
    refine ((hasDerivAt_const t (1 : ℝ)).div d (by simp only [id]; positivity)).congr_deriv ?_
    simp only [id]; field_simp; ring
  · have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
    have e : t * (1 - t) * (1 / (a * (1 - t) ^ 2)) + (a - (a + b) * t) * (1 / (a * (1 - t))) = 1 + (1 - b) * t / (a * (1 - t)) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (1 - b) * t / (a * (1 - t)) := div_nonneg (mul_nonneg (by linarith only [hb1]) ht.1.le) (by positivity)
    linarith only [this]

theorem frB (ha : 0 < a) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (h0 : 0 < x) (h1 : x < 1) :
    betainc a b x ≤ dn a b x * (1 / (a * (1 - x)) + (b - 1) / (a * (a + 1)) * (x / (1 - x) ^ 2)) := by
  have hb : 0 < b := by linarith only [hb1]
  refine le_fac ha hb h0 h1 (C := fun t => 1 / (a * (1 - t)) + (b - 1) / (a * (a + 1)) * (t / (1 - t) ^ 2))
    (C' := fun t => 1 / (a * (1 - t) ^ 2) + (b - 1) / (a * (a + 1)) * ((1 + t) / (1 - t) ^ 3)) ?_ (fun t ht => ?_) fun t ht => ?_
  · refine (continuousOn_const.div (by fun_prop) fun t ht => ?_).add (continuousOn_const.mul (continuousOn_id.div (by fun_prop) fun t ht => ?_)) <;>
    · have : 0 < 1 - t := by linarith only [ht.2, h1]
      positivity
  · have : 0 < 1 - t := by linarith only [ht.2, h1]
    have d := (((hasDerivAt_id t).const_sub 1).const_mul a)
    have d2 := ((hasDerivAt_id t).const_sub 1).pow 2
    refine (((hasDerivAt_const t (1 : ℝ)).div d (by simp only [id]; positivity)).add
      (((hasDerivAt_id t).div d2 (by simp only [id, Pi.pow_apply]; positivity)).const_mul _)).congr_deriv ?_
    simp only [id, Pi.pow_apply]; push_cast; field_simp; ring
  · have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
    have e : t * (1 - t) * (1 / (a * (1 - t) ^ 2) + (b - 1) / (a * (a + 1)) * ((1 + t) / (1 - t) ^ 3)) +
        (a - (a + b) * t) * (1 / (a * (1 - t)) + (b - 1) / (a * (a + 1)) * (t / (1 - t) ^ 2)) =
        1 + (b - 1) * (2 - b) * t ^ 2 / (a * (a + 1) * (1 - t) ^ 2) := by field_simp; ring
    rw [e]
    have : 0 ≤ (b - 1) * (2 - b) * t ^ 2 / (a * (a + 1) * (1 - t) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hb1]) (by linarith only [hb2])) (by positivity)) (by positivity)
    linarith only [this]

/-- `(t/x)^(a-1)·((1-t)/(1-x))^(b-1) ≤ exp(M·(1 - t/x))`. -/
theorem frM (ha : 1 ≤ a) (hb : 1 ≤ b) (h0 : 0 < x) (h1 : x < 1) {M : ℝ} (hM : M ≠ 0) (h : (b - 1) * x ≤ (a - 1 + M) * (1 - x)) :
    betainc a b x ≤ dn a b x * ((Real.exp M - 1) / (M * (1 - x))) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have w0 : 0 < 1 - x := by linarith only [h1]
  have D := dn_pos a0 b0 h0 h1
  have e : dn a b x * ((Real.exp M - 1) / (M * (1 - x))) =
      (fun t => dn a b x / (1 - x) / M * (Real.exp M - Real.exp (M * (1 - t / x)))) x := by
    simp only [div_self h0.ne', sub_self, mul_zero, Real.exp_zero]; field_simp
  rw [e]
  refine le_above a0 h0 h1 (G := fun t => dn a b x / (1 - x) / M * (Real.exp M - Real.exp (M * (1 - t / x)))) (G' := fun t => dn a b x / (x * (1 - x)) * Real.exp (M * (1 - t / x))) (by fun_prop) (by simp) (fun t ht => ?_) fun t ht => ?_
  · have d := ((((hasDerivAt_id t).div_const x).const_sub 1).const_mul M).exp
    refine ((d.const_sub (Real.exp M)).const_mul (dn a b x / (1 - x) / M)).congr_deriv ?_
    simp only [id]; field_simp
  · have t0 := ht.1
    have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
    have B := ProbabilityTheory.beta_pos a0 b0
    have l1 := Real.log_le_sub_one_of_pos (div_pos t0 h0)
    have l2 := Real.log_le_sub_one_of_pos (div_pos t1 w0)
    have k : Real.log t * (a - 1) + Real.log (1 - t) * (b - 1) ≤ Real.log x * (a - 1) + Real.log (1 - x) * (b - 1) + M * (1 - t / x) := by
      rw [Real.log_div t0.ne' h0.ne'] at l1
      rw [Real.log_div t1.ne' w0.ne'] at l2
      have m1 := mul_le_mul_of_nonneg_right l1 (by linarith only [ha] : 0 ≤ a - 1)
      have m2 := mul_le_mul_of_nonneg_right l2 (by linarith only [hb] : 0 ≤ b - 1)
      have s : (1 - t) / (1 - x) - 1 = x / (1 - x) * (1 - t / x) := by field_simp; ring
      have p : (b - 1) * (x / (1 - x)) ≤ a - 1 + M := by rw [← mul_div_assoc, div_le_iff₀ w0]; exact h
      have q : 0 ≤ 1 - t / x := by have := (div_le_one h0).2 ht.2.le; linarith only [this]
      have m3 := mul_le_mul_of_nonneg_right p q
      rw [s] at m2
      have e2 : x / (1 - x) * (1 - t / x) * (b - 1) = (b - 1) * (x / (1 - x)) * (1 - t / x) := by ring
      rw [e2] at m2
      linarith only [m1, m2, m3]
    have r : ∀ {y : ℝ}, 0 < y → 0 < 1 - y → dn a b y / (y * (1 - y)) =
        Real.exp (Real.log y * (a - 1) + Real.log (1 - y) * (b - 1)) / ProbabilityTheory.beta a b := fun {y} y0 y1 => by
      rw [Real.exp_add, ← Real.rpow_def_of_pos y0, ← Real.rpow_def_of_pos y1, Real.rpow_sub_one y0.ne', Real.rpow_sub_one y1.ne']
      unfold dn; field_simp
    rw [r t0 t1, r h0 w0, div_mul_eq_mul_div, ← Real.exp_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 k) B.le

/-- The same for `M < 0`. -/
theorem frN (ha : 1 ≤ a) (hb : 1 ≤ b) (h0 : 0 < x) (h1 : x < 1) {M : ℝ} (hM : 0 < M) (h : (b - 1) * x + M * (1 - x) ≤ (a - 1) * (1 - x)) :
    betainc a b x ≤ dn a b x * (1 / (M * (1 - x))) := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  have D := dn_pos (by linarith only [ha]) (by linarith only [hb]) h0 h1 (a := a) (b := b)
  refine (frM ha hb h0 h1 (M := -M) (neg_ne_zero.2 hM.ne') (by linarith only [h])).trans (mul_le_mul_of_nonneg_left ?_ D.le)
  rw [show (Real.exp (-M) - 1) / (-M * (1 - x)) = (1 - Real.exp (-M)) / (M * (1 - x)) by rw [neg_mul, div_neg, ← neg_div]; ring]
  have := Real.exp_pos (-M)
  exact div_le_div_of_nonneg_right (by linarith only [this]) (by positivity)

end Mathri.Special.BetaincInv
