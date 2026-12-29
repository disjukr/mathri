/-
`I_x(a, b)` (`FloatLib.Numerics.betainc`) against an approximation `D·C`, `D = x^a·(1-x)^b/B(a, b)`, by their derivatives in
`x`: if `x·(1-x)·C' + (a - (a+b)·x)·C = 1 + e(x)` and `G ≥ 0` solves `x·(1-x)·G' + (a - (a+b)·x)·G ≥ |e(x)|`, then
`|I_x - D·C| ≤ D·G` (`near`): both sides vanish at `x = 0`.
-/
module

public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set

/-- `x^a·(1-x)^b/B(a, b)`. -/
noncomputable def dn (a b x : ℝ) : ℝ := x ^ a * (1 - x) ^ b / ProbabilityTheory.beta a b

theorem dn_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : 0 < dn a b x :=
  div_pos (mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos (by linarith only [h1]) _)) (ProbabilityTheory.beta_pos ha hb)

theorem dn_zero {a : ℝ} (ha : 0 < a) (b : ℝ) : dn a b 0 = 0 := by
  unfold dn; rw [Real.zero_rpow ha.ne', zero_mul, zero_div]

theorem dn_cont {a b x0 : ℝ} (ha : 0 < a) (h1 : x0 < 1) : ContinuousOn (fun x => dn a b x) (Icc 0 x0) := by
  refine ContinuousOn.div_const (ContinuousOn.mul (fun x _ => (Real.continuousAt_rpow_const x a (.inr ha.le)).continuousWithinAt)
    (fun x hx => ?_)) _
  have : 1 - x ≠ 0 := by intro h; linarith only [h, hx.2, h1]
  exact ((continuousAt_const.sub continuousAt_id).rpow_const (.inl this)).continuousWithinAt

/-- `x·(1-x)·D' = (a - (a+b)·x)·D`. -/
theorem dn_der {a b x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun x => dn a b x) (dn a b x * (a - (a + b) * x) / (x * (1 - x))) x := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have d1 := Real.hasDerivAt_rpow_const (x := x) (p := a) (.inl h0.ne')
  have d2 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := b) (.inl y0.ne')
  refine ((d1.mul d2).div_const (ProbabilityTheory.beta a b)).congr_deriv ?_
  simp only [id]
  unfold dn
  rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one y0.ne']
  field_simp; ring

/-- The density is `D/(x·(1-x))`. -/
theorem inc_der {a b x : ℝ} (ha : 0 < a) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun x => betainc a b x) (dn a b x / (x * (1 - x))) x := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  refine (hasDerivAt_betainc_right ha h0 h1).congr_deriv ?_
  unfold dn
  rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one y0.ne']
  field_simp

theorem inc_cont {a b x0 : ℝ} (ha : 0 < a) (h0 : 0 ≤ x0) (h1 : x0 < 1) : ContinuousOn (fun x => betainc a b x) (Icc 0 x0) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) MeasureTheory.volume 0 x0 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith only [ha])).mul_continuousOn ?_
    rw [uIcc_of_le h0]
    intro x hx
    have : 1 - x ≠ 0 := by intro h; linarith only [h, hx.2, h1]
    exact ((continuousAt_const.sub continuousAt_id).rpow_const (.inl this)).continuousWithinAt
  have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le h0] at h
  exact h.div_const _

/-- **The comparison.** -/
theorem near {a b x0 : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) {C C' G G' : ℝ → ℝ}
    (cC : ContinuousOn C (Icc 0 x0)) (cG : ContinuousOn G (Icc 0 x0))
    (dC : ∀ t ∈ Ioo 0 x0, HasDerivAt C (C' t) t) (dG : ∀ t ∈ Ioo 0 x0, HasDerivAt G (G' t) t)
    (h : ∀ t ∈ Ioo 0 x0, |t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1| ≤ t * (1 - t) * G' t + (a - (a + b) * t) * G t) :
    |betainc a b x0 - dn a b x0 * C x0| ≤ dn a b x0 * G x0 := by
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ dn a b x0 * G x0 + s * (betainc a b x0 - dn a b x0 * C x0) := by
    intro s hs
    have mono : MonotoneOn (fun t => dn a b t * G t + s * (betainc a b t - dn a b t * C t)) (Icc 0 x0) := by
      have cD := dn_cont (b := b) ha h1
      have hd : ∀ t ∈ Ioo 0 x0, HasDerivAt (fun t => dn a b t * G t + s * (betainc a b t - dn a b t * C t))
          (dn a b t / (t * (1 - t)) * ((t * (1 - t) * G' t + (a - (a + b) * t) * G t) -
            s * (t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1))) t := fun t ht => by
        have t1 : t < 1 := ht.2.trans h1
        have y0 : 1 - t ≠ 0 := by intro h; linarith only [h, t1]
        have t0 := ht.1.ne'
        have d := dn_der (a := a) (b := b) ht.1 t1
        refine ((d.mul (dG t ht)).add (((inc_der (b := b) ha ht.1 t1).sub (d.mul (dC t ht))).const_mul s)).congr_deriv ?_
        field_simp; ring
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
        ((cD.mul cG).add (((inc_cont ha h0.le h1).sub (cD.mul cC)).const_mul s)) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have t1 : t < 1 := ht.2.trans h1
        refine mul_nonneg (div_nonneg (dn_pos ha hb ht.1 t1).le (mul_nonneg ht.1.le (by linarith only [t1]))) ?_
        have k := h t ht
        have k2 := le_abs_self (s * (t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1))
        rw [abs_mul, hs, one_mul] at k2
        linarith only [k, k2]
    have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
    simp only [dn_zero ha b, betainc_zero, zero_mul, sub_zero, mul_zero, add_zero] at m
    exact m
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

end Mathri.Special.BetaincReg
