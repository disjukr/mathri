/-
The regularized incomplete gamma function `P(a, x)` (`FloatLib.Numerics.igamma`) against an approximation
`F(x)`, `a` fixed, by their derivatives in `x` (`cmp`): where `|F' - p| ≤ ε·p`, `p` the density
`x^(a-1)·e^-x/Γ(a)`, `P - F` changes by at most `ε` times what `P` does. Anchored in a tail, this bounds the
error of `F` relatively to `P`, or of `1 - F` to `Q = 1 - P`.

With `λ = x/a`, `φ(λ) = λ - 1 - log λ` and `G(a) = Γ(a)·e^a·a^(1/2-a)/√(2π)`, the density is
`e(a, λ)/(λ·G(a))`, `e(a, λ) = e^(-a·φ(λ))/√(2πa)` (`dens_eq`).
-/
module

public import FloatLib.Numerics.SpecialFunctions.IncompleteGamma
public import Mathri.Real.StirlingK

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set

/-- The density `x^(a-1)·e^-x/Γ(a)`. -/
noncomputable def dens (a x : ℝ) : ℝ := x ^ (a - 1) * Real.exp (-x) / Real.Gamma a

theorem dens_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < dens a x :=
  div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)) (Real.Gamma_pos_of_pos ha)

/-- **The comparison.** -/
theorem cmp {a x z ε : ℝ} (ha : 0 < a) (hx : 0 < x) (hxz : x ≤ z) {F F' : ℝ → ℝ}
    (hc : ContinuousOn F (Icc x z)) (hd : ∀ t ∈ Ioo x z, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ioo x z, |F' t - dens a t| ≤ ε * dens a t) :
    |(igamma a z - F z) - (igamma a x - F x)| ≤ ε * (igamma a z - igamma a x) := by
  have hP : ∀ t, 0 < t → HasDerivAt (fun t => igamma a t) (dens a t) t := fun t ht => hasDerivAt_igamma_right ha ht
  have cP : ContinuousOn (fun t => igamma a t) (Icc x z) := fun t ht =>
    (hP t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  have mono : ∀ s : ℝ, |s| = 1 → ε * igamma a x + s * (igamma a x - F x) ≤ ε * igamma a z + s * (igamma a z - F z) := by
    intro s hs
    have key : MonotoneOn (fun t => ε * igamma a t + s * (igamma a t - F t)) (Icc x z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x z)
        ((cP.const_mul ε).add ((cP.sub hc).const_mul s)) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := hP t (hx.trans ht.1)
        exact ((h1.const_mul ε).add ((h1.sub (hd t ht)).const_mul s)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := hP t (hx.trans ht.1)
        have h2 : HasDerivAt (fun t => ε * igamma a t + s * (igamma a t - F t)) (ε * dens a t + s * (dens a t - F' t)) t :=
          (h1.const_mul ε).add ((h1.sub (hd t ht)).const_mul s)
        rw [h2.deriv]
        have h3 : |s * (dens a t - F' t)| ≤ ε * dens a t := by
          rw [abs_mul, hs, one_mul, abs_sub_comm]; exact hb t ht
        linarith only [neg_abs_le (s * (dens a t - F' t)), h3]
    exact key (left_mem_Icc.2 hxz) (right_mem_Icc.2 hxz) hxz
  have h1 := mono 1 abs_one
  have h2 := mono (-1) (by simp)
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- `λ - 1 - log λ`. -/
noncomputable def phi (l : ℝ) : ℝ := l - 1 - Real.log l

theorem phi_nonneg {l : ℝ} (hl : 0 < l) : 0 ≤ phi l := by
  have := Real.log_le_sub_one_of_pos hl
  unfold phi; linarith only [this]

theorem phi_pos {l : ℝ} (hl : 0 < l) (h1 : l ≠ 1) : 0 < phi l := by
  have := Real.log_lt_sub_one_of_pos hl h1
  unfold phi; linarith only [this]

theorem hasDerivAt_phi {l : ℝ} (hl : 0 < l) : HasDerivAt phi ((l - 1) / l) l := by
  have h := ((hasDerivAt_id l).sub_const 1).sub (Real.hasDerivAt_log hl.ne')
  refine h.congr_deriv ?_
  field_simp

/-- `log G(a)`: the remainder of `log Γ` after the main part of Stirling's formula. -/
noncomputable def lnG (a : ℝ) : ℝ := Real.log (Real.Gamma a) - Mathri.Real.stirMain a

/-- `e^(-a·φ(λ))/√(2πa)`. -/
noncomputable def ee (a l : ℝ) : ℝ := Real.exp (-(a * phi l)) / √(2 * Real.pi * a)

theorem ee_pos {a : ℝ} (ha : 0 < a) (l : ℝ) : 0 < ee a l :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity))

private theorem sqrt_exp {y : ℝ} (hy : 0 < y) : √y = Real.exp (Real.log y / 2) := by
  rw [Real.exp_half, Real.exp_log hy]

theorem dens_eq {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    dens a (a * l) = ee a l / l * Real.exp (-lnG a) := by
  have hpi := Real.pi_pos
  have hG := Real.Gamma_pos_of_pos ha
  unfold dens ee lnG Mathri.Real.stirMain phi
  rw [sqrt_exp (by positivity : 0 < 2 * Real.pi * a), Real.log_mul (by positivity) ha.ne',
    Real.rpow_def_of_pos (mul_pos ha hl), Real.log_mul ha.ne' hl.ne', ← Real.exp_sub, ← Real.exp_add]
  have g1 : ∀ A, Real.exp A / Real.Gamma a = Real.exp (A - Real.log (Real.Gamma a)) := fun A => by rw [Real.exp_sub, Real.exp_log hG]
  have g2 : ∀ A, Real.exp A / l = Real.exp (A - Real.log l) := fun A => by rw [Real.exp_sub, Real.exp_log hl]
  rw [g1, g2, ← Real.exp_add]
  congr 1
  ring

end Mathri.Special.GammaInc
