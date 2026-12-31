/-
The uniform path for real numbers. `x = a·λ(η)`, `η = z/√a`, `I = 1/a`; `Ψ = psiU` is the logarithm of `dP/dz` at `x` over the normal density at `z`
(`dens_X`). Its derivative in `η` is `resid/I` (`hasDerivAt_psi`); where that is at most `δ·(|η| + I)/I`, `Ψ` changes by at most
`δ·(z²/2 + |z|/√a)`, which does not grow with `a` (`psi_step`).
-/
module

public import Mathri.Special.GammaInc.Cmp
public import Mathri.Special.GammaIncInv.UCell
import Mathri.Special.GammaIncInv.Low
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set

/-- `λ` and `λ'` from `R` and `R'`. -/
noncomputable def lamU (un : Bool) (r : ℝ) : ℝ := if un then r ^ 4 else r
noncomputable def lamU1 (un : Bool) (r r1 : ℝ) : ℝ := if un then 4 * r ^ 3 * r1 else r1

/-- `Ψ`. -/
noncomputable def psiU (I η l l1 : ℝ) : ℝ := η ^ 2 / (2 * I) - (l - 1 - Real.log l) / I - Real.log l + Real.log l1 - lnG (1 / I)

/-- The normal density. -/
noncomputable def nd (z : ℝ) : ℝ := Real.exp (-z ^ 2 / 2) / √(2 * Real.pi)

theorem nd_pos (z : ℝ) : 0 < nd z := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity))

theorem dens_X {a z l l1 : ℝ} (ha : 0 < a) (hl : 0 < l) (h1 : 0 < l1) :
    dens a (a * l) * (√a * l1) = nd z * Real.exp (psiU (1 / a) (z / √a) l l1) := by
  have s0 := Real.sqrt_pos.2 ha
  have p0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have e0 : psiU (1 / a) (z / √a) l l1 = z ^ 2 / 2 + (-(a * phi l) + (-lnG a) - Real.log l + Real.log l1) := by
    unfold psiU phi
    rw [div_pow, Real.sq_sqrt ha.le, one_div_one_div]; field_simp; ring
  rw [dens_eq ha hl, ee, Real.sqrt_mul (by have := Real.pi_pos; positivity), nd, e0, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_add,
    Real.exp_log hl, Real.exp_log h1, neg_div, Real.exp_neg (z ^ 2 / 2)]
  have := Real.exp_pos (z ^ 2 / 2)
  field_simp

theorem hasDerivAt_psi {un : Bool} {I η r1 r2 : ℝ} {f g : ℝ → ℝ} (hI : 0 < I) (hf : HasDerivAt f r1 η) (hg : HasDerivAt g r2 η) (e : g η = r1) (f0 : 0 < f η)
    (g0 : 0 < g η) : HasDerivAt (fun t => psiU I t (lamU un (f t)) (lamU1 un (f t) (g t))) (resid un I η (f η) r1 r2 / I) η := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * I)) (2 * η / (2 * I)) η := by
    simpa using (hasDerivAt_pow 2 η).div_const (2 * I)
  have g0' := g0.ne'
  have f0' := f0.ne'
  cases un
  · have L := hf.log f0'
    have h := (((h2.sub (((hf.sub_const 1).sub L).div_const I)).sub L).add (hg.log g0')).sub_const (lnG (1 / I))
    simp only [psiU, lamU, lamU1, resid, Bool.false_eq_true, ite_false]
    refine h.congr_deriv ?_
    rw [e] at g0' ⊢
    field_simp; ring
  · have F := hf.pow 4
    have F3 := (hf.pow 3).const_mul 4
    have L := F.log (pow_ne_zero 4 f0')
    have G := (F3.mul hg).log (mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 3 f0')) g0')
    have h := (((h2.sub (((F.sub_const 1).sub L).div_const I)).sub L).add G).sub_const (lnG (1 / I))
    simp only [psiU, lamU, lamU1, resid, ite_true]
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceSub]
    rw [e] at g0' ⊢
    push_cast
    field_simp; ring

/-- `η·|η|/(2I) + η`. -/
noncomputable def gU (I η : ℝ) : ℝ := η * |η| / (2 * I) + η

theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have := (hasDerivAt_id t).mul (hasDerivAt_abs_neg h)
    refine this.congr_deriv ?_
    rw [abs_of_neg h]; simp; ring
  · subst h
    rw [hasDerivAt_iff_tendsto_slope]
    have : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |(0 : ℝ)|)) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s ≠ 0 := hs
    rw [slope_def_field]; field_simp; simp
  · have := (hasDerivAt_id t).mul (hasDerivAt_abs_pos h)
    refine this.congr_deriv ?_
    rw [abs_of_pos h]; simp; ring

theorem hasDerivAt_gU {I : ℝ} (hI : 0 < I) (t : ℝ) : HasDerivAt (gU I) ((|t| + I) / I) t := by
  have := ((hasDerivAt_mul_abs t).div_const (2 * I)).add (hasDerivAt_id t)
  refine this.congr_deriv ?_
  field_simp

/-- **`Ψ` over a piece.** -/
theorem psi_step {un : Bool} {I δ p q : ℝ} (hI : 0 < I) {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (f0 : ∀ t ∈ Icc p q, 0 < f t) (g0 : ∀ t ∈ Icc p q, 0 < g t) (hr : ∀ t ∈ Icc p q, |resid un I t (f t) (g t) (h t)| ≤ δ * (|t| + I))
    {s t : ℝ} (h1 : p ≤ s) (h2 : s ≤ t) (h3 : t ≤ q) :
    |psiU I t (lamU un (f t)) (lamU1 un (f t) (g t)) - psiU I s (lamU un (f s)) (lamU1 un (f s) (g s))| ≤ δ * gU I t - δ * gU I s := by
  have sub : Icc s t ⊆ Icc p q := Icc_subset_Icc h1 h3
  have d1 : ∀ u ∈ Icc s t, HasDerivAt (fun t => psiU I t (lamU un (f t)) (lamU1 un (f t) (g t))) (resid un I u (f u) (g u) (h u) / I) u :=
    fun u hu => hasDerivAt_psi hI (hf u) (hg u) rfl (f0 u (sub hu)) (g0 u (sub hu))
  have d2 : ∀ u, HasDerivAt (fun t => δ * gU I t) (δ * ((|u| + I) / I)) u := fun u => (hasDerivAt_gU hI u).const_mul δ
  refine sub_le_of_deriv (p := s) (q := t) (fun u hu => (d1 u hu).continuousAt.continuousWithinAt) (fun u _ => (d2 u).continuousAt.continuousWithinAt)
    (fun u hu => d1 u (Ioo_subset_Icc_self hu)) (fun u _ => d2 u) (fun u hu => ?_) (right_mem_Icc.2 h2)
  rw [abs_div, abs_of_pos hI, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hr u (sub (Ioo_subset_Icc_self hu))) hI.le

end Mathri.Special.GammaIncInv
