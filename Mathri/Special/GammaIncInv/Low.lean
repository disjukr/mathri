/-
The inverse of `P(a, x)` in `x` where `P` is not near 1. With `u = (P·Γ(a+1))^(1/a)` and `t = u/(a+1)`, `x = u·R(t)`. A function
`R` is near this one where `Ψ(t) = (a-1)·log R - (a+1)·t·R + log(R + t·R')` is small (`Near`): `e^Ψ` is the density at `x = u·R` times
`dx`, over `dP`. `Ψ` is `0` at `t = 0`, and its derivative is a rational function of `t`, `a`, `R`, `R'` and `R''`. So a bound of that
on a piece of the range of `t` carries `Near` from its left end over the piece (`Near.step`).
-/
module

public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set

/-- `|f t - f p| ≤ g t - g p` from the derivatives. -/
theorem sub_le_of_deriv {f g f' g' : ℝ → ℝ} {p q : ℝ} (cf : ContinuousOn f (Icc p q)) (cg : ContinuousOn g (Icc p q))
    (df : ∀ t ∈ Ioo p q, HasDerivAt f (f' t) t) (dg : ∀ t ∈ Ioo p q, HasDerivAt g (g' t) t) (h : ∀ t ∈ Ioo p q, |f' t| ≤ g' t)
    {t : ℝ} (ht : t ∈ Icc p q) : |f t - f p| ≤ g t - g p := by
  have mono : ∀ s : ℝ, |s| = 1 → g p + s * f p ≤ g t + s * f t := by
    intro s hs
    have key : MonotoneOn (fun t => g t + s * f t) (Icc p q) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p q) (cg.add (cf.const_mul s)) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((dg t ht).add ((df t ht).const_mul s)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h2 : HasDerivAt (fun t => g t + s * f t) (g' t + s * f' t) t := (dg t ht).add ((df t ht).const_mul s)
        rw [h2.deriv]
        have h3 : |s * f' t| ≤ g' t := by rw [abs_mul, hs, one_mul]; exact h t ht
        linarith only [neg_abs_le (s * f' t), h3]
    exact key (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  have h1 := mono 1 abs_one
  have h2 := mono (-1) (by simp)
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- `P` as a function of `t`. -/
noncomputable def pOf (a t : ℝ) : ℝ := ((a + 1) * t) ^ a / Real.Gamma (a + 1)

/-- `log` of the density of `x = (a+1)·t·R` over that of `P`; `S = R + t·R'`. -/
noncomputable def psi (a t R S : ℝ) : ℝ := (a - 1) * Real.log R - (a + 1) * t * R + Real.log S

/-- At `t`, a function with the value `R` and `S = R + t·R'` is near the inverse. -/
def Near (δ a t R S : ℝ) : Prop :=
  |psi a t R S| ≤ δ * t ∧ |igamma a ((a + 1) * t * R) - pOf a t| ≤ 101 / 100 * δ * (a / (a + 1)) * (t * pOf a t)

theorem near_zero (δ : ℝ) {a : ℝ} (ha : 0 < a) : Near δ a 0 1 1 := by
  constructor
  · simp [psi]
  · simp [pOf, Real.zero_rpow ha.ne']

theorem abs_exp_sub_one {y e : ℝ} (h : |y| ≤ e) (he : e ≤ 1 / 100) : |Real.exp y - 1| ≤ 101 / 100 * e := by
  have h1 : |y| ≤ 1 := by linarith only [h, he]
  have h2 := Real.abs_exp_sub_one_sub_id_le h1
  have h3 : y ^ 2 ≤ 1 / 100 * e := by
    rw [← sq_abs]
    have : |y| ^ 2 ≤ e * e := by rw [sq]; exact mul_self_le_mul_self (abs_nonneg _) h
    have e0 := (abs_nonneg y).trans h
    linarith only [this, mul_le_mul_of_nonneg_right he e0]
  have h4 : Real.exp y - 1 = (Real.exp y - 1 - y) + y := by ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  linarith only [h2, h3, h]

private theorem hasDerivAt_pOf {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (pOf a) ((a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a) t := by
  have c0 : 0 < (a + 1) * t := by positivity
  have h1 : HasDerivAt (fun t => (a + 1) * t) (a + 1) t := by simpa using (hasDerivAt_id t).const_mul (a + 1)
  have h2 := (h1.rpow_const (p := a) (Or.inl c0.ne')).div_const (Real.Gamma (a + 1))
  refine h2.congr_deriv ?_
  have g0 := Real.Gamma_pos_of_pos ha
  rw [Real.Gamma_add_one ha.ne']; field_simp

theorem t_mul_dpt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t * ((a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a) = a * pOf a t := by
  have c0 : 0 < (a + 1) * t := by positivity
  have g0 := Real.Gamma_pos_of_pos ha
  have e : ((a + 1) * t) ^ a = ((a + 1) * t) ^ (a - 1) * ((a + 1) * t) := by
    have := Real.rpow_add_one c0.ne' (a - 1)
    rwa [sub_add_cancel] at this
  rw [pOf, Real.Gamma_add_one ha.ne', e]; field_simp

/-- The density of `x = (a+1)·t·R` times `dx/dt`. -/
theorem dens_mul {a t R S : ℝ} (ha : 0 < a) (ht : 0 < t) (hR : 0 < R) (hS : 0 < S) :
    dens a ((a + 1) * t * R) * ((a + 1) * S) = (a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a * Real.exp (psi a t R S) := by
  have c0 : 0 < (a + 1) * t := by positivity
  have e : Real.exp (psi a t R S) = R ^ (a - 1) * Real.exp (-((a + 1) * t * R)) * S := by
    rw [psi, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hS, Real.rpow_def_of_pos hR, mul_comm (a - 1)]
  rw [e, dens, Real.mul_rpow c0.le hR.le]; ring

theorem continuousOn_igamma {a : ℝ} (ha : 0 < a) : ContinuousOn (igamma a) (Ici 0) := by
  intro x hx
  rcases (mem_Ici.1 hx).eq_or_lt with h | h
  · subst h
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ a / Real.Gamma (a + 1)) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
      rw [Real.zero_rpow ha.ne'] at this
      simpa using (this.mono_left nhdsWithin_le_nhds).div_const (Real.Gamma (a + 1))
    rw [ContinuousWithinAt, igamma_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using igamma_nonneg ha hx
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases (mem_Ici.1 hx).eq_or_lt with h | h
      · subst h; simp [Real.zero_rpow ha.ne']
      · exact P_le_pow ha h
  · exact (hasDerivAt_igamma_right ha h).continuousAt.continuousWithinAt

/-- **A piece.** `R`, `R'`, `R''` on `[p, q]`, the derivative of `Ψ` below `δ`. -/
theorem Near.step {δ a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (h1 : δ * q ≤ 1 / 100) (hδ : 0 ≤ δ) {R R' R'' : ℝ → ℝ}
    (d0 : ∀ t ∈ Icc p q, HasDerivAt R (R' t) t) (d1 : ∀ t ∈ Icc p q, HasDerivAt R' (R'' t) t)
    (r0 : ∀ t ∈ Icc p q, 0 < R t) (s0 : ∀ t ∈ Icc p q, 0 < R t + t * R' t)
    (hb : ∀ t ∈ Icc p q, |(a - 1) * (R' t / R t) - (a + 1) * (R t + t * R' t) + (2 * R' t + t * R'' t) / (R t + t * R' t)| ≤ δ)
    (H : Near δ a p (R p) (R p + p * R' p)) {t : ℝ} (ht : t ∈ Icc p q) : Near δ a t (R t) (R t + t * R' t) := by
  have a1 : 0 < a + 1 := by linarith only [ha]
  have dS : ∀ t ∈ Icc p q, HasDerivAt (fun t => R t + t * R' t) (2 * R' t + t * R'' t) t := fun t ht =>
    ((d0 t ht).add ((hasDerivAt_id t).mul (d1 t ht))).congr_deriv (by simp only [id]; ring)
  have dX : ∀ t ∈ Icc p q, HasDerivAt (fun t => (a + 1) * t * R t) ((a + 1) * (R t + t * R' t)) t := fun t ht => by
    have h := ((hasDerivAt_id t).const_mul (a + 1)).mul (d0 t ht)
    exact h.congr_deriv (by simp only [id]; ring)
  have dP : ∀ t ∈ Icc p q, HasDerivAt (fun t => psi a t (R t) (R t + t * R' t))
      ((a - 1) * (R' t / R t) - (a + 1) * (R t + t * R' t) + (2 * R' t + t * R'' t) / (R t + t * R' t)) t := fun t ht => by
    have h := ((((d0 t ht).log (r0 t ht).ne').const_mul (a - 1)).sub (dX t ht)).add ((dS t ht).log (s0 t ht).ne')
    exact h
  have P1 : ∀ t ∈ Icc p q, |psi a t (R t) (R t + t * R' t)| ≤ δ * t := fun t ht => by
    have h := sub_le_of_deriv (g := fun t => δ * t) (g' := fun _ => δ) (fun t ht => (dP t ht).continuousAt.continuousWithinAt)
      (by fun_prop) (fun t ht => dP t (Ioo_subset_Icc_self ht)) (fun t _ => by simpa using (hasDerivAt_id t).const_mul δ)
      (fun t ht => hb t (Ioo_subset_Icc_self ht)) ht
    have h3 := abs_sub_abs_le_abs_sub (psi a t (R t) (R t + t * R' t)) (psi a p (R p) (R p + p * R' p))
    linarith only [h, h3, H.1]
  refine ⟨P1 t ht, ?_⟩
  set κ := 101 / 100 * δ * (a / (a + 1)) with hκ
  have cpt : Continuous (pOf a) := by
    unfold pOf
    exact ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr ha.le)).div_const _
  have cI : ContinuousOn (fun t => igamma a ((a + 1) * t * R t)) (Icc p q) := by
    refine (continuousOn_igamma ha).comp (fun t ht => (dX t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    have := r0 t ht
    have t0 := hp.trans ht.1
    exact mem_Ici.2 (by positivity)
  have h := sub_le_of_deriv (f := fun t => igamma a ((a + 1) * t * R t) - pOf a t) (g := fun t => κ * (t * pOf a t))
    (f' := fun t => (a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a * (Real.exp (psi a t (R t) (R t + t * R' t)) - 1))
    (g' := fun t => 101 / 100 * δ * t * ((a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a))
    (cI.sub cpt.continuousOn) (by fun_prop) ?_ ?_ ?_ ht
  · have h3 := abs_sub_abs_le_abs_sub (igamma a ((a + 1) * t * R t) - pOf a t) (igamma a ((a + 1) * p * R p) - pOf a p)
    have h4 := H.2
    rw [← hκ] at h4
    linarith only [h, h3, h4]
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have t0 : 0 < t := lt_of_le_of_lt hp ht.1
    have x0 : 0 < (a + 1) * t * R t := by have := r0 t ht'; positivity
    have e := ((hasDerivAt_igamma_right ha x0).comp t (dX t ht')).sub (hasDerivAt_pOf ha t0)
    refine e.congr_deriv ?_
    have := dens_mul ha t0 (r0 t ht') (s0 t ht')
    rw [dens] at this
    rw [this]; ring
  · intro t ht
    have t0 : 0 < t := lt_of_le_of_lt hp ht.1
    have e := ((hasDerivAt_id t).mul (hasDerivAt_pOf ha t0)).const_mul κ
    refine e.congr_deriv ?_
    have := t_mul_dpt ha t0
    simp only [id, one_mul]
    have k : pOf a t = t * ((a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a) / a := by rw [this]; field_simp
    rw [k, hκ]; field_simp; ring
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have t0 : 0 < t := lt_of_le_of_lt hp ht.1
    have g0 := Real.Gamma_pos_of_pos ha
    have c0 : 0 < (a + 1) * ((a + 1) * t) ^ (a - 1) / Real.Gamma a := by positivity
    rw [abs_mul, abs_of_pos c0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ c0.le
    have := abs_exp_sub_one (P1 t ht') ((mul_le_mul_of_nonneg_left ht.2.le hδ).trans h1)
    linarith only [this]

end Mathri.Special.GammaIncInv
