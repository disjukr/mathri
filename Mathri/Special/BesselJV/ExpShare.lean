/-
Below the transition the program takes `exp(∓η)` of one `η`, whose error `δ` grows with `v`. It moves `J` and `Y` in opposite ways, so in
`f = c·J - s·Y` it leaves `δ·(c·J + s·Y)`, and this is at most `κ·|f| + 2/((1 + ρ)r)·|x·f'|` (`share`): with `α = x·J'/J` and `β = -x·Y'/Y`,
`κ` bounds `(α - β)/(α + β)`. Here `r ≤ α ≤ r·(1 + g/2)` (`j_up`), and the cells of `Y` give `β ≥ ρ·r`.
-/
module

public import Mathri.Special.BesselJV.ExpFin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Filter Topology
open Mathri.Special.BesselN hiding along_of edge_val evOK ezOK xT fT vT K0 K0_pos pT pV vM bC aC rowF y_join y_step cell_y

/-- `x·J' ≤ (r + a²/(2r²))·J`: `(x·J' - u·J)·√x·exp(-η)/√r` decreases from 0. -/
theorem j_up {n x : ℝ} (n0 : 0 < n) (hx : 0 < x) (hn : x < n) (hJ : ∀ t, 0 < t → t ≤ x → 0 < jV n t) :
    jD n x ≤ rE n x * (1 + gE n x / 2) * jV n x := by
  have D : ∀ t, 0 < t → t < n → HasDerivAt (fun t => (jD n t - rE n t * (1 + gE n t / 2) * jV n t) * (√t * aE (-1) n t))
      (-((rE n t + n ^ 2 * t ^ 2 / rE n t ^ 4 + (n ^ 2) ^ 2 / (4 * rE n t ^ 4)) * jV n t / t * (√t * aE (-1) n t))) t := by
    intro t t0 tn
    have r0 := rE_pos t0 tn
    have rs := rE_sq t0 tn
    have s0 := Real.sqrt_pos.2 t0
    have ss := Real.sq_sqrt t0.le
    have hq : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √t)) t := (hasDerivAt_id t).sqrt t0.ne'
    refine (((jD_has n t0).sub (((rE_has t0 tn).fun_mul (((gE_has t0 tn).div_const 2).const_add 1)).fun_mul (jV_has n t0))).mul
      (hq.fun_mul (aE_has (-1) t0 tn))).congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [kE_eq t0 tn, gE]
    have n2 : n ^ 2 = rE n t ^ 2 + t ^ 2 := by linarith only [rs]
    rw [n2]
    generalize rE n t = r at *
    generalize aE (-1) n t = a at *
    generalize jV n t = J at *
    generalize jD n t = D at *
    generalize √t = q at *
    subst ss
    field_simp
    ring
  have m : AntitoneOn (fun t => (jD n t - rE n t * (1 + gE n t / 2) * jV n t) * (√t * aE (-1) n t)) (Set.Ioc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 x) (fun t ht => (D t ht.1 (ht.2.trans_lt hn)).continuousAt.continuousWithinAt)
      (fun t ht => (D t (interior_subset ht).1 ((interior_subset ht).2.trans_lt hn)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    obtain ⟨t0, t1⟩ := interior_subset ht
    have tn := t1.trans_lt hn
    rw [(D t t0 tn).deriv]
    have := rE_pos t0 tn; have := aE_pos (-1) t0 tn; have := hJ t t0 t1; have := Real.sqrt_pos.2 t0
    exact neg_nonpos.2 (by positivity)
  have lim : Tendsto (fun t => (jD n t - rE n t * (1 + gE n t / 2) * jV n t) * (√t * aE (-1) n t)) (𝓝[>] 0) (𝓝 0) := by
    have r : Tendsto (rE n) (𝓝[>] 0) (𝓝 (rE n 0)) :=
      ((show Continuous (rE n) by unfold rE; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    have q : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 (√0)) := (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ((jD_lim n0).sub ((r.mul (((k_lim n0).2.1.div_const 2).const_add 1)).mul (jV_lim0 n0))).mul (q.mul (a_lim n0))
    simpa using this
  have k : (jD n x - rE n x * (1 + gE n x / 2) * jV n x) * (√x * aE (-1) n x) ≤ 0 :=
    ge_of_tendsto lim (Filter.eventually_of_mem (Ioc_mem_nhdsGT hx) fun t ht => m ht (Set.right_mem_Ioc.2 hx) ht.2)
  have T := mul_pos (Real.sqrt_pos.2 hx) (aE_pos (-1) hx hn)
  linarith only [nonpos_of_mul_nonpos_left k T]

/-- `|c·J + s·Y|` for `f = c·J - s·Y`, `D = c·J' - s·Y'`. -/
theorem share {J j Y y r A ρ κ : ℝ} (hJ : 0 < J) (hY : Y < 0) (r0 : 0 < r) (ρ0 : 0 < ρ) (j0 : r * J ≤ j) (j1 : j ≤ A * r * J) (y0 : ρ * r * -Y ≤ y)
    (p : 0 ≤ -Y * j - J * y) (hκ : A - ρ ≤ κ * (A + ρ)) (c s : ℝ) :
    |c * J + s * Y| ≤ κ * |c * J - s * Y| + 2 / ((1 + ρ) * r) * |c * j - s * y| := by
  have Y0 : 0 < -Y := neg_pos.2 hY
  have ea : j = j / J * J := (div_mul_cancel₀ _ hJ.ne').symm
  have eb : y = y / -Y * -Y := (div_mul_cancel₀ _ Y0.ne').symm
  have a0 : r ≤ j / J := (le_div_iff₀ hJ).2 j0
  have a1 : j / J ≤ A * r := (div_le_iff₀ hJ).2 j1
  have b0 : ρ * r ≤ y / -Y := (le_div_iff₀ Y0).2 y0
  have b1 : y / -Y ≤ j / J := by rw [div_le_div_iff₀ Y0 hJ]; linarith only [p]
  generalize j / J = α at *
  generalize y / -Y = β at *
  subst ea eb
  have ρr := mul_pos ρ0 r0
  have S0 : 0 < α + β := by linarith only [a0, b0, r0, ρr]
  have Aρ : 0 < A + ρ := by
    have : 0 < (A + ρ) * r := by linarith only [a0, a1, r0, ρr]
    exact pos_of_mul_pos_left this r0.le
  -- `(α - β) ≤ κ·(α + β)`
  have k : α - β ≤ κ * (α + β) := by
    have t1 : (α - β) * (A + ρ) ≤ (A - ρ) * (α + β) := by
      have := mul_le_mul_of_nonneg_left a1 ρ0.le
      have := mul_le_mul_of_nonneg_left b0 (by linarith only [Aρ, a0, a1, r0, ρ0, pos_of_mul_pos_left ((r0.trans_le a0).trans_le a1) r0.le] : 0 ≤ A)
      linarith only [‹ρ * α ≤ _›, this]
    have t2 := mul_le_mul_of_nonneg_right hκ S0.le
    exact le_of_mul_le_mul_right (by linarith only [t1, t2]) Aρ
  have e : c * J + s * Y = (2 * (c * (α * J) - s * (β * -Y)) - (α - β) * (c * J - s * Y)) / (α + β) := by
    field_simp; ring
  have h2 : 2 / (α + β) ≤ 2 / ((1 + ρ) * r) := div_le_div_of_nonneg_left two_pos.le (by positivity) (by linarith only [a0, b0])
  rw [e, abs_div, abs_of_pos S0, div_le_iff₀ S0]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by linarith only [b1] : 0 ≤ α - β)]
  have m1 := mul_le_mul_of_nonneg_right k (abs_nonneg (c * J - s * Y))
  have m2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 S0.le) (abs_nonneg (c * (α * J) - s * (β * -Y)))
  rw [div_mul_cancel₀ _ S0.ne'] at m2
  linarith only [m1, m2]

/-- The program's values `J'`, `Y'`: the tables' `tJ`, `tY` with the factors `1 - δ`, `1 + δ` of one `δ` and errors `w` of their own. -/
theorem share_fin {J j Y y r A ρ κ εJ εY δ d wJ wY ε e tJ tY pJ pY : ℝ} (hJ : 0 < J) (hY : Y < 0) (r0 : 0 < r) (ρ0 : 0 < ρ) (j0 : r * J ≤ j)
    (j1 : j ≤ A * r * J) (y0 : ρ * r * -Y ≤ y) (p : 0 ≤ -Y * j - J * y) (hκ : A - ρ ≤ κ * (A + ρ)) (κ0 : 0 ≤ κ)
    (refl : ∀ {eJ eY e₁ e₂ ε₀ : ℝ}, |eJ| ≤ e₁ * J → |eY| ≤ e₂ * -Y → e₁ + e₂ ≤ 2 * ε₀ → e₂ ≤ ε₀ → ∀ c s : ℝ,
      |c * eJ - s * eY| ≤ ε₀ * aL (c * J - s * Y) (c * j - s * y))
    (hδ : |δ| ≤ d) (hr : |δ| ≤ e * r) (eJ0 : 0 ≤ εJ) (eY0 : 0 ≤ εY) (tj : |tJ - J| ≤ εJ * |J|) (ty : |tY - Y| ≤ εY * |Y|)
    (pj : |pJ - (1 - δ) * tJ| ≤ wJ * |J|) (py : |pY - (1 + δ) * tY| ≤ wY * |Y|)
    (yj : εY * (1 + d) + wY ≤ εJ * (1 + d) + wJ) (f1 : (εJ + εY) / 2 * (1 + d) + (wJ + wY) / 2 + κ * d + 2 * e ≤ ε) (c s : ℝ) :
    |c * (pJ - J) - s * (pY - Y)| ≤ ε * aL (c * J - s * Y) (c * j - s * y) := by
  have Y0 : 0 < -Y := neg_pos.2 hY
  rw [abs_of_pos hJ] at tj pj
  rw [abs_of_neg hY] at ty py
  have d0 := (abs_nonneg _).trans hδ
  have one : ∀ {t F P σ η w : ℝ}, 0 < t → |σ| = 1 → 0 ≤ η → |F| ≤ η * t → |P| ≤ w * t → |F * (1 + σ * δ) + P| ≤ (η * (1 + d) + w) * t := by
    intro t F P σ η w t0 hσ η0 h1 h2
    have a : |1 + σ * δ| ≤ 1 + d := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, hσ, one_mul]; linarith only [hδ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul h1 a (abs_nonneg _) (mul_nonneg η0 t0.le)
    linarith only [this, h2]
  have a1 := one (σ := -1) hJ (by norm_num) eJ0 tj pj
  have a2 := one (σ := 1) Y0 (by norm_num) eY0 ty py
  have R := refl a1 a2 (ε₀ := (εJ + εY) / 2 * (1 + d) + (wJ + wY) / 2) (by linarith only) (by linarith only [yj]) c s
  have S := share hJ hY r0 ρ0 j0 j1 y0 p hκ c s
  rw [show c * (pJ - J) - s * (pY - Y) = (c * ((tJ - J) * (1 + -1 * δ) + (pJ - (1 - δ) * tJ)) - s * ((tY - Y) * (1 + 1 * δ) + (pY - (1 + δ) * tY))) -
    δ * (c * J + s * Y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have g1 := mul_le_mul_of_nonneg_left S (abs_nonneg δ)
  have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ κ0) (abs_nonneg (c * J - s * Y))
  have e0 : 0 ≤ e := by
    by_contra n
    linarith only [mul_neg_of_neg_of_pos (not_le.1 n) r0, hr, abs_nonneg δ]
  have g3 : |δ| * (2 / ((1 + ρ) * r)) ≤ 2 * e := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_nonneg (mul_nonneg e0 r0.le) ρ0.le
    linarith only [hr, this]
  have g3 := mul_le_mul_of_nonneg_right g3 (abs_nonneg (c * j - s * y))
  have m := aL_mix (α := κ * d) (β := 2 * e) (ε := κ * d + 2 * e) (mul_nonneg κ0 d0) (by linarith only [e0]) (by linarith only [e0, mul_nonneg κ0 d0]) (c * J - s * Y) (c * j - s * y)
  have f1 := mul_le_mul_of_nonneg_right f1 (aL_nonneg (c * J - s * Y) (c * j - s * y))
  linarith only [R, g1, g2, g3, f1, m]

end Mathri.Special.BesselJV
