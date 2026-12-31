/-
The inverse of `Γ(a, x) = Γ(a)·Q(a, x)` in `x` for `a ≤ 1`, by `y = -log Γ(a, x)`. A function `X(y)` is near it where
`Ψ = (a-1)·log X - X + log X' + y` is small: `-e^-y·e^Ψ` is the derivative of `Γ(a, X(y))`. From the top of the range of `y`, where
`Γ(a, X) ≤ 2·e^-y` is all that is needed, down (`TNear.step`). `e^x·Γ(a, x)` falls, so `X` is as near `x` as
`Γ(a, X)` is, relatively, to `Γ(a, x)` (`TNear.near`).
-/
module

public import Mathri.Special.GammaIncInv.Low
import Mathri.Special.GammaInc.Top
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set

/-- `Γ(a, x)`. -/
noncomputable def gc (a x : ℝ) : ℝ := Real.Gamma a * igammac a x

/-- `x^(a-1)·e^-x`. -/
noncomputable def gd (a x : ℝ) : ℝ := x ^ (a - 1) * Real.exp (-x)

theorem gd_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < gd a x := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)

theorem gd_eq {a : ℝ} (ha : 0 < a) (x : ℝ) : Real.Gamma a * dens a x = gd a x := by
  have := Real.Gamma_pos_of_pos ha
  unfold dens gd; field_simp

theorem hasDerivAt_gc {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : HasDerivAt (gc a) (-gd a x) x := by
  have h := ((hasDerivAt_igamma_right ha hx).const_sub 1).const_mul (Real.Gamma a)
  refine h.congr_deriv ?_
  have := Real.Gamma_pos_of_pos ha
  unfold gd; field_simp

theorem igamma_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : igamma a x ≤ 1 :=
  le_top ha hx (F := fun _ => 1) (F' := fun _ => 0) (fun t _ => hasDerivAt_const t 1) (fun _ ht => (dens_pos ha (hx.trans_le ht)).le)
    tendsto_const_nhds

theorem gc_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 ≤ gc a x :=
  mul_nonneg (Real.Gamma_pos_of_pos ha).le (by unfold igammac; linarith only [igamma_le_one ha hx])

theorem gc_le {a x : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) : gc a x ≤ gd a x := by
  have h : 1 - dens a x ≤ igamma a x := by
    refine ge_top (F := fun t => 1 - dens a t) (F' := fun t => -(((a - 1) / t - 1) * dens a t)) ha hx
      (fun t ht => (hasDerivAt_dens (hx.trans_le ht)).const_sub 1) (fun t ht => ?_) ?_
    · have t0 : 0 < t := hx.trans_le ht
      have := mul_nonneg (div_nonneg (by linarith only [h1] : 0 ≤ 1 - a) t0.le) (dens_pos ha t0).le
      have e : (a - 1) / t = -((1 - a) / t) := by rw [← neg_div]; ring
      rw [e]; linarith only [this]
    · simpa using (tendsto_dens a).const_sub 1
  rw [← gd_eq ha]
  refine mul_le_mul_of_nonneg_left ?_ (Real.Gamma_pos_of_pos ha).le
  unfold igammac; linarith only [h]

/-- `e^x·Γ(a, x)` falls. -/
theorem gc_exp_anti {a x z : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (hxz : x ≤ z) : gc a z * Real.exp (z - x) ≤ gc a x := by
  have d : ∀ t, 0 < t → HasDerivAt (fun t => gc a t * Real.exp t) (-gd a t * Real.exp t + gc a t * Real.exp t) t := fun t ht =>
    (hasDerivAt_gc ha ht).mul (Real.hasDerivAt_exp t)
  have key : AntitoneOn (fun t => gc a t * Real.exp t) (Icc x z) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x z) (fun t ht => (d t (hx.trans_le ht.1)).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (d t (hx.trans ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(d t (hx.trans ht.1)).deriv]
      have := mul_le_mul_of_nonneg_right (gc_le ha h1 (hx.trans ht.1)) (Real.exp_pos t).le
      linarith only [this]
  have h := key (left_mem_Icc.2 hxz) (right_mem_Icc.2 hxz) hxz
  simp only at h
  rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos x)]
  exact h

noncomputable def psiT (a y X X1 : ℝ) : ℝ := (a - 1) * Real.log X - X + Real.log X1 + y

theorem gd_mul {a y X X1 : ℝ} (hX : 0 < X) (h1 : 0 < X1) : gd a X * X1 = Real.exp (-y) * Real.exp (psiT a y X X1) := by
  rw [gd, Real.rpow_def_of_pos hX]
  nth_rewrite 1 [← Real.exp_log h1]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, psiT]
  congr 1; ring

/-- `Γ(a, X)` is `e^-y` but for `δ` of it and `τ`. -/
def TNear (δ τ a y X : ℝ) : Prop := |gc a X - Real.exp (-y)| ≤ δ * Real.exp (-y) + τ

/-- The start. -/
theorem TNear.top {δ a y X X1 : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hX : 0 < X) (h : 51 / 100 ≤ X1) (hδ : 0 ≤ δ)
    (hp : |psiT a y X X1| ≤ 1 / 100) : TNear δ (Real.exp (-y)) a y X := by
  have x1 : 0 < X1 := by linarith only [h]
  have e0 := Real.exp_pos (-y)
  have k := gd_mul (a := a) (y := y) hX x1
  have k1 := (abs_le.1 (abs_exp_sub_one hp le_rfl)).2
  have k2 := mul_le_mul_of_nonneg_left h (gd_pos a hX).le
  have k3 := mul_le_mul_of_nonneg_left (by linarith only [k1] : Real.exp (psiT a y X X1) ≤ 102 / 100) e0.le
  have k4 := gc_le ha h1 hX
  have k5 := gc_nonneg ha hX
  have k6 := mul_nonneg hδ e0.le
  rw [TNear, abs_le]
  constructor <;> linarith only [k, k2, k3, k4, k5, k6]

/-- **A piece**, from its upper end down. -/
theorem TNear.step {δ e τ a p q : ℝ} (ha : 0 < a) (he : e ≤ 1 / 100) (hδ : 101 / 100 * e ≤ δ) {X X' : ℝ → ℝ}
    (d0 : ∀ y ∈ Icc p q, HasDerivAt X (X' y) y) (x0 : ∀ y ∈ Icc p q, 0 < X y) (x1 : ∀ y ∈ Icc p q, 0 < X' y)
    (hb : ∀ y ∈ Icc p q, |psiT a y (X y) (X' y)| ≤ e) (H : TNear δ τ a q (X q)) {y : ℝ} (hy : y ∈ Icc p q) : TNear δ τ a y (X y) := by
  have sub : Icc y q ⊆ Icc p q := Icc_subset_Icc_left hy.1
  have dE : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := fun t =>
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have dG : ∀ t ∈ Icc p q, HasDerivAt (fun t => gc a (X t) - Real.exp (-t)) (-gd a (X t) * X' t - -Real.exp (-t)) t := fun t ht =>
    ((hasDerivAt_gc ha (x0 t ht)).comp t (d0 t ht)).sub (dE t)
  have h := sub_le_of_deriv (f := fun t => gc a (X t) - Real.exp (-t)) (g := fun t => -(δ * Real.exp (-t)))
    (f' := fun t => -gd a (X t) * X' t - -Real.exp (-t)) (g' := fun t => δ * Real.exp (-t)) (p := y) (q := q)
    (fun t ht => (dG t (sub ht)).continuousAt.continuousWithinAt) (by fun_prop) (fun t ht => dG t (sub (Ioo_subset_Icc_self ht)))
    (fun t _ => (((dE t).const_mul δ).neg).congr_deriv (by ring)) (fun t ht => ?_) (right_mem_Icc.2 hy.2)
  · have h3 := abs_sub_abs_le_abs_sub (gc a (X y) - Real.exp (-y)) (gc a (X q) - Real.exp (-q))
    rw [abs_sub_comm (gc a (X y) - _)] at h3
    unfold TNear at H ⊢
    linarith only [h, h3, H]
  · have ht' := sub (Ioo_subset_Icc_self ht)
    have k := gd_mul (a := a) (y := t) (x0 t ht') (x1 t ht')
    have e0 := Real.exp_pos (-t)
    rw [show -gd a (X t) * X' t - -Real.exp (-t) = -(Real.exp (-t) * (Real.exp (psiT a t (X t) (X' t)) - 1)) by
      linear_combination -k, abs_neg, abs_mul, abs_of_pos e0, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_exp_sub_one (hb t ht') he).trans hδ) e0.le

/-- From `Γ(a, ·)` to `x`. -/
theorem near_of_gc {ε a x X : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hx : 0 < x) (hX : 0 < X) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 100) (g0 : 0 < gc a x)
    (h : |gc a X - gc a x| ≤ ε * gc a x) : |X - x| ≤ 102 / 100 * ε := by
  obtain ⟨l, u⟩ := abs_le.1 h
  rcases le_total X x with hl | hl
  · have k := gc_exp_anti ha h1 hX hl
    have k2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - X)) g0.le
    have k3 : gc a x * (x - X) ≤ gc a x * ε := by linarith only [k, k2, u]
    have := le_of_mul_le_mul_left k3 g0
    rw [abs_le]; constructor <;> linarith only [this, hl, e0]
  · have k := gc_exp_anti ha h1 hx hl
    have k2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X - x)) (gc_nonneg ha hX)
    have k4 := mul_le_mul_of_nonneg_right (by linarith only [l] : gc a x * (1 - ε) ≤ gc a X) (by linarith only [hl] : 0 ≤ X - x + 1)
    have k3 : gc a x * ((1 - ε) * (X - x + 1)) ≤ gc a x * 1 := by linarith only [k, k2, k4]
    have := le_of_mul_le_mul_left k3 g0
    have k5 := mul_le_mul_of_nonneg_right e1 (by linarith only [hl] : 0 ≤ X - x)
    rw [abs_of_nonneg (by linarith only [hl])]; linarith only [this, k5, e0]

/-- A function on `[-2, 2]` from its ends and its second derivative. -/
theorem abs_le_of_deriv2 {f f' f'' : ℝ → ℝ} {m β : ℝ} (d0 : ∀ w ∈ Icc (-2 : ℝ) 2, HasDerivAt f (f' w) w)
    (d1 : ∀ w ∈ Icc (-2 : ℝ) 2, HasDerivAt f' (f'' w) w) (hb : ∀ w ∈ Icc (-2 : ℝ) 2, |f'' w| ≤ β)
    (h1 : |f (-2)| ≤ m) (h2 : |f 2| ≤ m) {w : ℝ} (hw : w ∈ Icc (-2 : ℝ) 2) : |f w| ≤ m + 2 * β := by
  have β0 : 0 ≤ β := (abs_nonneg _).trans (hb w hw)
  have key : ∀ s : ℝ, |s| = 1 → s * f w ≤ m + 2 * β := by
    intro s hs
    have P : ∀ w : ℝ, HasDerivAt (fun w => β * (w * w / 2)) (β * w) w := fun w =>
      ((((hasDerivAt_id w).mul (hasDerivAt_id w)).div_const 2).const_mul β).congr_deriv (by simp only [id]; ring)
    have c : ConvexOn ℝ (Icc (-2) 2) (fun w => s * f w + β * (w * w / 2)) := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := fun w => s * f' w + β * w) (f'' := fun w => s * f'' w + β)
        (fun t ht => (((d0 t ht).const_mul s).add (P t)).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      · exact (((d0 t (interior_subset ht)).const_mul s).add (P t)).hasDerivWithinAt
      · exact (((d1 t (interior_subset ht)).const_mul s).add (((hasDerivAt_id t).const_mul β).congr_deriv (mul_one β))).hasDerivWithinAt
      · have h := hb t (interior_subset ht)
        have : |s * f'' t| ≤ β := by rwa [abs_mul, hs, one_mul]
        linarith only [(abs_le.1 this).1]
    have h := c.le_max_of_mem_Icc (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) hw
    have b : ∀ v : ℝ, |f v| ≤ m → s * f v ≤ m := fun v hv => by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, hs, one_mul]
    have b1 := b _ h1
    have b2 := b _ h2
    have : max (s * f (-2) + β * (-2 * -2 / 2)) (s * f 2 + β * (2 * 2 / 2)) ≤ m + 2 * β :=
      max_le (by linarith only [b1]) (by linarith only [b2])
    have w0 := mul_nonneg β0 (div_nonneg (mul_self_nonneg w) (by norm_num) : 0 ≤ w * w / 2)
    linarith only [h, this, w0]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

/-! ## The range in terms of `Q` -/

/-- `y = -log(Q/a) - log Γ(a + 1)`. -/
theorem gc_eq_exp {a x : ℝ} (ha : 0 < a) (hq : 0 < igammac a x) :
    gc a x = Real.exp (-(-Real.log (igammac a x / a) - Real.log (Real.Gamma (a + 1)))) := by
  have g := Real.Gamma_pos_of_pos ha
  rw [show -(-Real.log (igammac a x / a) - Real.log (Real.Gamma (a + 1))) = Real.log (igammac a x / a) + Real.log (Real.Gamma (a + 1)) by ring,
    Real.exp_add, Real.exp_log (div_pos hq ha), Real.exp_log (Real.Gamma_pos_of_pos (by linarith only [ha])), Real.Gamma_add_one ha.ne', gc]
  field_simp

end Mathri.Special.GammaIncInv
