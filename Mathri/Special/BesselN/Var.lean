/-
Variation of constants for Bessel's equation from infinity. With `r = √(x² - n²)`, `u = 1/r` (`uN`), a function `w` with

    |w'| ≤ C·x·(u³ + n²·u⁵),    w → L

has `|w - L| ≤ C·(u + n²·u³/3)` (`from_inf`), for every `n`. Of `y` with `x·(x·y')' + (x² - n²)·y = ρ` and a solution `F`,
`w = F·(x·y') - (x·F')·y` has `w' = F·ρ/x` (`wr_has`), and two of them give `y` back (`of_wr`).
-/
module

public import Mathri.Special.BesselN.Rec
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ Filter Topology

/-- `1/√(x² - N)`. -/
noncomputable def uN (N x : ℝ) : ℝ := 1 / √(x ^ 2 - N)

theorem uN_pos {N x : ℝ} (h : N < x ^ 2) : 0 < uN N x := one_div_pos.2 (Real.sqrt_pos.2 (sub_pos.2 h))

theorem uN_sq {N x : ℝ} (h : N < x ^ 2) : (x ^ 2 - N) * uN N x ^ 2 = 1 := by
  have h := sub_pos.2 h
  rw [uN, div_pow, Real.sq_sqrt h.le, one_pow, mul_one_div_cancel h.ne']

theorem uN_has {N x : ℝ} (h : N < x ^ 2) : HasDerivAt (uN N) (-(x * uN N x ^ 3)) x := by
  have h0 := sub_pos.2 h
  have a : HasDerivAt (fun x : ℝ => x ^ 2 - N) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).sub_const N
  have s := (Real.sqrt_pos.2 h0).ne'
  refine ((hasDerivAt_const x (1 : ℝ)).div (a.sqrt h0.ne') s).congr_deriv ?_
  rw [uN]; field_simp; ring

theorem uN_lim (N : ℝ) : Tendsto (uN N) atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => x ^ 2 - N) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  exact (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp a)).congr fun x => by simp [uN]

theorem from_inf {N C L x : ℝ} {w w' : ℝ → ℝ} (h0 : 0 < x) (hN : N < x ^ 2) (hw : ∀ t, x ≤ t → HasDerivAt w (w' t) t)
    (hb : ∀ t, x ≤ t → |w' t| ≤ C * (t * (uN N t ^ 3 + N * uN N t ^ 5))) (hL : Tendsto w atTop (𝓝 L)) :
    |w x - L| ≤ C * (uN N x + N * uN N x ^ 3 / 3) := by
  have hX : ∀ t, x ≤ t → N < t ^ 2 := fun t ht => hN.trans_le (pow_le_pow_left₀ h0.le ht 2)
  have hM : ∀ t, x ≤ t → HasDerivAt (fun t => C * (uN N t + N * uN N t ^ 3 / 3)) (-(C * (t * (uN N t ^ 3 + N * uN N t ^ 5)))) t :=
    fun t ht => by
      have u := uN_has (hX t ht)
      refine ((u.add (((u.pow 3).const_mul N).div_const 3)).const_mul C).congr_deriv ?_
      push_cast; ring
  have lM : Tendsto (fun t => C * (uN N t + N * uN N t ^ 3 / 3)) atTop (𝓝 0) := by
    simpa using ((uN_lim N).add ((((uN_lim N).pow 3).const_mul N).div_const 3)).const_mul C
  have m1 : MonotoneOn (fun t => w t - C * (uN N t + N * uN N t ^ 3 / 3)) (Set.Ici x) := by
    have d := fun t (ht : x ≤ t) => (hw t ht).sub (hM t ht)
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht := interior_subset ht
    refine le_of_le_of_eq ?_ (d t ht).deriv.symm
    linarith only [(abs_le.1 (hb t ht)).1]
  have m2 : AntitoneOn (fun t => w t + C * (uN N t + N * uN N t ^ 3 / 3)) (Set.Ici x) := by
    have d := fun t (ht : x ≤ t) => (hw t ht).add (hM t ht)
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht := interior_subset ht
    refine le_of_eq_of_le (d t ht).deriv ?_
    linarith only [(abs_le.1 (hb t ht)).2]
  have a := ge_of_tendsto (hL.sub lM) ((eventually_ge_atTop x).mono fun t ht => m1 Set.self_mem_Ici ht ht)
  have b := le_of_tendsto (hL.add lM) ((eventually_ge_atTop x).mono fun t ht => m2 Set.self_mem_Ici ht ht)
  simp only [sub_zero, add_zero] at a b
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- `w' = F·ρ/x`, with `d = x·y'`. -/
theorem wr_has {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) (n : ℕ) {x ρ : ℝ} (hx : 0 < x) {y d : ℝ → ℝ} (hy : HasDerivAt y (d x / x) x)
    (hd : HasDerivAt d (((n ^ 2 - x ^ 2) * y x + ρ) / x) x) :
    HasDerivAt (fun x => sN f₀ f₁ n x * d x - dN f₀ f₁ n x * y x) (sN f₀ f₁ n x * ρ / x) x := by
  refine (((sN_has h hx n).mul hd).sub ((dN_has h hx n).mul hy)).congr_deriv ?_
  field_simp; ring

/-- `y` and `x·y'` from the two Wronskians, near `α·F + β·G`. -/
theorem of_wr {w F G D K y d a b α β B E : ℝ} (hw : 0 < w) (hW : F * K - D * G = w) (ha : F * d - D * y = a) (hb : G * d - K * y = b)
    (e1 : |a - β * w| ≤ w * E) (e2 : |b - -(α * w)| ≤ w * E) (hF : |F| ≤ B) (hG : |G| ≤ B) :
    |y - (α * F + β * G)| ≤ 2 * B * E := by
  have e : w * (y - (α * F + β * G)) = G * (a - β * w) - F * (b - -(α * w)) := by
    rw [← ha, ← hb, ← hW]; ring
  have B0 := (abs_nonneg F).trans hF
  refine le_of_mul_le_mul_left ?_ hw
  rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have p := mul_le_mul hG e1 (abs_nonneg _) B0
  have q := mul_le_mul hF e2 (abs_nonneg _) B0
  linarith only [p, q]

end Mathri.Special.BesselN
