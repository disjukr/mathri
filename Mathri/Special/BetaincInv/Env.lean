/-
The logarithm `f` of the incomplete beta function in `t = log(x/(1-x))`, near a point: what its derivatives are made of.

With `g = f'`, `n = a (1-x) - b x`, `m = (a+b) x (1-x)` and `s = 1 - 2x`:
`g' = g (n - g)`, `n' = -m`, `m' = m s`, `s' = (s^2 - 1)/2`. `Flow` holds just this, on an interval around 0; the bounds of `g`, `h = n - g` and `m`
there follow from their values at 0 by the mean value theorem at the points where they are largest (`1/g` has the derivative `1 - n/g`).
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace Mathri.Special.BetaincInv

/-- The logarithm `f`, its derivative `g` and the quantities they are made of, on `[-D, D]`. -/
structure Flow (f g n m s : ℝ → ℝ) (D : ℝ) : Prop where
  hf : ∀ t, |t| ≤ D → HasDerivAt f (g t) t
  hg : ∀ t, |t| ≤ D → HasDerivAt g (g t * (n t - g t)) t
  hn : ∀ t, |t| ≤ D → HasDerivAt n (-m t) t
  hm : ∀ t, |t| ≤ D → HasDerivAt m (m t * s t) t
  hs : ∀ t, |t| ≤ D → HasDerivAt s ((s t ^ 2 - 1) / 2) t
  g0 : ∀ t, |t| ≤ D → 0 < g t
  m0 : ∀ t, |t| ≤ D → 0 ≤ m t
  s1 : ∀ t, |t| ≤ D → |s t| ≤ 1

/-- A function whose derivative is at most `C` on `[-D, D]` moves by at most `C D` from its value at 0. -/
theorem move {u u' : ℝ → ℝ} {D C : ℝ} (h : ∀ t, |t| ≤ D → HasDerivAt u (u' t) t) (hC : ∀ t, |t| ≤ D → |u' t| ≤ C) {t : ℝ} (ht : |t| ≤ D) :
    |u t - u 0| ≤ C * D := by
  have hD : 0 ≤ D := (abs_nonneg t).trans ht
  have h0 : |(0 : ℝ)| ≤ D := by simpa using hD
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 h0)
  have := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := u') (C := C)
    (fun x hx => (h x (abs_le.2 hx)).hasDerivWithinAt) (fun x hx => by simpa using hC x (abs_le.2 hx)) (abs_le.1 h0) (abs_le.1 ht)
  simp only [Real.norm_eq_abs, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left ht hc)

/-- The largest value of `|u|` on `[-D, D]`. -/
theorem top {u u' : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (h : ∀ t, |t| ≤ D → HasDerivAt u (u' t) t) :
    ∃ t, |t| ≤ D ∧ ∀ r, |r| ≤ D → |u r| ≤ |u t| := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (-D) D) ⟨0, by constructor <;> linarith⟩
    (f := fun t => |u t|) (fun x hx => ((h x (abs_le.2 hx)).continuousAt.abs).continuousWithinAt)
  exact ⟨t, abs_le.2 ht, fun r hr => hm (abs_le.1 hr)⟩

variable {f g n m s : ℝ → ℝ} {D : ℝ}

theorem m_le (F : Flow f g n m s D) (h1 : D < 1) {t : ℝ} (ht : |t| ≤ D) : m t ≤ m 0 / (1 - D) := by
  have hD : 0 ≤ D := (abs_nonneg t).trans ht
  obtain ⟨r, hr, hM⟩ := top hD F.hm
  have h := move F.hm (C := |m r|) (fun x hx => by
    rw [abs_mul]; exact (mul_le_mul (hM x hx) (F.s1 x hx) (abs_nonneg _) (abs_nonneg _)).trans (by rw [mul_one])) hr
  have hr0 := F.m0 r hr
  have h2 := hM t ht
  rw [abs_of_nonneg (F.m0 t ht)] at h2
  rw [abs_of_nonneg hr0] at h h2
  rw [le_div_iff₀ (by linarith)]
  have h3 := (abs_le.1 h).2
  calc m t * (1 - D) ≤ m r * (1 - D) := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ ≤ m 0 := by linarith only [h3]

theorem n_le (F : Flow f g n m s D) (h1 : D < 1) {t : ℝ} (ht : |t| ≤ D) : |n t| ≤ |n 0| + m 0 / (1 - D) * D := by
  have h := move F.hn (C := m 0 / (1 - D)) (fun x hx => by rw [abs_neg, abs_of_nonneg (F.m0 x hx)]; exact m_le F h1 hx) ht
  have := abs_sub_abs_le_abs_sub (n t) (n 0)
  linarith only [h, this]

/-- `1/g` moves by at most `D (1 + N Y)`, `Y` its largest value. -/
theorem inv_near (F : Flow f g n m s D) {N : ℝ} (hN : ∀ t, |t| ≤ D → |n t| ≤ N) (h1 : N * D < 1) {t : ℝ} (ht : |t| ≤ D) :
    |(g t)⁻¹ - (g 0)⁻¹| ≤ (1 + N * (((g 0)⁻¹ + D) / (1 - N * D))) * D := by
  have hD : 0 ≤ D := (abs_nonneg t).trans ht
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN t ht)
  have hd : ∀ x, |x| ≤ D → HasDerivAt (fun x => (g x)⁻¹) (1 - n x * (g x)⁻¹) x := fun x hx => by
    have hx0 := (F.g0 x hx).ne'
    convert (F.hg x hx).inv hx0 using 1
    field_simp; ring
  have hb : ∀ {Y : ℝ}, (∀ x, |x| ≤ D → |(g x)⁻¹| ≤ Y) → ∀ x, |x| ≤ D → |1 - n x * (g x)⁻¹| ≤ 1 + N * Y := fun hY x hx => by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add_right (mul_le_mul (hN x hx) (hY x hx) (abs_nonneg _) hN0) 1
  obtain ⟨r, hr, hM⟩ := top hD hd
  have h := (abs_le.1 (move hd (hb hM) hr)).2
  have hr0 := inv_pos.2 (F.g0 r hr)
  rw [abs_of_pos hr0] at h hM
  have hY : (g r)⁻¹ ≤ ((g 0)⁻¹ + D) / (1 - N * D) := by
    rw [le_div_iff₀ (by linarith only [h1])]; linarith only [h]
  exact move hd (hb fun x hx => (hM x hx).trans hY) ht

/-- `h = n - g` within the interval, from a bound `G` of `g`. -/
theorem h_le (F : Flow f g n m s D) (h1 : D < 1) {G : ℝ} (hG : ∀ t, |t| ≤ D → g t ≤ G) (h2 : G * D < 1) {t : ℝ} (ht : |t| ≤ D) :
    |n t - g t| ≤ (|n 0 - g 0| + m 0 / (1 - D) * D) / (1 - G * D) := by
  have hD : 0 ≤ D := (abs_nonneg t).trans ht
  have hd : ∀ x, |x| ≤ D → HasDerivAt (fun x => n x - g x) (-m x - g x * (n x - g x)) x := fun x hx => (F.hn x hx).sub (F.hg x hx)
  obtain ⟨r, hr, hM⟩ := top hD hd
  have h := move hd (C := m 0 / (1 - D) + G * |n r - g r|) (fun x hx => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_of_nonneg (F.m0 x hx)]; exact m_le F h1 hx
    · rw [abs_mul, abs_of_pos (F.g0 x hx)]
      exact mul_le_mul (hG x hx) (hM x hx) (abs_nonneg _) ((F.g0 x hx).le.trans (hG x hx))) hr
  have h3 := abs_sub_abs_le_abs_sub (n r - g r) (n 0 - g 0)
  refine (hM t ht).trans ?_
  rw [le_div_iff₀ (by linarith only [h2])]
  linarith only [h, h3]

end Mathri.Special.BetaincInv
