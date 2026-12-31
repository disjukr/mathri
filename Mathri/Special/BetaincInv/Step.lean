/-
The step: Taylor's formula of `f = log I` to the fifth order, with the sixth derivative bounded on the interval, and the place of the root.

The derivatives of `f` over `g = f'` are polynomials `r2 = h`, `r3`, `r4`, `r5`, `r6` of `g`, `h = n - g`, `m` and `s` (`Flow` in `Env.lean`).
-/
module

public import Mathri.Special.BetaincInv.Env
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Mathri.Special.BetaincInv

noncomputable def r3 (g h m : ℝ) : ℝ := h ^ 2 - g * h - m
noncomputable def r4 (g h m s : ℝ) : ℝ := g ^ 2 * h - 4 * g * h ^ 2 + g * m + h ^ 3 - 3 * h * m - m * s
noncomputable def r5 (g h m s : ℝ) : ℝ :=
  -g ^ 3 * h + 11 * g ^ 2 * h ^ 2 - g ^ 2 * m - 11 * g * h ^ 3 + 13 * g * h * m + g * m * s + h ^ 4 - 6 * h ^ 2 * m - 4 * h * m * s +
    3 * m ^ 2 - 3 * m * s ^ 2 / 2 + m / 2
noncomputable def r6 (g h m s : ℝ) : ℝ :=
  g ^ 4 * h - 26 * g ^ 3 * h ^ 2 + g ^ 3 * m + 66 * g ^ 2 * h ^ 3 - 38 * g ^ 2 * h * m - g ^ 2 * m * s - 26 * g * h ^ 4 + 71 * g * h ^ 2 * m +
    19 * g * h * m * s - 13 * g * m ^ 2 + 3 * g * m * s ^ 2 / 2 - g * m / 2 + h ^ 5 - 10 * h ^ 3 * m - 10 * h ^ 2 * m * s + 15 * h * m ^ 2 -
    15 * h * m * s ^ 2 / 2 + 5 * h * m / 2 + 10 * m ^ 2 * s - 3 * m * s ^ 3 + 2 * m * s

/-- From a bound of the derivative `C |t|^k` to one of the function that is 0 at 0. -/
theorem int_pow {u u' : ℝ → ℝ} {D C : ℝ} (k : ℕ) (h : ∀ t, |t| ≤ D → HasDerivAt u (u' t) t) (h0 : u 0 = 0)
    (hC : ∀ t, |t| ≤ D → |u' t| ≤ C * |t| ^ k) {t : ℝ} (ht : |t| ≤ D) : |u t| ≤ C / (k + 1) * |t| ^ (k + 1) := by
  -- on the right of 0, for any such function
  have key : ∀ {v v' : ℝ → ℝ}, (∀ t, |t| ≤ D → HasDerivAt v (v' t) t) → v 0 = 0 → (∀ t, |t| ≤ D → |v' t| ≤ C * |t| ^ k) →
      ∀ x, 0 ≤ x → x ≤ D → v x ≤ C / (k + 1) * x ^ (k + 1) := by
    intro v v' hv hv0 hvC x hx hxD
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hd : ∀ y, |y| ≤ D → HasDerivAt (fun y => C / (k + 1) * y ^ (k + 1) - v y) (C * y ^ k - v' y) y := fun y hy => by
      have h1 := (hasDerivAt_pow (k + 1) y).const_mul (C / ((k : ℝ) + 1))
      refine HasDerivAt.congr_deriv (h1.sub (hv y hy)) ?_
      rw [Nat.add_sub_cancel]; push_cast; field_simp
    have hab : ∀ y ∈ Set.Icc 0 D, |y| ≤ D := fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2
    have hm : MonotoneOn (fun y => C / (k + 1) * y ^ (k + 1) - v y) (Set.Icc 0 D) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D) (fun y hy => (hd y (hab y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (hab y (interior_subset hy))).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      have hy' := interior_subset hy
      rw [(hd y (hab y hy')).deriv]
      have := (abs_le.1 (hvC y (hab y hy'))).2
      rw [abs_of_nonneg hy'.1] at this
      linarith only [this]
    have := hm ⟨le_refl 0, hx.trans hxD⟩ ⟨hx, hxD⟩ hx
    simp only [hv0, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero] at this
    linarith only [this]
  have hneg : ∀ t, |t| ≤ D → HasDerivAt (fun t => u (-t)) (-u' (-t)) t := fun t ht => by
    exact ((h (-t) (by rwa [abs_neg])).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
  rcases le_total 0 t with h1 | h1
  · rw [abs_of_nonneg h1] at ht ⊢
    refine abs_le.2 ⟨?_, key h h0 hC t h1 ht⟩
    have := key (v := fun t => -u t) (v' := fun t => -u' t) (fun t ht => (h t ht).neg) (by simp [h0]) (fun t ht => by rw [abs_neg]; exact hC t ht) t h1 ht
    linarith only [this]
  · rw [abs_of_nonpos h1] at ht ⊢
    have h2 : 0 ≤ -t := by linarith only [h1]
    have a := key hneg (by simp [h0]) (fun t ht => by rw [abs_neg]; simpa using hC (-t) (by rwa [abs_neg])) (-t) h2 ht
    have b := key (v := fun t => -u (-t)) (v' := fun t => u' (-t)) (fun t ht => (hneg t ht).neg.congr_deriv (neg_neg _)) (by simp [h0])
      (fun t ht => by simpa using hC (-t) (by rwa [abs_neg])) (-t) h2 ht
    simp only [neg_neg] at a b
    exact abs_le.2 ⟨by linarith only [b], a⟩

variable {f g n m s : ℝ → ℝ} {D : ℝ}

/-- The derivatives of `f`. -/
theorem der2 (F : Flow f g n m s D) {t : ℝ} (ht : |t| ≤ D) : HasDerivAt (fun t => n t - g t) (-m t - g t * (n t - g t)) t := (F.hn t ht).sub (F.hg t ht)

theorem der3 (F : Flow f g n m s D) {t : ℝ} (ht : |t| ≤ D) :
    HasDerivAt (fun t => g t * (n t - g t)) (g t * r3 (g t) (n t - g t) (m t)) t := by
  refine HasDerivAt.congr_deriv ((F.hg t ht).mul (der2 F ht)) ?_
  unfold r3; ring

theorem der4 (F : Flow f g n m s D) {t : ℝ} (ht : |t| ≤ D) :
    HasDerivAt (fun t => g t * r3 (g t) (n t - g t) (m t)) (g t * r4 (g t) (n t - g t) (m t) (s t)) t := by
  have hh := der2 F ht
  refine HasDerivAt.congr_deriv ((F.hg t ht).mul (((hh.pow 2).sub ((F.hg t ht).mul hh)).sub (F.hm t ht))) ?_
  simp only [r3, r4]; push_cast; ring

theorem der5 (F : Flow f g n m s D) {t : ℝ} (ht : |t| ≤ D) :
    HasDerivAt (fun t => g t * r4 (g t) (n t - g t) (m t) (s t)) (g t * r5 (g t) (n t - g t) (m t) (s t)) t := by
  have hh := der2 F ht; have hg := F.hg t ht; have hm := F.hm t ht
  refine HasDerivAt.congr_deriv (hg.mul (((((((hg.pow 2).mul hh).sub ((hg.const_mul 4).mul (hh.pow 2))).add (hg.mul hm)).add (hh.pow 3)).sub
    ((hh.const_mul 3).mul hm)).sub (hm.mul (F.hs t ht)))) ?_
  simp only [r4, r5, Pi.pow_apply]; push_cast; ring

theorem der6 (F : Flow f g n m s D) {t : ℝ} (ht : |t| ≤ D) :
    HasDerivAt (fun t => g t * r5 (g t) (n t - g t) (m t) (s t)) (g t * r6 (g t) (n t - g t) (m t) (s t)) t := by
  have hh := der2 F ht; have hg := F.hg t ht; have hm := F.hm t ht; have hs := F.hs t ht
  have a1 := (((hg.pow 3).neg.mul hh).add (((hg.pow 2).const_mul 11).mul (hh.pow 2))).sub ((hg.pow 2).mul hm)
  have a2 := ((a1.sub ((hg.const_mul 11).mul (hh.pow 3))).add (((hg.const_mul 13).mul hh).mul hm)).add ((hg.mul hm).mul hs)
  have a3 := ((a2.add (hh.pow 4)).sub (((hh.pow 2).const_mul 6).mul hm)).sub (((hh.const_mul 4).mul hm).mul hs)
  have a4 := ((a3.add ((hm.pow 2).const_mul 3)).sub (((hm.const_mul 3).mul (hs.pow 2)).div_const 2)).add (hm.div_const 2)
  refine HasDerivAt.congr_deriv (hg.mul a4) ?_
  simp only [r5, r6, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply]; push_cast; ring

/-- Taylor's formula of `f` at 0, of order 5. -/
theorem taylor (F : Flow f g n m s D) {C : ℝ} (hC : ∀ t, |t| ≤ D → |g t * r6 (g t) (n t - g t) (m t) (s t)| ≤ C) {t : ℝ} (ht : |t| ≤ D) :
    |f t - f 0 - g 0 * (t + (n 0 - g 0) * t ^ 2 / 2 + r3 (g 0) (n 0 - g 0) (m 0) * t ^ 3 / 6 + r4 (g 0) (n 0 - g 0) (m 0) (s 0) * t ^ 4 / 24 +
      r5 (g 0) (n 0 - g 0) (m 0) (s 0) * t ^ 5 / 120)| ≤ C / 720 * |t| ^ 6 := by
  set c2 := g 0 * (n 0 - g 0) with h2
  set c3 := g 0 * r3 (g 0) (n 0 - g 0) (m 0) with h3
  set c4 := g 0 * r4 (g 0) (n 0 - g 0) (m 0) (s 0) with h4
  set c5 := g 0 * r5 (g 0) (n 0 - g 0) (m 0) (s 0) with h5
  have p : ∀ (c : ℝ) (k : ℕ) (x : ℝ), HasDerivAt (fun x => c * x ^ (k + 1)) (c * ((k + 1 : ℕ) * x ^ k)) x := fun c k x => by
    simpa using (hasDerivAt_pow (k + 1) x).const_mul c
  have e5 := fun {t : ℝ} => int_pow (t := t) (C := C) (D := D) 0 (u := fun t => g t * r5 (g t) (n t - g t) (m t) (s t) - c5)
    (fun x hx => (der6 F hx).sub_const _) (by simp [h5]) (fun x hx => by simpa using hC x hx)
  have e4 := fun {t : ℝ} => int_pow (t := t) (D := D) (0 + 1) (u := fun t => g t * r4 (g t) (n t - g t) (m t) (s t) - c4 - c5 * t ^ (0 + 1))
    (fun x hx => (((der5 F hx).sub_const c4).sub (p c5 0 x)).congr_deriv (by push_cast; ring)) (by simp [h4]) (fun x hx => e5 hx)
  have e3 := fun {t : ℝ} => int_pow (t := t) (D := D) (0 + 1 + 1) (u := fun t => g t * r3 (g t) (n t - g t) (m t) - c3 - c4 * t ^ (0 + 1) - c5 / 2 * t ^ (1 + 1))
    (fun x hx => ((((der4 F hx).sub_const c3).sub (p c4 0 x)).sub (p (c5 / 2) 1 x)).congr_deriv (by push_cast; ring)) (by simp [h3]) (fun x hx => e4 hx)
  have e2 := fun {t : ℝ} => int_pow (t := t) (D := D) (0 + 1 + 1 + 1)
    (u := fun t => g t * (n t - g t) - c2 - c3 * t ^ (0 + 1) - c4 / 2 * t ^ (1 + 1) - c5 / 6 * t ^ (2 + 1))
    (fun x hx => (((((der3 F hx).sub_const c2).sub (p c3 0 x)).sub (p (c4 / 2) 1 x)).sub (p (c5 / 6) 2 x)).congr_deriv (by push_cast; ring))
    (by simp [h2]) (fun x hx => e3 hx)
  have e1 := fun {t : ℝ} => int_pow (t := t) (D := D) (0 + 1 + 1 + 1 + 1)
    (u := fun t => g t - g 0 - c2 * t ^ (0 + 1) - c3 / 2 * t ^ (1 + 1) - c4 / 6 * t ^ (2 + 1) - c5 / 24 * t ^ (3 + 1))
    (fun x hx => ((((((F.hg x hx).sub_const (g 0)).sub (p c2 0 x)).sub (p (c3 / 2) 1 x)).sub (p (c4 / 6) 2 x)).sub (p (c5 / 24) 3 x)).congr_deriv
      (by push_cast; ring)) (by simp) (fun x hx => e2 hx)
  have e0 := int_pow (t := t) (D := D) (0 + 1 + 1 + 1 + 1 + 1)
    (u := fun t => f t - f 0 - g 0 * t ^ (0 + 1) - c2 / 2 * t ^ (1 + 1) - c3 / 6 * t ^ (2 + 1) - c4 / 24 * t ^ (3 + 1) - c5 / 120 * t ^ (4 + 1))
    (fun x hx => (((((((F.hf x hx).sub_const (f 0)).sub (p (g 0) 0 x)).sub (p (c2 / 2) 1 x)).sub (p (c3 / 6) 2 x)).sub (p (c4 / 24) 3 x)).sub
      (p (c5 / 120) 4 x)).congr_deriv (by push_cast; ring)) (by simp) (fun x hx => e1 hx) ht
  refine (le_of_eq (congrArg _ ?_)).trans (e0.trans (le_of_eq ?_))
  · simp only [h2, h3, h4, h5]; ring
  · push_cast; ring

/-- The root of `f = v` is within `ε` of a point `d` where `f` is within `G ε` of `v`, `G` below the slope. -/
theorem root (F : Flow f g n m s D) {G ε d v : ℝ} (hG : ∀ t, |t| ≤ D → G ≤ g t) (he : 0 ≤ ε) (hd : |d| + ε ≤ D) (hv : |f d - v| ≤ G * ε) :
    ∃ t, |t| ≤ D ∧ |t - d| ≤ ε ∧ f t = v := by
  have hin : ∀ x ∈ Set.Icc (d - ε) (d + ε), |x| ≤ D := fun x hx => by
    have h1 := abs_le.1 (le_refl |d|)
    exact abs_le.2 ⟨by linarith only [hx.1, h1.1, hd], by linarith only [hx.2, h1.2, hd]⟩
  have hc : ContinuousOn f (Set.Icc (d - ε) (d + ε)) := fun x hx => (F.hf x (hin x hx)).continuousAt.continuousWithinAt
  have hs : ∀ x ∈ Set.Icc (d - ε) (d + ε), ∀ y ∈ Set.Icc (d - ε) (d + ε), x ≤ y → G * (y - x) ≤ f y - f x :=
    (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc
      (fun x hx => (F.hf x (hin x (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(F.hf x (hin x (interior_subset hx))).deriv]; exact hG x (hin x (interior_subset hx)))
  have hm : d ∈ Set.Icc (d - ε) (d + ε) := ⟨by linarith only [he], by linarith only [he]⟩
  have hl : d - ε ∈ Set.Icc (d - ε) (d + ε) := ⟨le_refl _, by linarith only [he]⟩
  have hr : d + ε ∈ Set.Icc (d - ε) (d + ε) := ⟨by linarith only [he], le_refl _⟩
  have a := hs _ hl _ hm hm.1
  have b := hs _ hm _ hr hm.2
  have hv' := abs_le.1 hv
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith only [he]) hc
    (show v ∈ Set.Icc (f (d - ε)) (f (d + ε)) from ⟨by linarith only [a, hv'.2], by linarith only [b, hv'.1]⟩)
  exact ⟨t, hin t ht, abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩, e⟩

end Mathri.Special.BetaincInv
