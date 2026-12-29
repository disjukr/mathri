/-
`σ·Ei(σt)·e^(-σt)`, `σ = ±1`, at `t = a` from its value at `t = 1/u`, `u ≈ 1/a`: the correction of the first order, from
the differential equation (`phi_shift`).
-/
module

public import Mathri.Special.Expint.F64.Real
public import Mathri.Special.Real.CompFast

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.Special.ExpintE1 Mathri.Special.F64.LogRow Mathri.Poly

/-- `σ·Ei(σt)·e^(-σt)`. -/
noncomputable def phi (σ : ℤ) (t : ℝ) : ℝ := σ * expintR (σ * t) * Real.exp (-(σ * t))

theorem phi_hR (σ : ℤ) {w : ℝ} (hw : w ≠ 0) : phi σ (1 / w) = w * hR σ w := by
  unfold phi hR; field_simp

/-- `φ' = σ/t - σφ`. -/
theorem hasDerivAt_phi {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi σ) (σ * (1 / t) - σ * phi σ t) t := by
  rcases hσ with rfl | rfl
  · have h := (hasDerivAt_expintR ht).mul ((hasDerivAt_neg t).exp)
    have e : phi 1 = fun t => expintR t * Real.exp (-t) := by funext s; unfold phi; push_cast; rw [one_mul, one_mul]
    rw [e]
    refine h.congr_deriv ?_
    have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    push_cast
    rw [div_mul_eq_mul_div, this]; ring
  · have h := (hasDerivAt_e1 ht).mul (Real.hasDerivAt_exp t)
    have e : ∀ s : ℝ, 0 < s → phi (-1) s = expintE1R s * Real.exp s := fun s hs => by
      unfold phi; push_cast; rw [neg_one_mul s, expintR_neg hs, neg_neg]; ring
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hs
      exact e s hs
    · rw [e t ht]
      have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      push_cast
      rw [show -(Real.exp (-t) / t) * Real.exp t = -(Real.exp (-t) * Real.exp t) / t by ring, this]; ring

/-- A function changes by at most `C·|y - x|`. -/
private theorem lip {f f' : ℝ → ℝ} {C x y : ℝ} (h : ∀ t ∈ Set.uIcc x y, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.uIcc x y, |f' t| ≤ C) : |f y - f x| ≤ C * |y - x| := by
  have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

/-- **The shift**, with `e = 1 - a·u`. -/
theorem phi_shift {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X a u : ℝ} (hX : X ≤ 1 / 3) (hb : ∀ w, 0 < w → w ≤ X → |hR σ w| ≤ 2)
    (ha : 0 < a) (hu : 0 < u) (ha1 : 1 / a ≤ X) (hu1 : u ≤ X) :
    |phi σ a - (u * hR σ u + σ * (1 - a * u) * (hR σ u - 1))| ≤ 2 * ((1 - a * u) / u) ^ 2 := by
  have hX0 : 0 < X := lt_of_lt_of_le hu hu1
  have hσ1 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set c := 1 / u with hc
  have c0 : 0 < c := by positivity
  have hcu : phi σ c = u * hR σ u := phi_hR σ hu.ne'
  have low : ∀ t ∈ Set.uIcc c a, 1 / X ≤ t := by
    intro t ht
    refine le_trans (le_min ?_ ?_) ht.1
    · exact one_div_le_one_div_of_le hu hu1
    · rwa [div_le_iff₀ hX0, ← div_le_iff₀' ha]
  have pos : ∀ t ∈ Set.uIcc c a, 0 < t := fun t ht => lt_of_lt_of_le (by positivity) (low t ht)
  have inv : ∀ t ∈ Set.uIcc c a, 1 / t ≤ 1 / 3 := fun t ht => by
    have h := low t ht
    have h3 : 3 ≤ 1 / X := by rw [le_div_iff₀ hX0]; linarith only [hX]
    exact one_div_le_one_div_of_le (by norm_num) (h3.trans h)
  have sm : ∀ t ∈ Set.uIcc c a, |phi σ t| ≤ 2 / 3 := fun t ht => by
    have p := pos t ht
    have h1 : 1 / t ≤ X := by
      have := low t ht; rw [div_le_iff₀ hX0] at this; rw [div_le_iff₀ p]; linarith only [this]
    have := phi_hR σ (w := 1 / t) (by positivity)
    rw [one_div_one_div] at this
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < 1 / t)]
    have h2 := hb (1 / t) (by positivity) h1
    calc 1 / t * |hR σ (1 / t)| ≤ 1 / 3 * 2 := mul_le_mul (inv t ht) h2 (abs_nonneg _) (by norm_num)
      _ = 2 / 3 := by norm_num
  have sub : ∀ t ∈ Set.uIcc c a, Set.uIcc c t ⊆ Set.uIcc c a := fun t ht => Set.uIcc_subset_uIcc_left ht
  have dl : ∀ t ∈ Set.uIcc c a, |t - c| ≤ |a - c| := fun t ht => Set.abs_sub_left_of_mem_uIcc ht
  -- the derivative changes by at most `2·|a - c|`
  have d2 : ∀ t ∈ Set.uIcc c a, |(σ * (1 / t) - σ * phi σ t) - (σ * (1 / c) - σ * phi σ c)| ≤ 2 * |a - c| := by
    intro t ht
    have p := pos t ht
    have l1 : |phi σ t - phi σ c| ≤ 1 * |t - c| := lip (fun s hs => hasDerivAt_phi hσ (pos s (sub t ht hs))) fun s hs => by
      have m := sub t ht hs
      have q := pos s m
      rw [← mul_sub, abs_mul, hσ1, one_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity : 0 < 1 / s)]
      linarith only [inv s m, sm s m]
    have l2 : |1 / t - 1 / c| ≤ 1 / 9 * |t - c| := by
      rw [show 1 / t - 1 / c = 1 / t * (1 / c) * (c - t) by field_simp, abs_mul, abs_sub_comm c t,
        abs_of_pos (by positivity : 0 < 1 / t * (1 / c))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (mul_le_mul (inv t ht) (inv c Set.left_mem_uIcc) (by positivity) (by norm_num)).trans (by norm_num)
    rw [show (σ * (1 / t) - σ * phi σ t) - (σ * (1 / c) - σ * phi σ c) = σ * ((1 / t - 1 / c) - (phi σ t - phi σ c)) by ring,
      abs_mul, hσ1, one_mul]
    have := abs_sub (1 / t - 1 / c) (phi σ t - phi σ c)
    linarith only [this, l1, l2, dl t ht, abs_nonneg (t - c)]
  have key := lip (f := fun t => phi σ t - (t - c) * (σ * (1 / c) - σ * phi σ c))
    (f' := fun t => (σ * (1 / t) - σ * phi σ t) - (σ * (1 / c) - σ * phi σ c)) (x := c) (y := a) (fun t ht => by
      exact ((hasDerivAt_phi hσ (pos t ht)).sub (((hasDerivAt_id t).sub_const c).mul_const _)).congr_deriv (by ring)) d2
  have eac : a - c = -((1 - a * u) / u) := by rw [hc]; field_simp; ring
  rw [sub_self, zero_mul, sub_zero, mul_assoc, ← sq, sq_abs, eac, neg_sq, hcu, show 1 / c = u by rw [hc, one_div_one_div]] at key
  refine le_of_eq_of_le ?_ key
  congr 1; field_simp; ring

/-- The bound of `hR` from its polynomial. -/
theorem hR_bnd {σ : ℤ} {P : ℕ} {p : List ℤ} {X e : ℚ} (h : LogFn (hR σ) ⟨0, P, p, X, e⟩) {s n E : ℕ} (hs : supP s n p E = true)
    (hX : X ≤ (2 * n : ℕ) / 2 ^ s) (hE : (E : ℚ) / 2 ^ P + e ≤ 2) {w : ℝ} (h0 : 0 < w) (h1 : w ≤ X) : |hR σ w| ≤ 2 := by
  have hX' : (X : ℝ) ≤ (2 * n : ℕ) / 2 ^ s := by
    have := (Rat.cast_le (K := ℝ)).2 hX; push_cast at this ⊢; exact this
  have k := h w h0 h1
  dsimp only at k
  rw [Int.cast_zero, zero_mul, sub_zero] at k
  have b := supP_spec hs h0 (h1.trans hX')
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have c := abs_le_of_sub_le k
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)] at c
  have := div_le_div_of_nonneg_right b (by positivity : (0 : ℝ) ≤ 2 ^ P)
  linarith only [c, this, hE']
where
  abs_le_of_sub_le {x y d : ℝ} (h : |x - y| ≤ d) : |x| ≤ |y| + d := by
    have := abs_add_le (x - y) y; rw [sub_add_cancel] at this; linarith only [this, h]

end Mathri.Special.Expint.F64
