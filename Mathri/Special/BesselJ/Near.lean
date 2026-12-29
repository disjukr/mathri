/-
The Bessel functions of orders 0 and 1 near a point `c`: from their values at `c`, a polynomial that nearly solves the
differential equation is near them (`near`), by Grönwall's inequality, with its derivative, and the difference from its
value at `c` is small relatively to the distance.
-/
module

public import Mathri.Special.BesselJ.Real
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselJ

open Set

/-- The bound, in one direction. -/
private theorem grow {f f' : ℝ → ℝ × ℝ} {b δ ε : ℝ} (hb : b ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t) (h0 : ‖f 0‖ ≤ δ) (h : ∀ t ∈ Icc 0 b, ‖f' t‖ ≤ 3 * ‖f t‖ + ε) :
    ∀ t ∈ Icc 0 b, ‖f t‖ ≤ 21 * δ + 7 * ε := by
  intro t ht
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := δ) (K := 3) (ε := ε) (a := 0) (b := b)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0
    (fun t ht => h t ⟨ht.1, ht.2.le⟩) t ht
  rw [gronwallBound_of_K_ne_0 (by norm_num)] at g
  refine g.trans ?_
  have e : Real.exp (3 * (t - 0)) ≤ 21 := by
    refine (Real.exp_le_exp.2 (by norm_num; linarith only [ht.2, hb] : 3 * (t - 0) ≤ ((3 : ℕ) : ℝ) * 1)).trans ?_
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have e1 := mul_le_mul_of_nonneg_left e hδ
  have e2 := mul_le_mul_of_nonneg_left e hε
  simp only
  linarith only [e1, e2, hε]

/-- **The approximation.** -/
theorem near {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {c z₀ z₁ : ℝ} (h0 : -1 ≤ z₀) (h0' : z₀ ≤ 0) (h1 : z₁ ≤ 1) (h1' : 0 ≤ z₁)
    (hc : 1 / 2 ≤ c + z₀) {p p' p'' : ℝ → ℝ} (hp : ∀ z, HasDerivAt p (p' z) z) (hp' : ∀ z, HasDerivAt p' (p'' z) z)
    {δ ε : ℝ} (hε : 0 ≤ ε) (hr : ∀ z ∈ Icc z₀ z₁, |(c + z) * p'' z + p' z + (c + z) * p z| ≤ ε)
    (d0 : |f₀ c - p 0| ≤ δ) (d1 : |f₁ c + p' 0| ≤ δ) : ∀ z ∈ Icc z₀ z₁,
      |f₀ (c + z) - f₀ c - (p z - p 0)| ≤ |z| * (21 * δ + 14 * ε) ∧
      |f₁ (c + z) - f₁ c + (p' z - p' 0)| ≤ |z| * (63 * δ + 44 * ε) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans d0
  -- the differences and their derivatives
  let e₀ : ℝ → ℝ := fun z => f₀ (c + z) - p z
  let e₁ : ℝ → ℝ := fun z => f₁ (c + z) + p' z
  let R : ℝ → ℝ := fun z => ((c + z) * p'' z + p' z + (c + z) * p z) / (c + z)
  have pos : ∀ z ∈ Icc z₀ z₁, 1 / 2 ≤ c + z := fun z hz => by linarith only [hc, hz.1]
  have D0 : ∀ z ∈ Icc z₀ z₁, HasDerivAt e₀ (-e₁ z) z := fun z hz => by
    have hx : 0 < c + z := by linarith only [pos z hz]
    refine (((hs.d0 (c + z) hx).comp_const_add c z).sub (hp z)).congr_deriv ?_
    simp only [e₁]; ring
  have D1 : ∀ z ∈ Icc z₀ z₁, HasDerivAt e₁ (e₀ z - e₁ z / (c + z) + R z) z := fun z hz => by
    have hx : 0 < c + z := by linarith only [pos z hz]
    refine (((hs.d1 (c + z) hx).comp_const_add c z).add (hp' z)).congr_deriv ?_
    simp only [e₀, e₁, R]; field_simp; ring
  have hR : ∀ z ∈ Icc z₀ z₁, |R z| ≤ 2 * ε := fun z hz => by
    have hx := pos z hz
    rw [abs_div, abs_of_pos (by linarith only [hx] : 0 < c + z), div_le_iff₀ (by linarith only [hx])]
    have := mul_le_mul_of_nonneg_left hx (by linarith only [hε] : 0 ≤ 2 * ε)
    linarith only [this, hr z hz]
  have hE1 : ∀ z ∈ Icc z₀ z₁, |e₀ z - e₁ z / (c + z) + R z| ≤ 3 * max |e₀ z| |e₁ z| + 2 * ε := fun z hz => by
    have hx := pos z hz
    have k : |e₁ z / (c + z)| ≤ 2 * |e₁ z| := by
      rw [abs_div, abs_of_pos (by linarith only [hx] : 0 < c + z), div_le_iff₀ (by linarith only [hx])]
      have := mul_le_mul_of_nonneg_left hx (abs_nonneg (e₁ z))
      linarith only [this]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (hR z hz)).trans ?_)
    linarith only [k, le_max_left |e₀ z| |e₁ z|, le_max_right |e₀ z| |e₁ z|]
  have nrm : ∀ a b : ℝ, ‖((a, b) : ℝ × ℝ)‖ = max |a| |b| := fun a b => by rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  have hE : ∀ z ∈ Icc z₀ z₁, ‖((-e₁ z, e₀ z - e₁ z / (c + z) + R z) : ℝ × ℝ)‖ ≤ 3 * ‖((e₀ z, e₁ z) : ℝ × ℝ)‖ + 2 * ε := fun z hz => by
    rw [nrm, nrm, abs_neg]
    refine max_le ?_ (hE1 z hz)
    have := le_max_right |e₀ z| |e₁ z|
    linarith only [this, hε, abs_nonneg (e₁ z)]
  have i0 : ‖((e₀ 0, e₁ 0) : ℝ × ℝ)‖ ≤ δ := by
    rw [nrm]; simp only [e₀, e₁, add_zero]; exact max_le d0 d1
  have B : ∀ z ∈ Icc z₀ z₁, ‖((e₀ z, e₁ z) : ℝ × ℝ)‖ ≤ 21 * δ + 14 * ε := by
    intro z hz
    rcases le_total 0 z with h | h
    · have := grow (f := fun z => (e₀ z, e₁ z)) (f' := fun z => (-e₁ z, e₀ z - e₁ z / (c + z) + R z)) h1
        (by linarith only [hε] : 0 ≤ 2 * ε) hδ
        (fun t ht => (D0 t ⟨h0'.trans ht.1, ht.2⟩).prodMk (D1 t ⟨h0'.trans ht.1, ht.2⟩)) i0
        (fun t ht => hE t ⟨h0'.trans ht.1, ht.2⟩) z ⟨h, hz.2⟩
      linarith only [this]
    · have m : ∀ t ∈ Icc 0 (-z₀), -t ∈ Icc z₀ z₁ := fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1, h1']⟩
      have := grow (f := fun t => (e₀ (-t), e₁ (-t))) (f' := fun t => (e₁ (-t), -(e₀ (-t) - e₁ (-t) / (c + -t) + R (-t))))
        (by linarith only [h0] : -z₀ ≤ 1) (by linarith only [hε] : 0 ≤ 2 * ε) hδ
        (fun t ht => by
          have k0 := (D0 _ (m t ht)).comp t (hasDerivAt_neg t)
          have k1 := (D1 _ (m t ht)).comp t (hasDerivAt_neg t)
          exact (k0.congr_deriv (by ring)).prodMk (k1.congr_deriv (by ring)))
        (by simpa using i0)
        (fun t ht => by
          have := hE _ (m t ht)
          rw [nrm, abs_neg] at this
          rw [nrm, abs_neg]; exact this) (-z) ⟨by linarith only [h], by linarith only [hz.1]⟩
      simp only [neg_neg] at this
      linarith only [this]
  have mv : ∀ (e e' : ℝ → ℝ) (C : ℝ), (∀ z ∈ Icc z₀ z₁, HasDerivAt e (e' z) z) → (∀ z ∈ Icc z₀ z₁, |e' z| ≤ C) →
      ∀ z ∈ Icc z₀ z₁, |e z - e 0| ≤ |z| * C := fun e e' C hd hb z hz => by
    have := (convex_Icc z₀ z₁).norm_image_sub_le_of_norm_hasDerivWithin_le (f := e) (f' := e') (C := C) (x := 0) (y := z)
      (fun z hz => (hd z hz).hasDerivWithinAt) (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz) ⟨h0', h1'⟩ hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this; linarith only [this]
  intro z hz
  constructor
  · have := mv e₀ (fun z => -e₁ z) _ D0 (fun z hz => by
      have := B z hz; rw [nrm] at this; rw [abs_neg]; exact (le_max_right _ _).trans this) z hz
    simp only [e₀, add_zero] at this
    rwa [show f₀ (c + z) - f₀ c - (p z - p 0) = f₀ (c + z) - p z - (f₀ c - p 0) by ring]
  · have := mv e₁ (fun z => e₀ z - e₁ z / (c + z) + R z) (63 * δ + 44 * ε) D1 (fun z hz => by
      have h := B z hz; rw [nrm] at h; linarith only [hE1 z hz, h]) z hz
    simp only [e₁, add_zero] at this
    rwa [show f₁ (c + z) - f₁ c + (p' z - p' 0) = f₁ (c + z) + p' z - (f₁ c + p' 0) by ring]

end Mathri.Special.BesselJ
