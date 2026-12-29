/-
Bessel's equation in the transition region, in `S = (x² - n²)·q²`, `q = n^(-2/3)`, `z = 1 + q·S = x²/n²`: for a solution `Z` of
order `n`, `Φ = Z/√q` and `V = q·(x·Z')/√q` have

    Φ' = V/(2z),    V' = -S·Φ/(2z)

(`tr_has`). The error of an approximation is bounded from the right to the left by `μ²·E² + V²` (`gron`), which grows at most at
the rate `|μ² - S|/(2μz)`.
-/
module

public import Mathri.Special.BesselN.Rec
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ

/-- `x` of `S`. -/
noncomputable def xT (n : ℕ) (q S : ℝ) : ℝ := n * √(1 + q * S)

/-- `Z/√q`. -/
noncomputable def fT (f₀ f₁ : ℝ → ℝ) (n : ℕ) (q S : ℝ) : ℝ := sN f₀ f₁ n (xT n q S) / √q

/-- `q·x·Z'/√q`. -/
noncomputable def vT (f₀ f₁ : ℝ → ℝ) (n : ℕ) (q S : ℝ) : ℝ := q * dN f₀ f₁ n (xT n q S) / √q

theorem xT_pos {n : ℕ} {q S : ℝ} (hn : 1 ≤ n) (hz : 0 < 1 + q * S) : 0 < xT n q S :=
  mul_pos (by exact_mod_cast hn) (Real.sqrt_pos.2 hz)

theorem xT_sq {n : ℕ} {q S : ℝ} (hz : 0 < 1 + q * S) : xT n q S ^ 2 = (n : ℝ) ^ 2 * (1 + q * S) := by
  rw [xT, mul_pow, Real.sq_sqrt hz.le]

theorem xT_has {n : ℕ} {q S : ℝ} (hz : 0 < 1 + q * S) :
    HasDerivAt (xT n q) (xT n q S * q / (2 * (1 + q * S))) S := by
  have a : HasDerivAt (fun S : ℝ => 1 + q * S) q S := by simpa using ((hasDerivAt_id S).const_mul q).const_add 1
  refine ((a.sqrt hz.ne').const_mul (n : ℝ)).congr_deriv ?_
  have s := (Real.sqrt_pos.2 hz).ne'
  have s2 := Real.sq_sqrt hz.le
  rw [xT]
  generalize √(1 + q * S) = r at *
  rw [← s2]; field_simp

theorem tr_has {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) {n : ℕ} {q S : ℝ} (hn : 1 ≤ n) (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1)
    (hz : 0 < 1 + q * S) :
    HasDerivAt (fT f₀ f₁ n q) (vT f₀ f₁ n q S / (2 * (1 + q * S))) S ∧
      HasDerivAt (vT f₀ f₁ n q) (-(S * fT f₀ f₁ n q S) / (2 * (1 + q * S))) S := by
  have x0 := xT_pos hn hz
  have x2 := xT_sq (n := n) hz
  have hx := xT_has (n := n) hz
  have q0 := (Real.sqrt_pos.2 hq).ne'
  refine ⟨(((sN_has h x0 n).comp S hx).div_const √q).congr_deriv ?_,
    ((((dN_has h x0 n).comp S hx).const_mul q).div_const √q).congr_deriv ?_⟩
  · rw [vT]; field_simp
  · rw [fT, x2]
    have e : q ^ 2 * ((n : ℝ) ^ 2 - (n : ℝ) ^ 2 * (1 + q * S)) = -S := by linear_combination -S * h3
    have x1 := x0.ne'
    have z1 := hz.ne'
    generalize sN f₀ f₁ n (xT n q S) = F at *
    generalize xT n q S = x at *
    generalize 1 + q * S = z at *
    generalize √q = s at *
    field_simp
    linear_combination F * e

/-! ## Growth of the error -/

/-- With `H = μ²·E² + V²`, `H + c ≤ e^(k(h-S))·(H(h) + c)`, `c = ρ²/(η·k)`, `k = κ + η`. -/
theorem gron {l h μ κ η ρ : ℝ} {E V r z : ℝ → ℝ} (hκ : 0 ≤ κ) (hη : 0 < η)
    (hE : ∀ S, l ≤ S → S ≤ h → HasDerivAt E (V S / (2 * z S)) S)
    (hV : ∀ S, l ≤ S → S ≤ h → HasDerivAt V (-(S * E S) / (2 * z S) + r S) S)
    (hz : ∀ S, l ≤ S → S ≤ h → 0 < z S) (hr : ∀ S, l ≤ S → S ≤ h → |r S| ≤ ρ)
    (hk : ∀ S, l ≤ S → S ≤ h → |μ ^ 2 - S| ≤ κ * (2 * μ * z S)) {S : ℝ} (h1 : l ≤ S) (h2 : S ≤ h) :
    (μ * E S) ^ 2 + V S ^ 2 + ρ ^ 2 / (η * (κ + η)) ≤
      Real.exp ((κ + η) * (h - S)) * ((μ * E h) ^ 2 + V h ^ 2 + ρ ^ 2 / (η * (κ + η))) := by
  set k := κ + η with hkd
  have k0 : 0 < k := by positivity
  set c := ρ ^ 2 / (η * k) with hc
  have d : ∀ t, l ≤ t → t ≤ h → HasDerivAt (fun t => Real.exp (k * t) * ((μ * E t) ^ 2 + V t ^ 2 + c))
      (Real.exp (k * t) * (k * ((μ * E t) ^ 2 + V t ^ 2 + c) + (E t * V t * (μ ^ 2 - t) / z t + 2 * V t * r t))) t := fun t a b => by
    have e1 : HasDerivAt (fun t : ℝ => Real.exp (k * t)) (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).exp
    have z0 := (hz t a b).ne'
    refine (e1.mul (((((hE t a b).const_mul μ).pow 2).add ((hV t a b).pow 2)).add_const c)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    push_cast; field_simp; ring
  have m : MonotoneOn (fun t => Real.exp (k * t) * ((μ * E t) ^ 2 + V t ^ 2 + c)) (Set.Icc l h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (d t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · have ht := interior_subset ht
      exact (d t ht.1 ht.2).differentiableAt.differentiableWithinAt
    · have ht := interior_subset ht
      rw [(d t ht.1 ht.2).deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have z0 := hz t ht.1 ht.2
      have a := hk t ht.1 ht.2
      have b := hr t ht.1 ht.2
      generalize E t = e at *
      generalize V t = v at *
      generalize z t = z at *
      generalize r t = r at *
      have t1 : |e * v * (μ ^ 2 - t) / z| ≤ κ * ((μ * e) ^ 2 + v ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos z0, div_le_iff₀ z0]
        have p : 2 * μ * |e * v| ≤ (μ * e) ^ 2 + v ^ 2 := by
          have := sq_nonneg (μ * |e| - |v|)
          rw [abs_mul, ← sq_abs v, mul_pow, ← sq_abs e]; linarith only [this]
        have q := mul_le_mul_of_nonneg_left a (abs_nonneg (e * v))
        have s := mul_le_mul_of_nonneg_left p (mul_nonneg hκ z0.le)
        linarith only [q, s]
      have t2 : |2 * v * r| ≤ η * v ^ 2 + ρ ^ 2 / η := by
        have r2 : r ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
        have : |2 * v * r| ≤ η * v ^ 2 + r ^ 2 / η := by
          have s := div_nonneg (sq_nonneg (η * |v| - |r|)) hη.le
          have : (η * |v| - |r|) ^ 2 / η = η * v ^ 2 + r ^ 2 / η - |2 * v * r| := by
            rw [abs_mul, abs_mul, abs_two, ← sq_abs v, ← sq_abs r]; field_simp; ring
          linarith only [s, this]
        exact this.trans (by gcongr)
      have ec : k * c = ρ ^ 2 / η := by rw [hc]; field_simp
      have e0 : 0 ≤ η * (μ * e) ^ 2 := by positivity
      have ek : k * ((μ * e) ^ 2 + v ^ 2 + c) = κ * ((μ * e) ^ 2 + v ^ 2) + η * (μ * e) ^ 2 + η * v ^ 2 + ρ ^ 2 / η := by
        rw [mul_add, ec, hkd]; ring
      rw [ek]
      linarith only [(abs_le.1 t1).1, (abs_le.1 t2).1, e0]
  have g := m ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩ h2
  have ex : Real.exp (k * h) = Real.exp (k * S) * Real.exp (k * (h - S)) := by rw [← Real.exp_add]; congr 1; ring
  simp only [ex, mul_assoc] at g
  exact le_of_mul_le_mul_left g (Real.exp_pos _)

theorem exp_ub {x : ℝ} (hx : x < 32) : Real.exp x ≤ (1 / (1 - x / 32)) ^ 32 := by
  have a : 0 < 1 - x / 32 := by linarith only [hx]
  have b := Real.add_one_le_exp (-(x / 32))
  have c : Real.exp (x / 32) ≤ 1 / (1 - x / 32) := by
    rw [le_div_iff₀ a]
    have := mul_le_mul_of_nonneg_left (show 1 - x / 32 ≤ Real.exp (-(x / 32)) by linarith only [b]) (Real.exp_pos (x / 32)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have := pow_le_pow_left₀ (Real.exp_pos _).le c 32
  rwa [← Real.exp_nat_mul, show ((32 : ℕ) : ℝ) * (x / 32) = x by push_cast; ring] at this

end Mathri.Special.BesselN
