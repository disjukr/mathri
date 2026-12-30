/-
The error of the form near `x = n` in the variable `t = θσ`, `θ³ = 2n²`: for a solution `y` of Bessel's equation, `d = x·y'`, and
`Q'' = -tQ + e`, `tE = C·y/√S - (A·Q + B·Q'/θ²)` and `tV`, near its derivative, satisfy `tE' = tV + r₀` and `tV' = -v·tE + r` with `v` near `t`
(`err_ode`). `run` carries a bound of `(μ·tE)² + tV²` through an interval.
-/
module

public import Mathri.Special.BesselN.TransRes
public import Mathri.Special.BesselN.LangPol
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv)

/-- The polynomials of the form. -/
structure TPol where
  P : ℕ
  k : List ℤ
  h : List ℤ
  A : List (List ℤ)
  B : List (List ℤ)

variable (T : TPol) (n θ C : ℝ) (y d Q Q₁ : ℝ → ℝ)

/-- `x` of `σ`. -/
noncomputable def TPol.x (σ : ℝ) : ℝ := xL n (zf T.P (0 :: T.k) σ)

noncomputable def TPol.S (σ : ℝ) : ℝ := sL (zf T.P (0 :: T.k) σ) (zf T.P (deriv (0 :: T.k)) σ)

noncomputable def TPol.L (σ : ℝ) : ℝ := lL (zf T.P (0 :: T.k) σ) (zf T.P (deriv (0 :: T.k)) σ) (zf T.P (deriv (deriv (0 :: T.k))) σ)

/-- The form. -/
noncomputable def TPol.f (t : ℝ) : ℝ := tf T.P T.A (512 / θ ^ 3) (t / θ) * Q t + tf T.P T.B (512 / θ ^ 3) (t / θ) * Q₁ t / θ ^ 2

/-- Its derivative over `θ`. -/
noncomputable def TPol.f₁ (t : ℝ) : ℝ :=
  (tf₁ T.P T.A (512 / θ ^ 3) (t / θ) - t / θ * tf T.P T.B (512 / θ ^ 3) (t / θ)) * Q t / θ +
    (tf T.P T.A (512 / θ ^ 3) (t / θ) + tf₁ T.P T.B (512 / θ ^ 3) (t / θ) / θ ^ 3) * Q₁ t

noncomputable def TPol.E (t : ℝ) : ℝ := C * (y (T.x n (t / θ)) / √(T.S (t / θ))) - T.f θ Q Q₁ t

noncomputable def TPol.V (t : ℝ) : ℝ :=
  C / θ * (√(T.S (t / θ)) * d (T.x n (t / θ)) - T.L (t / θ) / 2 * (y (T.x n (t / θ)) / √(T.S (t / θ)))) - T.f₁ θ Q Q₁ t

variable {T n θ C y d Q Q₁}

theorem err_ode {ε δ ρ₁ ρ₂ e t : ℝ} (hn : 0 < n) (hθ : 0 < θ) (h3 : θ ^ 3 = 2 * n ^ 2)
    (hz : ZOK T.P T.k ε δ (zf T.P T.h (ta (t / θ))) (t / θ))
    (hy : HasDerivAt y (d (T.x n (t / θ)) / T.x n (t / θ)) (T.x n (t / θ)))
    (hd : HasDerivAt d ((n ^ 2 - T.x n (t / θ) ^ 2) * y (T.x n (t / θ)) / T.x n (t / θ)) (T.x n (t / θ)))
    (q1 : HasDerivAt Q (Q₁ t) t) (q2 : HasDerivAt Q₁ (-t * Q t + e) t)
    (r1 : |tf₂ T.P T.A (512 / θ ^ 3) (t / θ) - tf T.P T.B (512 / θ ^ 3) (t / θ) - 2 * (t / θ) * tf₁ T.P T.B (512 / θ ^ 3) (t / θ) -
      zf T.P T.h (ta (t / θ)) * tf T.P T.A (512 / θ ^ 3) (t / θ)| ≤ ρ₁)
    (r2 : |2 * tf₁ T.P T.A (512 / θ ^ 3) (t / θ) + (tf₂ T.P T.B (512 / θ ^ 3) (t / θ) -
      zf T.P T.h (ta (t / θ)) * tf T.P T.B (512 / θ ^ 3) (t / θ)) * (512 / θ ^ 3 / 512)| ≤ ρ₂) :
    ∃ v r₀ r : ℝ, HasDerivAt (T.E n θ C y Q Q₁) (T.V n θ C y d Q Q₁ t + r₀) t ∧ HasDerivAt (T.V n θ C y d Q Q₁) (-(v * T.E n θ C y Q Q₁ t) + r) t ∧
      |v - t| ≤ ε * |t| + (|zf T.P T.h (ta (t / θ))| + δ) / θ ^ 2 ∧ |r₀| ≤ |tf T.P T.B (512 / θ ^ 3) (t / θ)| * |e| / θ ^ 2 ∧
      |r| ≤ (ε * |t| + δ / θ ^ 2) * |T.f θ Q Q₁ t| + ρ₁ * |Q t| / θ ^ 2 + ρ₂ * |Q₁ t| / θ +
        |tf T.P T.A (512 / θ ^ 3) (t / θ) + tf₁ T.P T.B (512 / θ ^ 3) (t / θ) / θ ^ 3| * |e| := by
  have ht : θ * (t / θ) = t := by field_simp
  have hs : HasDerivAt (fun t : ℝ => t / θ) (1 / θ) t := (hasDerivAt_id t).div_const θ
  obtain ⟨l1, l2⟩ := lang_has hz.z hz.z₁ (zf_has T.P (0 :: T.k) (t / θ)) (zf_has T.P (deriv (0 :: T.k)) (t / θ))
    (zf_has T.P (deriv (deriv (0 :: T.k))) (t / θ)) hn hy hd
  obtain ⟨a1, a2⟩ := airy_form (ψ := zf T.P T.h (ta (t / θ))) hθ (P := Q) (P₁ := Q₁) (e := e) (by rw [ht]; exact q1) (by rw [ht]; exact q2)
    (tf_has T.P T.A (512 / θ ^ 3) (t / θ)) (tf₁_has T.P T.A (512 / θ ^ 3) (t / θ)) (tf_has T.P T.B (512 / θ ^ 3) (t / θ))
    (tf₁_has T.P T.B (512 / θ ^ 3) (t / θ))
  have b1 := ((l1.const_mul C).sub a1).comp t hs
  have b2 := (((l2.const_mul C).sub a2).comp t hs).div_const θ
  have eE : ∀ t, C * (y (T.x n (t / θ)) / √(T.S (t / θ))) - (tf T.P T.A (512 / θ ^ 3) (t / θ) * Q (θ * (t / θ)) +
      tf T.P T.B (512 / θ ^ 3) (t / θ) * Q₁ (θ * (t / θ)) / θ ^ 2) = T.E n θ C y Q Q₁ t := fun t => by
    rw [TPol.E, TPol.f, show θ * (t / θ) = t by field_simp]
  have eV : ∀ t, (C * vL (y (T.x n (t / θ))) (d (T.x n (t / θ))) (zf T.P (0 :: T.k) (t / θ)) (zf T.P (deriv (0 :: T.k)) (t / θ))
      (zf T.P (deriv (deriv (0 :: T.k))) (t / θ)) - ((tf₁ T.P T.A (512 / θ ^ 3) (t / θ) - t / θ * tf T.P T.B (512 / θ ^ 3) (t / θ)) * Q (θ * (t / θ)) +
      θ * (tf T.P T.A (512 / θ ^ 3) (t / θ) + tf₁ T.P T.B (512 / θ ^ 3) (t / θ) / θ ^ 3) * Q₁ (θ * (t / θ)))) / θ = T.V n θ C y d Q Q₁ t := fun t => by
    rw [TPol.V, TPol.f₁, vL, show θ * (t / θ) = t by field_simp, TPol.S, TPol.L]; field_simp
  have c1 := b1.congr_of_eventuallyEq (f₁ := T.E n θ C y Q Q₁) (.of_forall fun t => (eE t).symm)
  have c2 := b2.congr_of_eventuallyEq (f₁ := T.V n θ C y d Q Q₁) (.of_forall fun t => (eV t).symm)
  have e0 := eE t
  have e1 := eV t
  have hf : tf T.P T.A (512 / θ ^ 3) (t / θ) * Q t + tf T.P T.B (512 / θ ^ 3) (t / θ) * Q₁ t / θ ^ 2 = T.f θ Q Q₁ t := rfl
  have z1 := hz.eq
  have z2 := hz.ps
  rw [ht] at c1 c2 e0 e1
  change |T.S (t / θ) ^ 2 * _ - _| ≤ _ at z1
  set w := T.S (t / θ) ^ 2 * (2 * zf T.P (0 :: T.k) (t / θ) / (1 - zf T.P (0 :: T.k) (t / θ))) with hw
  set p := psL (zf T.P (0 :: T.k) (t / θ)) (zf T.P (deriv (0 :: T.k)) (t / θ)) (zf T.P (deriv (deriv (0 :: T.k))) (t / θ))
    (zf T.P (deriv (deriv (deriv (0 :: T.k)))) (t / θ)) with hp
  have hw' : n ^ 2 * sL (zf T.P (0 :: T.k) (t / θ)) (zf T.P (deriv (0 :: T.k)) (t / θ)) ^ 2 *
      (2 * zf T.P (0 :: T.k) (t / θ) / (1 - zf T.P (0 :: T.k) (t / θ))) = n ^ 2 * w := by rw [hw, TPol.S]; ring
  rw [hw'] at c2
  clear hw' l1 l2 a1 a2 b1 b2 hs hy hd q1 q2 eE eV
  have t0 : (0 : ℝ) < θ ^ 2 := by positivity
  have g1 : |n ^ 2 * (w - 2 * (t / θ)) / θ ^ 2| ≤ ε * |t| := by
    rw [abs_div, abs_mul, abs_of_pos t0, abs_of_pos (by positivity : 0 < n ^ 2), div_le_iff₀ t0]
    refine (mul_le_mul_of_nonneg_left z1 (by positivity)).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hθ]
    field_simp
    linear_combination -(ε * |t|) * h3
  have g2 : n ^ 2 * (2 * (t / θ)) = θ ^ 2 * t := by field_simp; linear_combination -t * h3
  refine ⟨(n ^ 2 * w - p) / θ ^ 2, -(tf T.P T.B (512 / θ ^ 3) (t / θ) * e / θ ^ 2),
    (-(n ^ 2 * (w - 2 * (t / θ)) / θ ^ 2) + (p - zf T.P T.h (ta (t / θ))) / θ ^ 2) * T.f θ Q Q₁ t -
      (tf₂ T.P T.A (512 / θ ^ 3) (t / θ) - tf T.P T.B (512 / θ ^ 3) (t / θ) - 2 * (t / θ) * tf₁ T.P T.B (512 / θ ^ 3) (t / θ) -
        zf T.P T.h (ta (t / θ)) * tf T.P T.A (512 / θ ^ 3) (t / θ)) * Q t / θ ^ 2 -
      (2 * tf₁ T.P T.A (512 / θ ^ 3) (t / θ) + (tf₂ T.P T.B (512 / θ ^ 3) (t / θ) -
        zf T.P T.h (ta (t / θ)) * tf T.P T.B (512 / θ ^ 3) (t / θ)) * (512 / θ ^ 3 / 512)) * Q₁ t / θ -
      (tf T.P T.A (512 / θ ^ 3) (t / θ) + tf₁ T.P T.B (512 / θ ^ 3) (t / θ) / θ ^ 3) * e, c1.congr_deriv ?_, c2.congr_deriv ?_, ?_, ?_, ?_⟩
  · rw [← e1, TPol.x]; field_simp; ring
  · rw [← e0, ← hf]
    have g3 : θ ^ 3 * (t / θ) = n ^ 2 * (2 * (t / θ)) := by rw [h3]; ring
    rw [g3]
    change (C * (-(n ^ 2 * w - p) * (y (T.x n (t / θ)) / √(T.S (t / θ)))) - _) * _ / _ = _
    generalize y (T.x n (t / θ)) / √(T.S (t / θ)) = Y
    field_simp; ring
  · rw [show (n ^ 2 * w - p) / θ ^ 2 - t = n ^ 2 * (w - 2 * (t / θ)) / θ ^ 2 - p / θ ^ 2 by
      rw [mul_sub, g2]; field_simp; ring]
    refine (abs_sub _ _).trans (add_le_add g1 ?_)
    rw [abs_div, abs_of_pos t0]
    refine div_le_div_of_nonneg_right ?_ t0.le
    have := abs_add_le (zf T.P T.h (ta (t / θ))) (p - zf T.P T.h (ta (t / θ)))
    rw [add_sub_cancel] at this
    linarith only [this, z2]
  · rw [abs_neg, abs_div, abs_mul, abs_of_pos t0]
  · refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) (abs_mul _ _).le)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le g1) ?_)) (abs_nonneg _)
      rw [abs_div, abs_of_pos t0]; exact div_le_div_of_nonneg_right z2 t0.le
    · rw [abs_div, abs_mul, abs_of_pos t0]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r1 (abs_nonneg _)) t0.le
    · rw [abs_div, abs_mul, abs_of_pos hθ]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r2 (abs_nonneg _)) hθ.le

end Mathri.Special.BesselN
