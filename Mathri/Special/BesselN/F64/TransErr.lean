/-
The error of the form near `x = n` for the Bessel functions of order `n ≥ 16`, `θ³ = 2n²`: the equation it satisfies, with its constants (`ode`).
`tE` and `tV` are the errors of the value and of the derivative over `θ`, both times `√(πθ/2)`.
-/
module

public import Mathri.Special.BesselN.TransAiry
public import Mathri.Special.BesselN.F64.TransForm
public import Mathri.Special.BesselN.Rec
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathri.Special.BesselN.F64.Cert.TransR
import Mathri.Special.BesselN.F64.Cert.TransS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransErr

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm

/-- `(2n²)^(1/3)`. -/
noncomputable def θn (n : ℕ) : ℝ := (2 * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3)

theorem θn_cube (n : ℕ) : θn n ^ 3 = 2 * (n : ℝ) ^ 2 := by
  rw [θn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem θn_ge {n : ℕ} (hn : 16 ≤ n) : 8 ≤ θn n := by
  have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have := pow_le_pow_left₀ (by norm_num) h 2
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg (by positivity) _) ?_
  rw [θn_cube]; linarith only [this]

/-- The errors, `a` the coefficients of the Airy function. -/
noncomputable def tE (f₀ f₁ : ℝ → ℝ) (a : List ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  TF.E n (θn n) (√(θn n) / √(2 / Real.pi)) (sN f₀ f₁ n) (aQ 100 a) (aQ₁ 100 a) t

noncomputable def tV (f₀ f₁ : ℝ → ℝ) (a : List ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  TF.V n (θn n) (√(θn n) / √(2 / Real.pi)) (sN f₀ f₁ n) (dN f₀ f₁ n) (aQ 100 a) (aQ₁ 100 a) t

/-- The domain. -/
theorem range {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : -(129 / 25) ≤ t) (t1 : t ≤ 133 / 200 * θn n) : -129 / 200 ≤ t / θn n ∧ t / θn n ≤ 133 / 200 := by
  have h := θn_ge hn
  have p : 0 < θn n := by linarith only [h]
  exact ⟨by rw [le_div_iff₀ p]; linarith only [h, t0], by rw [div_le_iff₀ p]; exact t1⟩

private theorem num_v {x h q : ℝ} (x1 : x ≤ 8) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 13 + 1 / 2 ^ 61) (q1 : 64 ≤ q) :
    1 / 2 ^ 70 * x + h / q ≤ 1 / 800 := by
  have a := div_le_div₀ (h0.trans h1) h1 (by norm_num) q1
  have b := mul_le_mul_of_nonneg_left x1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 70)
  refine (add_le_add b a).trans (by norm_num)

private theorem num_r₀ {B e q : ℝ} (B1 : B ≤ 1 / 20) (e0 : 0 ≤ e) (e1 : e ≤ ((2 ^ 20 : ℕ) : ℝ) / (64 * 2 ^ 100)) (q1 : 64 ≤ q) :
    B * e / q ≤ 1 / 2 ^ 80 :=
  (div_le_div₀ (by positivity) (mul_le_mul B1 e1 e0 (by norm_num)) (by norm_num) q1).trans (by norm_num)

private theorem num_r {x F Q Q₁ G e θ m m₁ : ℝ} (x1 : x ≤ 8) (F0 : 0 ≤ F) (F1 : F ≤ 1001 / 1000 * m + 1 / 20 * m₁ / 64) (Q0 : 0 ≤ Q)
    (Q1 : Q ≤ m) (R0 : 0 ≤ Q₁) (R1 : Q₁ ≤ m₁) (G1 : G ≤ 2) (e0 : 0 ≤ e) (e1 : e ≤ ((2 ^ 20 : ℕ) : ℝ) / (64 * 2 ^ 100)) (q : 64 ≤ θ ^ 2) (hθ : 8 ≤ θ) :
    (1 / 2 ^ 70 * x + 1 / 2 ^ 61 / θ ^ 2) * F + 1 / 2 ^ 56 * Q / θ ^ 2 + 1 / 2 ^ 60 * Q₁ / θ + G * e ≤ (11 / 10 * m + 3 / 5 * m₁) / 2 ^ 62 + 1 / 2 ^ 80 := by
  have a := div_le_div₀ (by norm_num) (le_refl ((1 : ℝ) / 2 ^ 61)) (by norm_num) q
  have b := mul_le_mul_of_nonneg_left x1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 70)
  have c : 1 / 2 ^ 70 * x + 1 / 2 ^ 61 / θ ^ 2 ≤ 1 / 2 ^ 66 := (add_le_add b a).trans (by norm_num)
  have d := mul_le_mul c F1 F0 (by norm_num)
  have f := div_le_div₀ (by linarith only [Q0, Q1] : 0 ≤ 1 / 2 ^ 56 * m) (mul_le_mul_of_nonneg_left Q1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 56)) (by norm_num) q
  have g := div_le_div₀ (by linarith only [R0, R1] : 0 ≤ 1 / 2 ^ 60 * m₁) (mul_le_mul_of_nonneg_left R1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 60)) (by norm_num) hθ
  have h := (mul_le_mul G1 e1 e0 (by norm_num)).trans (by norm_num : (2 : ℝ) * (((2 ^ 20 : ℕ) : ℝ) / (64 * 2 ^ 100)) ≤ 1 / 2 ^ 80)
  have m0 := Q0.trans Q1
  have n0 := R0.trans R1
  norm_num at d f g ⊢
  linarith only [d, f, g, h, m0, n0]

theorem ode {f₀ f₁ : ℝ → ℝ} (hf : Sol f₀ f₁) {a : List ℤ} (ha : Mathri.Poly.l1 (aR a) ≤ 2 ^ 20) {n : ℕ} (hn : 16 ≤ n) {t m m₁ : ℝ}
    (t0 : -(129 / 25) ≤ t) (t1 : t ≤ 133 / 200 * θn n) (t8 : |t| ≤ 8) (q0 : |aQ 100 a t| ≤ m) (q1 : |aQ₁ 100 a t| ≤ m₁) :
    ∃ v r₀ r : ℝ, HasDerivAt (tE f₀ f₁ a n) (tV f₀ f₁ a n t + r₀) t ∧ HasDerivAt (tV f₀ f₁ a n) (-(v * tE f₀ f₁ a n t) + r) t ∧
      |v - t| ≤ 1 / 800 ∧ |r₀| ≤ 1 / 2 ^ 80 ∧ |r| ≤ (11 / 10 * m + 3 / 5 * m₁) / 2 ^ 62 + 1 / 2 ^ 80 := by
  have hθ := θn_ge hn
  have p : 0 < θn n := by linarith only [hθ]
  have h3 := θn_cube n
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨s0, s1⟩ := range hn t0 t1
  have c3 := pow_le_pow_left₀ (by norm_num) hθ 3
  have b0 : 0 ≤ 512 / θn n ^ 3 := by positivity
  have b1 : 512 / θn n ^ 3 ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [c3])
  have z := Cert.TransZ.ok s0 s1
  have x0 : 0 < TF.x n (t / θn n) := xL_pos n0 z.z
  obtain ⟨g1, r', g2, g3⟩ := airy_pol ha t8
  obtain ⟨v, r₀, r, h1, h2, h4, h5, h6⟩ := err_ode (T := TF) (C := √(θn n) / √(2 / Real.pi)) (d := dN f₀ f₁ n) n0 p h3 z (sN_has hf x0 n) (dN_has hf x0 n) g1 g3
    (Cert.TransR.r₁ b0 b1 s0 s1) (Cert.TransR.r₂ b0 b1 s0 s1)
  have kA := Cert.TransS.A b0 b1 s0 s1
  have kB := Cert.TransS.B b0 b1 s0 s1
  have kB₁ := Cert.TransS.B₁ b0 b1 s0 s1
  have kh := Cert.TransS.h s0 s1
  have c2 : (64 : ℝ) ≤ θn n ^ 2 := by have := pow_le_pow_left₀ (by norm_num) hθ 2; linarith only [this]
  refine ⟨v, r₀, r, h1, h2, h4.trans ?_, h5.trans ?_, h6.trans ?_⟩
  · clear h1 h2 h5 h6 g3
    exact num_v t8 (add_nonneg (abs_nonneg _) (by positivity)) (add_le_add_left kh _) c2
  · exact num_r₀ kB (abs_nonneg _) g2 c2
  · have F : |TF.f (θn n) (aQ 100 a) (aQ₁ 100 a) t| ≤ 1001 / 1000 * m + 1 / 20 * m₁ / 64 := by
      rw [TPol.f]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul kA q0 (abs_nonneg _) (by norm_num)
      · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < θn n ^ 2)]
        exact div_le_div₀ (mul_nonneg (by norm_num) ((abs_nonneg _).trans q1)) (mul_le_mul kB q1 (abs_nonneg _) (by norm_num)) (by norm_num) c2
    have G : |tf TF.P TF.A (512 / θn n ^ 3) (t / θn n) + tf₁ TF.P TF.B (512 / θn n ^ 3) (t / θn n) / θn n ^ 3| ≤ 2 := by
      refine (abs_add_le _ _).trans ((add_le_add kA ?_).trans (by norm_num : (1001 / 1000 : ℝ) + 1 / 30 ≤ 2))
      rw [abs_div, abs_of_pos (by positivity : 0 < θn n ^ 3)]
      exact (div_le_self (abs_nonneg _) (by linarith only [c3])).trans kB₁
    exact num_r t8 (abs_nonneg _) F (abs_nonneg _) q0 (abs_nonneg _) q1 G (abs_nonneg _) g2 c2 hθ

end Mathri.Special.BesselN.F64.TransErr
