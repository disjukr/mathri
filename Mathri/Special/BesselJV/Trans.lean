/-
The transition region of a real order `a > 0`, in `S = (x² - a²)·q²`, `q = a^(-2/3)`: `Φ = F/√q` and `V = q·(x·F')/√q` in units of
`K₀ = √(2/π)·√(5/9)` (`fT`, `vT`) solve `TSol` (`tr_sol`). At `S₁ = (9/5)²`, where `g = (5/9)³` and `u = 5q/9`, they are near the oscillating
form (`edge_j`, `edge_y`): `eF`, `eV` of the cosine and sine of the phase `phT q - π/4`.
-/
module

public import Mathri.Special.BesselJV.OscErr
public import Mathri.Special.BesselN.TransPol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

/-- `x` of `S`. -/
noncomputable def xT (a q S : ℝ) : ℝ := a * √(1 + q * S)

/-- `√(2/π)·√(5/9)`. -/
noncomputable def K0 : ℝ := rA * √(5 / 9)

theorem K0_pos : 0 < K0 := mul_pos rA_pos (Real.sqrt_pos.2 (by norm_num))

theorem K0_sq : K0 ^ 2 = 10 / (9 * Real.pi) := by
  rw [K0, mul_pow, rA_sq, Real.sq_sqrt (by norm_num)]; field_simp; norm_num

/-- `F/√q`. -/
noncomputable def fT (a q : ℝ) (F : ℝ → ℝ) (S : ℝ) : ℝ := F (xT a q S) / √q / K0

/-- `q·D/√q`, `D = x·F'`. -/
noncomputable def vT (a q : ℝ) (D : ℝ → ℝ) (S : ℝ) : ℝ := q * D (xT a q S) / √q / K0

variable {a q S : ℝ}

theorem xT_pos (ha : 0 < a) (hz : 0 < 1 + q * S) : 0 < xT a q S := mul_pos ha (Real.sqrt_pos.2 hz)

theorem xT_sq (hz : 0 < 1 + q * S) : xT a q S ^ 2 = a ^ 2 * (1 + q * S) := by rw [xT, mul_pow, Real.sq_sqrt hz.le]

theorem xT_has (hz : 0 < 1 + q * S) : HasDerivAt (xT a q) (xT a q S * q / (2 * (1 + q * S))) S := by
  have h : HasDerivAt (fun S : ℝ => 1 + q * S) q S := by simpa using ((hasDerivAt_id S).const_mul q).const_add 1
  refine ((h.sqrt hz.ne').const_mul a).congr_deriv ?_
  have s := (Real.sqrt_pos.2 hz).ne'
  have s2 := Real.sq_sqrt hz.le
  rw [xT]
  generalize √(1 + q * S) = r at *
  rw [← s2]; field_simp

theorem tr_sol {r φ : ℝ} {F G : ℝ → ℝ} (h : SV a r φ F G) (ha : 0 < a) (hq : 0 < q) (h3 : q ^ 3 * a ^ 2 = 1) :
    TSol q (fT a q F) (vT a q fun x => a * F x - x * G x) := fun S hz => by
  have x0 := xT_pos ha hz
  have x2 := xT_sq (a := a) hz
  have hx := xT_has (a := a) hz
  have q0 := (Real.sqrt_pos.2 hq).ne'
  have k0 := K0_pos.ne'
  refine ⟨((((h.d0 _ x0).comp S hx).div_const √q).div_const K0).congr_deriv ?_,
    (((((h.d1 _ x0).comp S hx).const_mul q).div_const √q).div_const K0).congr_deriv ?_⟩
  · rw [vT]; field_simp
  · rw [fT, x2]
    have e : q ^ 2 * (a ^ 2 - a ^ 2 * (1 + q * S)) = -S := by linear_combination -S * h3
    have x1 := x0.ne'
    have z1 := hz.ne'
    generalize F (xT a q S) = F at *
    generalize xT a q S = x at *
    generalize 1 + q * S = z at *
    generalize √q = s at *
    generalize K0 = k at *
    field_simp
    linear_combination F * e

/-! ## The right end -/

/-- `(9/5)²`. -/
noncomputable def S1 : ℝ := 81 / 25

theorem edge_sq (hq : 0 < q) (h3 : q ^ 3 * a ^ 2 = 1) : xT a q S1 ^ 2 - a ^ 2 = (9 / 5 / q) ^ 2 := by
  have z : 0 < 1 + q * S1 := by rw [S1]; positivity
  rw [xT_sq z, S1]; field_simp; linear_combination 2025 * h3

theorem edge_u (hq : 0 < q) (h3 : q ^ 3 * a ^ 2 = 1) : uN (a ^ 2) (xT a q S1) = 5 / 9 * q := by
  rw [uN, edge_sq hq h3, Real.sqrt_sq (by positivity)]; field_simp

theorem edge_g (hq : 0 < q) (h3 : q ^ 3 * a ^ 2 = 1) : gN (a ^ 2) (xT a q S1) = 125 / 729 := by
  rw [gN, edge_u hq h3]; linear_combination 125 / 729 * h3

/-- The phase without its shift. -/
noncomputable def phT (q : ℝ) : ℝ := (9 / 5 * √q - Real.arctan (9 / 5 * √q)) / √q ^ 3

theorem th_edge (ha : 0 < a) (hq : 0 < q) (h3 : q ^ 3 * a ^ 2 = 1) (δ : ℝ) : thV a δ (xT a q S1) = phT q + δ := by
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have z : 0 < 1 + q * S1 := by rw [S1]; positivity
  have nt : a * √q ^ 3 = 1 := by
    refine (sq_eq_sq₀ (by positivity) zero_le_one).1 ?_
    have : (√q ^ 3) ^ 2 = q ^ 3 := by rw [← t2]; ring_nf; rw [Real.sqrt_sq t0.le]
    rw [mul_pow, this]; linarith only [h3]
  have e : Real.arccos (a / xT a q S1) = Real.arctan (9 / 5 * √q) := by
    rw [Real.arctan_eq_arccos (by positivity)]
    congr 1
    have : 1 + (9 / 5 * √q) ^ 2 = 1 + q * S1 := by rw [mul_pow, t2, S1]; ring
    rw [this, xT, ← div_div, div_self ha.ne', one_div]
  rw [thV, edge_sq hq h3, Real.sqrt_sq (by positivity), e, phT]
  have e2 : 9 / 5 / q = a * (9 / 5 * √q) := by
    rw [div_eq_iff hq.ne']
    calc (9 / 5 : ℝ) = 9 / 5 * (a * √q ^ 3) := by rw [nt, mul_one]
      _ = 9 / 5 * a * √q * √q ^ 2 := by ring
      _ = _ := by rw [t2]; ring
  rw [e2]
  have e3 : a = 1 / √q ^ 3 := by rw [eq_div_iff (by positivity)]; exact nt
  rw [e3]; ring

/-- `f` is near the phase if `(1 + S₁q)(3f + 2q·f')` is near `(9/5)³`. -/
theorem phase_near {f f' : ℝ → ℝ} {ε : ℝ} (hf : ∀ q, HasDerivAt f (f' q) q) {q₀ : ℝ}
    (h : ∀ q, 0 ≤ q → q ≤ q₀ → |(1 + S1 * q) * (3 * f q + 2 * q * f' q) - (9 / 5) ^ 3| ≤ ε) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ q₀) :
    |f q - phT q| ≤ ε / 3 := by
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h q hq.le hq1)
  have d : ∀ t : ℝ, HasDerivAt (fun t => t ^ 3 * f (t ^ 2) - (9 / 5 * t - Real.arctan (9 / 5 * t)))
      (t ^ 2 * ((1 + S1 * t ^ 2) * (3 * f (t ^ 2) + 2 * t ^ 2 * f' (t ^ 2)) - (9 / 5) ^ 3) / (1 + S1 * t ^ 2)) t := fun t => by
    have a := (hasDerivAt_id t).const_mul (9 / 5 : ℝ)
    have p := (hasDerivAt_pow 2 t)
    have b := ((hasDerivAt_pow 3 t).mul ((hf (t ^ 2)).comp t p)).sub (a.sub a.arctan)
    refine b.congr_deriv ?_
    have z : 1 + S1 * t ^ 2 ≠ 0 := by rw [S1]; positivity
    have z' : 1 + (9 / 5 * t) ^ 2 = 1 + S1 * t ^ 2 := by rw [S1]; ring
    simp only [id, Function.comp]
    rw [z']
    have iz : 1 / (1 + S1 * t ^ 2) * (1 + S1 * t ^ 2) = 1 := one_div_mul_cancel z
    generalize 1 / (1 + S1 * t ^ 2) = I at *
    rw [eq_div_iff z, S1] at *
    push_cast
    linear_combination 9 / 5 * iz
  have m : ∀ σ : ℝ, |σ| ≤ 1 → 0 ≤ ε * √q ^ 3 / 3 - σ * (√q ^ 3 * f (√q ^ 2) - (9 / 5 * √q - Real.arctan (9 / 5 * √q))) := fun σ hσ => by
    have D := fun t : ℝ => (((hasDerivAt_pow 3 t).const_mul ε).div_const 3).sub ((d t).const_mul σ)
    have M := monotoneOn_of_deriv_nonneg (convex_Icc 0 √q) (fun t _ => (D t).continuousAt.continuousWithinAt)
      (fun t _ => (D t).differentiableAt.differentiableWithinAt) (fun t ht => by
        have ht := interior_subset ht
        rw [(D t).deriv]
        have q1 : t ^ 2 ≤ q := by rw [← t2]; exact pow_le_pow_left₀ ht.1 ht.2 2
        have r := h (t ^ 2) (sq_nonneg t) (q1.trans hq1)
        have z : 1 ≤ 1 + S1 * t ^ 2 := by rw [S1]; exact le_add_of_nonneg_right (by positivity)
        generalize (1 + S1 * t ^ 2) * (3 * f (t ^ 2) + 2 * t ^ 2 * f' (t ^ 2)) - (9 / 5) ^ 3 = R at *
        have : |σ * (t ^ 2 * R / (1 + S1 * t ^ 2))| ≤ t ^ 2 * ε := by
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (zero_lt_one.trans_le z)]
          refine (mul_le_of_le_one_left (by positivity) hσ).trans ((div_le_self (by positivity) z).trans ?_)
          exact mul_le_mul_of_nonneg_left r (sq_nonneg t)
        push_cast
        linarith only [(abs_le.1 this).2])
    have := M ⟨le_rfl, t0.le⟩ ⟨t0.le, le_rfl⟩ t0.le
    simpa using this
  have a := m 1 (by simp)
  have b := m (-1) (by simp)
  rw [t2] at a b
  have t3 : 0 < √q ^ 3 := by positivity
  have e : f q - phT q = (√q ^ 3 * f q - (9 / 5 * √q - Real.arctan (9 / 5 * √q))) / √q ^ 3 := by rw [phT]; field_simp
  rw [e, abs_div, abs_of_pos t3, div_le_iff₀ t3, abs_le]
  constructor <;> linarith only [a, b]

/-- The value of the form, of the cosine and the sine. -/
noncomputable def eF (p q : Pol) (u c s : ℝ) : ℝ := pe 0 p u (125 / 729) * c - pe 0 q u (125 / 729) * s

noncomputable def eV (p q : Pol) (u c s : ℝ) : ℝ :=
  -(9 / 5 * (u + 125 / 729)) * ((pe 0 p u (125 / 729) / 2 + pe 1 p u (125 / 729)) * c - (pe 0 q u (125 / 729) / 2 + pe 1 q u (125 / 729)) * s) -
    9 / 5 * (pe 0 p u (125 / 729) * s + pe 0 q u (125 / 729) * c)

private theorem edge_of {F D r u E E' d f v : ℝ} (hq : 0 < q) (r0 : 0 < r) (hu : u = 5 / 9 * q)
    (h1 : |r * (√u * f) - F| ≤ E * (r * √u)) (h2 : |r * d - D| ≤ E' * (r / √u)) (hd : q * d = √u * v) :
    |F / √q / (r * √(5 / 9)) - f| ≤ E ∧ |q * D / √q / (r * √(5 / 9)) - v| ≤ 9 / 5 * E' := by
  have u0 : 0 < u := by rw [hu]; positivity
  have su := Real.sqrt_pos.2 u0
  have su2 := Real.sq_sqrt u0.le
  have k : √q * (r * √(5 / 9)) = r * √u := by rw [hu, Real.sqrt_mul (by norm_num)]; ring
  rw [div_div, div_div, k]
  have b0 : 0 < r * √u := by positivity
  constructor
  · have : F / (r * √u) - f = -((r * (√u * f) - F) / (r * √u)) := by field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos b0, div_le_iff₀ b0]; exact h1
  · have : q * D / (r * √u) - v = -(q * (r * d - D) / (r * √u)) := by
      field_simp; linear_combination r * hd
    rw [this, abs_neg, abs_div, abs_of_pos b0, abs_mul, abs_of_pos hq, div_le_iff₀ b0]
    have qu : q = 9 / 5 * u := by rw [hu]; ring
    refine (mul_le_mul_of_nonneg_left h2 hq.le).trans (le_of_eq ?_)
    have w : u / √u = √u := Real.div_sqrt
    rw [qu]; linear_combination 9 / 5 * E' * r * w

private theorem edge_num {e : ℝ} (he : 0 ≤ e) (hq1 : q ≤ 10 / 33) :
    1768 / 1000 * e * (5 / 9 * q + 125 / 729 / 3) ≤ 2 / 5 * e ∧ 9 / 5 * (1803 / 1000 * e * (5 / 9 * q + 125 / 729 / 3)) ≤ 74 / 100 * e := by
  have := mul_nonneg he (sub_nonneg.2 hq1)
  constructor <;> linarith only [this, he]

/-- `J_a` and `Y_a` at `S₁`. -/
theorem edge_jy {e : ℝ} (ha : 0 < a) {p q' : Pol} (hp : pe 0 p 0 0 = 1) (hq' : pe 0 q' 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e (343 / 2000) (1 / 5) p q') (hq : 0 < q) (hq1 : q ≤ 10 / 33) (h3 : q ^ 3 * a ^ 2 = 1) :
    (|fT a q (jV a) S1 - eF p q' (5 / 9 * q) (Real.cos (phT q + -(Real.pi / 4))) (Real.sin (phT q + -(Real.pi / 4)))| ≤ 2 / 5 * e ∧
      |vT a q (jD a) S1 - eV p q' (5 / 9 * q) (Real.cos (phT q + -(Real.pi / 4))) (Real.sin (phT q + -(Real.pi / 4)))| ≤ 74 / 100 * e) ∧
    (|fT a q (yV a) S1 - eF p q' (5 / 9 * q) (Real.sin (phT q + -(Real.pi / 4))) (-Real.cos (phT q + -(Real.pi / 4)))| ≤ 2 / 5 * e ∧
      |vT a q (yD a) S1 - eV p q' (5 / 9 * q) (Real.sin (phT q + -(Real.pi / 4))) (-Real.cos (phT q + -(Real.pi / 4)))| ≤ 74 / 100 * e) := by
  have z : 0 < 1 + q * S1 := by rw [S1]; positivity
  have x0 := xT_pos ha z
  have eu := edge_u hq h3
  have eg := edge_g hq h3
  have hN : a ^ 2 < xT a q S1 ^ 2 := by rw [← sub_pos, edge_sq hq h3]; positivity
  have ul : uN (a ^ 2) (xT a q S1) ≤ 343 / 2000 := by rw [eu]; linarith only [hq1]
  have gl : gN (a ^ 2) (xT a q S1) ≤ 1 / 5 := by rw [eg]; norm_num
  have o1 := osc_j ha.le hp hq' he hR le_rfl le_rfl x0 hN ul gl
  have o2 := osc_y ha.le hp hq' he hR le_rfl le_rfl x0 hN ul gl
  simp only [oY, oD, dF, th_edge ha hq h3, eu, eg] at o1 o2
  have cc : Real.cos (phT q + (-(Real.pi / 4) - Real.pi / 2)) = Real.sin (phT q + -(Real.pi / 4)) := by
    rw [← Real.cos_sub_pi_div_two]; congr 1; ring
  have ss : Real.sin (phT q + (-(Real.pi / 4) - Real.pi / 2)) = -Real.cos (phT q + -(Real.pi / 4)) := by
    rw [← Real.sin_sub_pi_div_two]; congr 1; ring
  rw [cc, ss] at o2
  obtain ⟨B1, B2⟩ := edge_num he hq1
  constructor
  · obtain ⟨a, b⟩ := edge_of (v := eV p q' (5 / 9 * q) (Real.cos (phT q + -(Real.pi / 4))) (Real.sin (phT q + -(Real.pi / 4))))
      hq rA_pos rfl o1.1 o1.2 (by rw [eV]; field_simp)
    exact ⟨a.trans B1, b.trans B2⟩
  · obtain ⟨a, b⟩ := edge_of (v := eV p q' (5 / 9 * q) (Real.sin (phT q + -(Real.pi / 4))) (-Real.cos (phT q + -(Real.pi / 4))))
      hq rA_pos rfl o2.1 o2.2 (by rw [eV]; field_simp)
    exact ⟨a.trans B1, b.trans B2⟩

end Mathri.Special.BesselJV
