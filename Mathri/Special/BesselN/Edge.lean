/-
The right end `S = 2.16²` of the transition region, `g = 1/2.16³`, `u = q/2.16 = 2b/27`, `b = 25q/4`: the oscillating form there as a
polynomial in `b`. The phase is `(w - arctan w)/√q³`, `w = 2.16·√q` (`th_edge`), within `ε/3` of a polynomial `T` for which
`(1 + κb)·(3T + 2b·T')` is within `ε` of `2.16³` (`phase_near`); its cosine and sine are near polynomials `C`, `D` with `C' ≈ -T'·D`,
`D' ≈ T'·C` (`rot_near`).
-/
module

public import Mathri.Special.BesselN.OscD
public import Mathri.Special.BesselN.TransPol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ

/-- `2.16²`. -/
noncomputable def S1 : ℝ := 2916 / 625

theorem edge_sq {n : ℕ} {q : ℝ} (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) :
    xT n q S1 ^ 2 - (n : ℝ) ^ 2 = (54 / 25 / q) ^ 2 := by
  have z : 0 < 1 + q * S1 := by rw [S1]; positivity
  rw [xT_sq z, S1]; field_simp; linear_combination 1822500 * h3

theorem edge_u {n : ℕ} {q : ℝ} (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) : uN (n ^ 2) (xT n q S1) = 25 / 54 * q := by
  rw [uN, edge_sq hq h3, Real.sqrt_sq (by positivity)]; field_simp

theorem edge_g {n : ℕ} {q : ℝ} (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) : gN (n ^ 2) (xT n q S1) = 15625 / 157464 := by
  rw [gN, edge_u hq h3]; linear_combination 15625 / 157464 * h3

/-- The phase without its shift. -/
noncomputable def phT (q : ℝ) : ℝ := (54 / 25 * √q - Real.arctan (54 / 25 * √q)) / √q ^ 3

theorem th_edge {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) (δ : ℝ) :
    thN n δ (xT n q S1) = phT q + δ := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have z : 0 < 1 + q * S1 := by rw [S1]; positivity
  have nt : (n : ℝ) * √q ^ 3 = 1 := by
    refine (sq_eq_sq₀ (by positivity) zero_le_one).1 ?_
    have : (√q ^ 3) ^ 2 = q ^ 3 := by rw [← t2]; ring_nf; rw [Real.sqrt_sq t0.le]
    rw [mul_pow, this]; linarith only [h3]
  have e : Real.arccos (n / xT n q S1) = Real.arctan (54 / 25 * √q) := by
    rw [Real.arctan_eq_arccos (by positivity)]
    congr 1
    have : 1 + (54 / 25 * √q) ^ 2 = 1 + q * S1 := by rw [mul_pow, t2, S1]; ring
    rw [this, xT, ← div_div, div_self n0.ne', one_div]
  rw [thN, edge_sq hq h3, Real.sqrt_sq (by positivity), e, phT]
  have e2 : 54 / 25 / q = n * (54 / 25 * √q) := by
    rw [div_eq_iff hq.ne']
    calc (54 / 25 : ℝ) = 54 / 25 * (n * √q ^ 3) := by rw [nt, mul_one]
      _ = 54 / 25 * n * √q * √q ^ 2 := by ring
      _ = _ := by rw [t2]; ring
  rw [e2]
  have e3 : (n : ℝ) = 1 / √q ^ 3 := by rw [eq_div_iff (by positivity)]; exact nt
  rw [e3]; ring

theorem phase_near {f f' : ℝ → ℝ} {ε : ℝ} (hf : ∀ q, HasDerivAt f (f' q) q) {q₀ : ℝ}
    (h : ∀ q, 0 ≤ q → q ≤ q₀ → |(1 + S1 * q) * (3 * f q + 2 * q * f' q) - (54 / 25) ^ 3| ≤ ε) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ q₀) :
    |f q - phT q| ≤ ε / 3 := by
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h q hq.le hq1)
  have d : ∀ t : ℝ, HasDerivAt (fun t => t ^ 3 * f (t ^ 2) - (54 / 25 * t - Real.arctan (54 / 25 * t)))
      (t ^ 2 * ((1 + S1 * t ^ 2) * (3 * f (t ^ 2) + 2 * t ^ 2 * f' (t ^ 2)) - (54 / 25) ^ 3) / (1 + S1 * t ^ 2)) t := fun t => by
    have a := (hasDerivAt_id t).const_mul (54 / 25 : ℝ)
    have p := (hasDerivAt_pow 2 t)
    have b := ((hasDerivAt_pow 3 t).mul ((hf (t ^ 2)).comp t p)).sub (a.sub a.arctan)
    refine b.congr_deriv ?_
    have z : 1 + S1 * t ^ 2 ≠ 0 := by rw [S1]; positivity
    have z' : 1 + (54 / 25 * t) ^ 2 = 1 + S1 * t ^ 2 := by rw [S1]; ring
    simp only [id, Function.comp]
    rw [z']
    have iz : 1 / (1 + S1 * t ^ 2) * (1 + S1 * t ^ 2) = 1 := one_div_mul_cancel z
    generalize 1 / (1 + S1 * t ^ 2) = I at *
    rw [eq_div_iff z, S1] at *
    push_cast
    linear_combination 54 / 25 * iz
  have m : ∀ σ : ℝ, |σ| ≤ 1 → 0 ≤ ε * √q ^ 3 / 3 - σ * (√q ^ 3 * f (√q ^ 2) - (54 / 25 * √q - Real.arctan (54 / 25 * √q))) := fun σ hσ => by
    have D := fun t : ℝ => (((hasDerivAt_pow 3 t).const_mul ε).div_const 3).sub ((d t).const_mul σ)
    have M := monotoneOn_of_deriv_nonneg (convex_Icc 0 √q) (fun t _ => (D t).continuousAt.continuousWithinAt)
      (fun t _ => (D t).differentiableAt.differentiableWithinAt) (fun t ht => by
        have ht := interior_subset ht
        rw [(D t).deriv]
        have q1 : t ^ 2 ≤ q := by rw [← t2]; exact pow_le_pow_left₀ ht.1 ht.2 2
        have r := h (t ^ 2) (sq_nonneg t) (q1.trans hq1)
        have z : 1 ≤ 1 + S1 * t ^ 2 := by rw [S1]; exact le_add_of_nonneg_right (by positivity)
        generalize (1 + S1 * t ^ 2) * (3 * f (t ^ 2) + 2 * t ^ 2 * f' (t ^ 2)) - (54 / 25) ^ 3 = R at *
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
  have e : f q - phT q = (√q ^ 3 * f q - (54 / 25 * √q - Real.arctan (54 / 25 * √q))) / √q ^ 3 := by rw [phT]; field_simp
  rw [e, abs_div, abs_of_pos t3, div_le_iff₀ t3, abs_le]
  constructor <;> linarith only [a, b]

/-- `c`, `s` near the cosine and sine of `τ + δ`. -/
theorem rot_near {τ τ' c c' s s' : ℝ → ℝ} {ε ε₀ δ : ℝ} (hτ : ∀ b, HasDerivAt τ (τ' b) b) (hc : ∀ b, HasDerivAt c (c' b) b)
    (hs : ∀ b, HasDerivAt s (s' b) b) (h1 : ∀ b, 0 ≤ b → b ≤ 1 → |c' b + τ' b * s b| ≤ ε) (h2 : ∀ b, 0 ≤ b → b ≤ 1 → |s' b - τ' b * c b| ≤ ε)
    (c0 : |c 0 - Real.cos (τ 0 + δ)| ≤ ε₀) (s0 : |s 0 - Real.sin (τ 0 + δ)| ≤ ε₀) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    |c b - Real.cos (τ b + δ)| ≤ 4 * (ε + ε₀) ∧ |s b - Real.sin (τ b + δ)| ≤ 4 * (ε + ε₀) := by
  have dt := fun b => (hτ b).add_const δ
  have dc := fun b => (dt b).cos
  have ds := fun b => (dt b).sin
  have two : ∀ {x y C S B : ℝ}, |x| ≤ B → |y| ≤ B → |C| ≤ 1 → |S| ≤ 1 → |x * C + y * S| ≤ 2 * B := fun {x y C S B} hx hy hC hS => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul hx hC (abs_nonneg _) ((abs_nonneg _).trans hx)
    have b := mul_le_mul hy hS (abs_nonneg _) ((abs_nonneg _).trans hy)
    linarith only [a, b]
  have ε1 : 0 ≤ ε := (abs_nonneg _).trans (h1 0 le_rfl zero_le_one)
  have mv : ∀ (f f' : ℝ → ℝ), (∀ b, HasDerivAt f (f' b) b) → (∀ b, 0 ≤ b → b ≤ 1 → |f' b| ≤ 2 * ε) → |f b - f 0| ≤ 2 * ε := fun f f' hf hb => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 1) (f := f) (f' := f') (C := 2 * ε)
      (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => hb x hx.1 hx.2) (convex_Icc _ _) ⟨le_rfl, zero_le_one⟩ ⟨b0, b1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg b0] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) b1)
  have m1 := mv (fun b => c b * Real.cos (τ b + δ) + s b * Real.sin (τ b + δ))
    (fun b => (c' b + τ' b * s b) * Real.cos (τ b + δ) + (s' b - τ' b * c b) * Real.sin (τ b + δ))
    (fun b => (((hc b).mul (dc b)).add ((hs b).mul (ds b))).congr_deriv (by ring))
    (fun b x y => two (h1 b x y) (h2 b x y) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
  have m2 := mv (fun b => s b * Real.cos (τ b + δ) - c b * Real.sin (τ b + δ))
    (fun b => (s' b - τ' b * c b) * Real.cos (τ b + δ) + (c' b + τ' b * s b) * -Real.sin (τ b + δ))
    (fun b => (((hs b).mul (dc b)).sub ((hc b).mul (ds b))).congr_deriv (by ring))
    (fun b x y => two (h2 b x y) (h1 b x y) (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_sin_le_one _))
  have u0 := Real.cos_sq_add_sin_sq (τ 0 + δ)
  have ub := Real.cos_sq_add_sin_sq (τ b + δ)
  have n1 := two c0 s0 (Real.abs_cos_le_one (τ 0 + δ)) (Real.abs_sin_le_one (τ 0 + δ))
  have n2 := two s0 c0 (Real.abs_cos_le_one (τ 0 + δ)) (by rw [abs_neg]; exact Real.abs_sin_le_one (τ 0 + δ) : |-Real.sin (τ 0 + δ)| ≤ 1)
  have cb := Real.abs_cos_le_one (τ b + δ)
  have sb := Real.abs_sin_le_one (τ b + δ)
  generalize Real.cos (τ 0 + δ) = C0 at *
  generalize Real.sin (τ 0 + δ) = S0 at *
  generalize Real.cos (τ b + δ) = C at *
  generalize Real.sin (τ b + δ) = S at *
  have a1 : |c b * C + s b * S - 1| ≤ 2 * (ε + ε₀) := by
    have : c b * C + s b * S - 1 = (c b * C + s b * S - (c 0 * C0 + s 0 * S0)) + ((c 0 - C0) * C0 + (s 0 - S0) * S0) := by linear_combination u0
    rw [this]; refine (abs_add_le _ _).trans ?_
    linarith only [m1, n1]
  have a2 : |s b * C - c b * S| ≤ 2 * (ε + ε₀) := by
    have : s b * C - c b * S = (s b * C - c b * S - (s 0 * C0 - c 0 * S0)) + ((s 0 - S0) * C0 + (c 0 - C0) * -S0) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    linarith only [m2, n2]
  constructor
  · have : c b - C = (c b * C + s b * S - 1) * C + (s b * C - c b * S) * -S := by linear_combination -c b * ub
    rw [this]; have := two a1 a2 cb (by rwa [abs_neg] : |-S| ≤ 1); linarith only [this]
  · have : s b - S = (s b * C - c b * S) * C + (c b * C + s b * S - 1) * S := by linear_combination -s b * ub
    rw [this]; have := two a2 a1 cb sb; linarith only [this]

/-! ## The form at the edge -/

/-- `√(2/(2.16·π))`. -/
noncomputable def K0 : ℝ := √(2 / Real.pi) * √(25 / 54)

theorem K0_pos : 0 < K0 := mul_pos a_pos (Real.sqrt_pos.2 (by norm_num))

/-- The value of the form, of the cosine and the sine. -/
noncomputable def eF (p q : Pol) (u c s : ℝ) : ℝ := pe 0 p u (15625 / 157464) * c - pe 0 q u (15625 / 157464) * s

noncomputable def eV (p q : Pol) (u c s : ℝ) : ℝ :=
  -(54 / 25 * (u + 15625 / 157464)) * ((pe 0 p u (15625 / 157464) / 2 + pe 1 p u (15625 / 157464)) * c -
    (pe 0 q u (15625 / 157464) / 2 + pe 1 q u (15625 / 157464)) * s) -
    54 / 25 * (pe 0 p u (15625 / 157464) * s + pe 0 q u (15625 / 157464) * c)

private theorem edge_of {F D a n' q u e d f v w : ℝ} (hq : 0 < q) (a0 : 0 < a) (hu : u = 25 / 54 * q)
    (h1 : |a * (√u * f) - F| ≤ 329 / 100 * e * (u + n' / 3) * √(w * u)) (hw : a ^ 2 = w) (h2 : |a * d - D| * √u ≤ 37 / 10 * e * (u + n' / 3) * a)
    (hd : q * d = √u * v) :
    |F / √q / (a * √(25 / 54)) - f| ≤ 329 / 100 * e * (u + n' / 3) ∧ |q * D / √q / (a * √(25 / 54)) - v| ≤ 8 * e * (u + n' / 3) := by
  have u0 : 0 < u := by rw [hu]; positivity
  have su := Real.sqrt_pos.2 u0
  have su2 := Real.sq_sqrt u0.le
  have k : √q * (a * √(25 / 54)) = a * √u := by
    rw [hu, Real.sqrt_mul (by norm_num)]; ring
  rw [← hw, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq a0.le] at h1
  rw [div_div, div_div, k]
  have b0 : 0 < a * √u := by positivity
  constructor
  · have : F / (a * √u) - f = -((a * (√u * f) - F) / (a * √u)) := by field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos b0, div_le_iff₀ b0]; exact h1
  · have : q * D / (a * √u) - v = -(q * (a * d - D) / (a * √u)) := by
      field_simp; linear_combination a * hd
    rw [this, abs_neg, abs_div, abs_of_pos b0, abs_mul, abs_of_pos hq, div_le_iff₀ b0]
    have e0 : 0 ≤ 37 / 10 * e * (u + n' / 3) * a := (by positivity : 0 ≤ |a * d - D| * √u).trans h2
    have qu : q = 54 / 25 * u := by rw [hu]; ring
    have m := mul_le_mul_of_nonneg_left h2 su.le
    have m2 : |a * d - D| * u ≤ 37 / 10 * e * (u + n' / 3) * a * √u := by
      calc |a * d - D| * u = √u * (|a * d - D| * √u) := by rw [← su2]; ring_nf; rw [Real.sqrt_sq su.le]
        _ ≤ _ := m
        _ = _ := by ring
    have e1 := mul_nonneg e0 su.le
    rw [qu]; linarith only [m2, e1]

theorem edge_j {e : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q' : Pol} (hp : pe 0 p 0 0 = 1) (hq' : pe 0 q' 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e (2 / 27) (15625 / 157464) p q') {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) :
    (|fT (jR 0) (jR 1) n q S1 / K0 - eF p q' (25 / 54 * q) (Real.cos (phT q + -(Real.pi / 4))) (Real.sin (phT q + -(Real.pi / 4)))| ≤ 36 / 100 * e ∧
      |vT (jR 0) (jR 1) n q S1 / K0 - eV p q' (25 / 54 * q) (Real.cos (phT q + -(Real.pi / 4))) (Real.sin (phT q + -(Real.pi / 4)))| ≤ 87 / 100 * e) ∧
    (|fT (yR 0) (yR 1) n q S1 / K0 - eF p q' (25 / 54 * q) (Real.sin (phT q + -(Real.pi / 4))) (-Real.cos (phT q + -(Real.pi / 4)))| ≤ 36 / 100 * e ∧
      |vT (yR 0) (yR 1) n q S1 / K0 - eV p q' (25 / 54 * q) (Real.sin (phT q + -(Real.pi / 4))) (-Real.cos (phT q + -(Real.pi / 4)))| ≤ 87 / 100 * e) := by
  have n1 : 1 ≤ n := by omega
  have z : 0 < 1 + q * S1 := by rw [S1]; positivity
  have x0 := xT_pos n1 z
  have eu := edge_u hq h3
  have eg := edge_g hq h3
  have hN : (n : ℝ) ^ 2 < xT n q S1 ^ 2 := by
    rw [← sub_pos, edge_sq hq h3]; positivity
  have ul : uN (n ^ 2) (xT n q S1) ≤ 2 / 27 := by rw [eu]; linarith only [hq1]
  have o1 := osc_j hn hp hq' he hR (by norm_num) x0 hN ul eg.le
  have o2 := osc_y hn hp hq' he hR (by norm_num) x0 hN ul eg.le
  have o3 := osc_dj hn hp hq' he hR (by norm_num) (by norm_num) x0 hN ul eg.le
  have o4 := osc_dy hn hp hq' he hR (by norm_num) (by norm_num) x0 hN ul eg.le
  simp only [yO, dO, dF, th_edge n1 hq h3, eu, eg] at o1 o2 o3 o4
  have cc : Real.cos (phT q + (-(Real.pi / 4) - Real.pi / 2)) = Real.sin (phT q + -(Real.pi / 4)) := by
    rw [← Real.cos_sub_pi_div_two]; congr 1; ring
  have ss : Real.sin (phT q + (-(Real.pi / 4) - Real.pi / 2)) = -Real.cos (phT q + -(Real.pi / 4)) := by
    rw [← Real.sin_sub_pi_div_two]; congr 1; ring
  rw [cc, ss] at o2 o4
  have B1 : 329 / 100 * e * (25 / 54 * q + 15625 / 157464 / 3) ≤ 36 / 100 * e := by
    have := mul_nonneg he (sub_nonneg.2 hq1); linarith only [this, he]
  have B2 : 8 * e * (25 / 54 * q + 15625 / 157464 / 3) ≤ 87 / 100 * e := by
    have := mul_nonneg he (sub_nonneg.2 hq1); linarith only [this, he]
  have K : K0 = √(2 / Real.pi) * √(25 / 54) := rfl
  constructor
  · obtain ⟨a, b⟩ := edge_of (v := eV p q' (25 / 54 * q) (Real.cos (phT q + -(Real.pi / 4))) (Real.sin (phT q + -(Real.pi / 4))))
      hq a_pos rfl o1 a_sq o3 (by rw [eV]; field_simp)
    exact ⟨a.trans B1, b.trans B2⟩
  · obtain ⟨a, b⟩ := edge_of (v := eV p q' (25 / 54 * q) (Real.sin (phT q + -(Real.pi / 4))) (-Real.cos (phT q + -(Real.pi / 4))))
      hq a_pos rfl o2 a_sq o4 (by rw [eV]; field_simp)
    exact ⟨a.trans B1, b.trans B2⟩

theorem TSol_of {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) {n : ℕ} {q : ℝ} (hn : 1 ≤ n) (hq : 0 < q) (h3 : q ^ 3 * (n : ℝ) ^ 2 = 1) :
    TSol q (fun S => fT f₀ f₁ n q S / K0) (fun S => vT f₀ f₁ n q S / K0) := fun S hz => by
  obtain ⟨a, b⟩ := tr_has h hn hq h3 hz
  exact ⟨(a.div_const K0).congr_deriv (by ring), (b.div_const K0).congr_deriv (by ring)⟩

end Mathri.Special.BesselN
