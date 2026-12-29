/-
The oscillating form where the phase has a small error `δ`: with `f = cos ψ·J_a - sin ψ·Y_a` and `h` the same a quarter turn on,
`|h| ≤ u·|x·f'| + 8·(u + g)·A` for the amplitude `A` (`osc_turn`), from the form with `P = 1`, `Q = 0`; `osc_dev` adds the errors.
-/
module

public import Mathri.Special.BesselJV.OscAll
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

variable {a x : ℝ}

private theorem res_one : Res (5 / 4) (343 / 2000) (1 / 5) [(1, 0, 0)] [] := fun u g u0 _ g0 _ => by
  have e1 : rs 2 [(1, 0, 0)] [] u g = (u + 5 * g) / 4 := by simp [rs, pe]
  have e2 : rs (-2) [] [(1, 0, 0)] u g = 0 := by simp [rs, pe]
  rw [e1, e2, abs_zero, abs_of_nonneg (by positivity)]
  exact ⟨by linarith only [u0, g0], by positivity⟩

theorem osc_turn (a0 : 0 ≤ a) (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) (ψ : ℝ) :
    |Real.sin ψ * jV a x + Real.cos ψ * yV a x| ≤ uN (a ^ 2) x * |Real.cos ψ * jD a x - Real.sin ψ * yD a x| +
      8 * (uN (a ^ 2) x + gN (a ^ 2) x) * (rA * √(uN (a ^ 2) x)) := by
  have u0 := uN_pos hN
  have g0 : 0 ≤ gN (a ^ 2) x := gN_nn hN
  obtain ⟨j1, j2⟩ := osc_j a0 (p := [(1, 0, 0)]) (q := []) (by simp [pe]) (by simp [pe]) (by norm_num) res_one le_rfl le_rfl hx hN hu hg
  obtain ⟨y1, y2⟩ := osc_y a0 (p := [(1, 0, 0)]) (q := []) (by simp [pe]) (by simp [pe]) (by norm_num) res_one le_rfl le_rfl hx hN hu hg
  have th : thV a (-(Real.pi / 4) - Real.pi / 2) x = thV a (-(Real.pi / 4)) x - Real.pi / 2 := by simp only [thV]; ring
  rw [oY] at j1 y1
  rw [oD, dF] at j2 y2
  rw [th, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at y1 y2
  have p0 : ∀ u g, pe 0 [(1, 0, 0)] u g = 1 := fun u g => by simp [pe]
  have p1 : ∀ u g, pe 1 [(1, 0, 0)] u g = 0 := fun u g => by simp [pe]
  have q0 : ∀ k u g, pe k [] u g = 0 := fun k u g => by simp [pe]
  rw [p0, q0] at j1 y1
  rw [p0, p1, q0, q0] at j2 y2
  have t1 := Real.abs_cos_le_one (thV a (-(Real.pi / 4)) x)
  have t2 := Real.abs_sin_le_one (thV a (-(Real.pi / 4)) x)
  have cs := Real.sin_sq_add_cos_sq ψ
  have s0 := Real.sqrt_pos.2 u0
  have s2 := Real.sq_sqrt u0.le
  have r0 := rA_pos
  generalize Real.cos (thV a (-(Real.pi / 4)) x) = c at *
  generalize Real.sin (thV a (-(Real.pi / 4)) x) = s at *
  generalize jV a x = J at *; generalize yV a x = Y at *; generalize jD a x = D at *; generalize yD a x = E at *
  generalize uN (a ^ 2) x = u at *
  generalize gN (a ^ 2) x = g at *
  generalize √u = t at *
  generalize rA = r at *
  generalize Real.cos ψ = C at *; generalize Real.sin ψ = S at *
  set A := r * t with hA
  have A0 : 0 < A := by positivity
  have ru : u * (r / t) = A := by rw [← s2, hA]; field_simp
  have w0 : 0 ≤ (u + g) * A := by positivity
  have wu : 0 ≤ u * A := by positivity
  have wg : 0 ≤ g * A := by positivity
  have mu : ∀ {z B : ℝ}, |z| ≤ B * (r / t) → |u * z| ≤ B * A := fun {z B} h => by
    rw [abs_mul, abs_of_pos u0, ← ru]; exact (mul_le_mul_of_nonneg_left h u0.le).trans (le_of_eq (by ring))
  have j2 := mu j2
  have y2 := mu y2
  have cut : u * (t * (-((u + g) / u))) = -(t * (u + g)) := by field_simp
  have cut2 : u * (t * (1 / u)) = t := by field_simp
  have f1 : |S * J + C * Y + u * (C * D - S * E)| ≤ 3 / 2 * (5 * ((u + g) * A)) := by
    have sc : |S| + |C| ≤ 3 / 2 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      have := sq_nonneg (|C| - |S|)
      have c2 := sq_abs C; have s2 := sq_abs S
      linarith only [this, c2, s2, cs]
    have k1 : |J - u * E| ≤ 5 * ((u + g) * A) := by
      have h0 : |(u + g) / 2 * A * s| ≤ (u + g) / 2 * A := by
        rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) t2
      rw [show J - u * E = (u + g) / 2 * A * s - (r * (t * (1 * c - 0 * s)) - J) + (u * (r * (t * (-((u + g) / u) * ((1 / 2 + 0) * s - (0 / 2 + 0) * -c) - 1 / u * (1 * -c + 0 * s))) - E)) by
        rw [hA]; linear_combination (-(r * s / 2)) * cut - r * c * cut2]
      refine ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ((add_le_add (add_le_add h0 j1) y2).trans ?_)
      linarith only [w0, wu, wg]
    have k2 : |Y + u * D| ≤ 5 * ((u + g) * A) := by
      have h0 : |-((u + g) / 2 * A * c)| ≤ (u + g) / 2 * A := by
        rw [abs_neg, abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) t1
      rw [show Y + u * D = -((u + g) / 2 * A * c) - (r * (t * (1 * s - 0 * -c)) - Y) - (u * (r * (t * (-((u + g) / u) * ((1 / 2 + 0) * c - (0 / 2 + 0) * s) - 1 / u * (1 * s + 0 * c))) - D)) by
        rw [hA]; linear_combination (r * c / 2) * cut - r * s * cut2]
      refine ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ((add_le_add (add_le_add h0 y1) j2).trans ?_)
      linarith only [w0, wu, wg]
    rw [show S * J + C * Y + u * (C * D - S * E) = S * (J - u * E) + C * (Y + u * D) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left k1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left k2 (abs_nonneg _))).trans ?_
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right sc (by positivity)
  have f2 := abs_sub (S * J + C * Y + u * (C * D - S * E)) (u * (C * D - S * E))
  rw [add_sub_cancel_right, abs_mul u, abs_of_pos u0] at f2
  linarith only [f1, f2, w0]

/-- The program's tables, absolutely. -/
theorem osc_tab (a0 : 0 ≤ a) (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) {P Q : ℝ}
    (hP : |P - ev2 (10000 / 861 * uN (a ^ 2) x - 1) (2000 / 201 * gN (a ^ 2) x - 1) tP / 2 ^ 120| ≤ 1 / 10 ^ 12)
    (hQ : |Q - ev2 (10000 / 861 * uN (a ^ 2) x - 1) (2000 / 201 * gN (a ^ 2) x - 1) tQ / 2 ^ 120| ≤ 1 / 10 ^ 12) (ψ : ℝ) :
    |rA * √(uN (a ^ 2) x) * (P * Real.cos (thV a (-(Real.pi / 4)) x + ψ) - Q * Real.sin (thV a (-(Real.pi / 4)) x + ψ)) -
        (Real.cos ψ * jV a x - Real.sin ψ * yV a x)| ≤ 1 / 10 ^ 8 * (rA * √(uN (a ^ 2) x)) := by
  have u0 := uN_pos hN
  have g0 : 0 ≤ gN (a ^ 2) x := gN_nn hN
  have R := osc_rot a0 pe_o qe_o (by positivity) osc_res hx hN hu hg ψ
  have oP := ot_le otP u0.le hu g0 hg
  have oQ := ot_le otQ u0.le hu g0 hg
  have r0 : 0 ≤ rA * √(uN (a ^ 2) x) := mul_nonneg rA_pos.le (Real.sqrt_nonneg _)
  have t1 := Real.abs_cos_le_one (thV a (-(Real.pi / 4)) x + ψ)
  have t2 := Real.abs_sin_le_one (thV a (-(Real.pi / 4)) x + ψ)
  generalize ev2 _ _ tP / 2 ^ 120 = P0 at *
  generalize ev2 _ _ tQ / 2 ^ 120 = Q0 at *
  generalize pe 0 _ (uN (a ^ 2) x) (gN (a ^ 2) x) = P1 at *
  generalize pe 0 _ (uN (a ^ 2) x) (gN (a ^ 2) x) = Q1 at *
  generalize rA * √(uN (a ^ 2) x) = A at *
  generalize Real.cos (thV a (-(Real.pi / 4)) x + ψ) = c at *
  generalize Real.sin (thV a (-(Real.pi / 4)) x + ψ) = s at *
  have p := (abs_sub_le P P0 P1).trans (add_le_add hP oP)
  have q := (abs_sub_le Q Q0 Q1).trans (add_le_add hQ oQ)
  have k1 : |(P - P1) * c| ≤ _ := (abs_mul _ _).trans_le (mul_le_mul p t1 (abs_nonneg _) ((abs_nonneg _).trans p))
  have k2 : |(Q - Q1) * s| ≤ _ := (abs_mul _ _).trans_le (mul_le_mul q t2 (abs_nonneg _) ((abs_nonneg _).trans q))
  have k3 := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add k1 k2)) r0
  rw [← abs_of_nonneg r0, ← abs_mul, abs_of_nonneg r0] at k3
  rw [show A * (P * c - Q * s) - (Real.cos ψ * jV a x - Real.sin ψ * yV a x) =
    A * ((P - P1) * c - (Q - Q1) * s) + (A * (P1 * c - Q1 * s) - (Real.cos ψ * jV a x - Real.sin ψ * yV a x)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add k3 R).trans ?_)
  push_cast; norm_num; linarith only [r0]

/-- **All errors**: `v` from tables `P`, `Q` with a phase off by `δ`. -/
theorem osc_dev (a0 : 0 ≤ a) (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) {P Q : ℝ}
    (hP : |P - ev2 (10000 / 861 * uN (a ^ 2) x - 1) (2000 / 201 * gN (a ^ 2) x - 1) tP / 2 ^ 120| ≤ 1 / 10 ^ 12)
    (hQ : |Q - ev2 (10000 / 861 * uN (a ^ 2) x - 1) (2000 / 201 * gN (a ^ 2) x - 1) tQ / 2 ^ 120| ≤ 1 / 10 ^ 12) (ψ : ℝ) {δ e v : ℝ}
    (d1 : |δ| ≤ e) (d2 : e ≤ 1 / 10 ^ 5) (d3 : e * (uN (a ^ 2) x + gN (a ^ 2) x) ≤ 1 / 10 ^ 11)
    (hv : |v - (P * Real.cos (thV a (-(Real.pi / 4)) x + ψ + δ) - Q * Real.sin (thV a (-(Real.pi / 4)) x + ψ + δ)) * (rA * √(uN (a ^ 2) x))| ≤
      1 / 10 ^ 9 * (rA * √(uN (a ^ 2) x))) :
    |v - (Real.cos ψ * jV a x - Real.sin ψ * yV a x)| ≤
      14 / 10 ^ 9 * (|Real.cos ψ * jV a x - Real.sin ψ * yV a x| + 2 * |Real.cos ψ * jD a x - Real.sin ψ * yD a x|) := by
  have u0 := uN_pos hN
  have g0 : 0 ≤ gN (a ^ 2) x := gN_nn hN
  have T1 := osc_tab a0 hx hN hu hg hP hQ ψ
  have T2 := osc_tab a0 hx hN hu hg hP hQ (ψ + Real.pi / 2)
  rw [← add_assoc, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at T2
  have H := osc_turn a0 hx hN hu hg ψ
  have M := amp_le a0 hx hN hu hg ψ
  have r0 : 0 ≤ rA * √(uN (a ^ 2) x) := mul_nonneg rA_pos.le (Real.sqrt_nonneg _)
  have e0 := (abs_nonneg _).trans d1
  have c1 : |Real.cos δ - 1| ≤ e * e := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
    have h2 := Real.cos_le_one δ
    have h3 := sq_le_sq' (by linarith only [(abs_le.1 d1).1]) (abs_le.1 d1).2
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, sq_nonneg δ, sq_nonneg e]
  have s1 : |Real.sin δ| ≤ e := (Real.abs_sin_le_abs).trans d1
  have c2 := Real.abs_cos_le_one δ
  rw [Real.cos_add, Real.sin_add (thV a (-(Real.pi / 4)) x + ψ)] at hv
  generalize Real.cos (thV a (-(Real.pi / 4)) x + ψ) = c at *
  generalize Real.sin (thV a (-(Real.pi / 4)) x + ψ) = s at *
  generalize rA * √(uN (a ^ 2) x) = A at *
  generalize uN (a ^ 2) x = u at *
  generalize gN (a ^ 2) x = g at *
  generalize Real.cos ψ * jV a x - Real.sin ψ * yV a x = f at *
  generalize Real.cos ψ * jD a x - Real.sin ψ * yD a x = D at *
  rw [show -Real.sin ψ * jV a x - Real.cos ψ * yV a x = -(Real.sin ψ * jV a x + Real.cos ψ * yV a x) by ring] at T2
  generalize Real.sin ψ * jV a x + Real.cos ψ * yV a x = h at *
  have ee : e * e ≤ 1 / 10 ^ 10 := (mul_le_mul d2 d2 e0 (by norm_num)).trans (by norm_num)
  have k1 : |(Real.cos δ - 1) * f| ≤ 1 / 10 ^ 10 * |f| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (c1.trans ee) (abs_nonneg _)
  have k2 : |Real.cos δ * (A * (P * c - Q * s) - f)| ≤ 1 / 10 ^ 8 * A := by
    rw [abs_mul]; exact (mul_le_mul c2 T1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have k3 : |Real.sin δ * (A * (P * -s - Q * c) - -h)| ≤ 1 / 10 ^ 5 * (1 / 10 ^ 8 * A) := by
    rw [abs_mul]; exact mul_le_mul (s1.trans d2) T2 (abs_nonneg _) (by norm_num)
  have k4 : |Real.sin δ * h| ≤ 1 / 10 ^ 11 * |D| + 8 / 10 ^ 11 * A := by
    rw [abs_mul]
    refine (mul_le_mul s1 H (abs_nonneg _) e0).trans ?_
    have m1 := mul_le_mul_of_nonneg_right d3 (abs_nonneg D)
    have m2 := mul_le_mul_of_nonneg_right d3 r0
    have m3 : 0 ≤ e * g * |D| := by positivity
    linarith only [m1, m2, m3]
  rw [show v - f = (v - (P * (c * Real.cos δ - s * Real.sin δ) - Q * (s * Real.cos δ + c * Real.sin δ)) * A) + (Real.cos δ - 1) * f +
    Real.cos δ * (A * (P * c - Q * s) - f) + Real.sin δ * (A * (P * -s - Q * c) - -h) - Real.sin δ * h by ring]
  refine ((abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)).trans ?_
  have F0 := abs_nonneg f
  have D0 := abs_nonneg D
  norm_num [-abs_mul] at hv k1 k2 k3 k4 M ⊢; linarith only [hv, k1, k2, k3, k4, M, F0, D0]

end Mathri.Special.BesselJV
