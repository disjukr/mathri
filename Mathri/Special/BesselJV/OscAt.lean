/-
The program's tables of the oscillating form against `cos ψ·J_a - sin ψ·Y_a` (`osc_fin`): `ψ = 0` gives `J_a`, `ψ = -π/2` gives `Y_a`, and `πa`,
`πa - π/2` the functions of order `-a`. By the Wronskian the amplitude is at most `1.1402·(|f| + 2·|x·f'|)` for each of them (`amp_le`).
-/
module

public import Mathri.Special.BesselJV.OscErr
public import Mathri.Special.BesselJV.OscUnit
public import Mathri.Special.BesselJV.SmallCmp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

variable {a x : ℝ}

theorem amp_le (a0 : 0 ≤ a) (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) (ψ : ℝ) :
    rA * √(uN (a ^ 2) x) ≤ 11402 / 10000 * (|Real.cos ψ * jV a x - Real.sin ψ * yV a x| + 2 * |Real.cos ψ * jD a x - Real.sin ψ * yD a x|) := by
  obtain ⟨s1, s2⟩ := size_jy a0 hx hN hu hg
  have w := wr_jy a0 hx
  have u0 : 0 < uN (a ^ 2) x := by rw [uN]; exact div_pos one_pos (Real.sqrt_pos.2 (sub_pos.2 hN))
  have t0 := Real.sqrt_pos.2 u0
  have t2 := Real.sq_sqrt u0.le
  have r0 := rA_pos
  rw [← rA_sq] at w
  generalize √(uN (a ^ 2) x) = t at *
  generalize uN (a ^ 2) x = u at *
  generalize jV a x = J at *; generalize yV a x = Y at *; generalize jD a x = D at *; generalize yD a x = E at *
  have cs := Real.sin_sq_add_cos_sq ψ
  generalize Real.cos ψ = c at *; generalize Real.sin ψ = s at *
  have b1 : |s * J + c * Y| ≤ 11181 / 10000 * (rA * t) :=
    abs_le_of_sq_le_sq (by linear_combination s1 + (J ^ 2 + Y ^ 2) * cs + (sq_nonneg (c * J - s * Y))) (by positivity)
  have b2 : |s * D + c * E| ≤ 11402 / 10000 * (rA / t) :=
    abs_le_of_sq_le_sq (by linear_combination s2 + (D ^ 2 + E ^ 2) * cs + (sq_nonneg (c * D - s * E))) (by positivity)
  have e : rA ^ 2 = (c * J - s * Y) * (s * D + c * E) - (s * J + c * Y) * (c * D - s * E) := by
    linear_combination -w - (J * E - D * Y) * cs
  have k : rA ^ 2 ≤ |c * J - s * Y| * (11402 / 10000 * (rA / t)) + 11181 / 10000 * (rA * t) * |c * D - s * E| := by
    rw [e]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left b2 (abs_nonneg _)) (mul_le_mul_of_nonneg_right b1 (abs_nonneg _))
  have k2 := mul_le_mul_of_nonneg_left k (div_pos t0 r0).le
  have e1 : t / rA * rA ^ 2 = rA * t := by field_simp
  have e2 : t / rA * (|c * J - s * Y| * (11402 / 10000 * (rA / t)) + 11181 / 10000 * (rA * t) * |c * D - s * E|) =
      11402 / 10000 * |c * J - s * Y| + 11181 / 10000 * t ^ 2 * |c * D - s * E| := by field_simp
  rw [e1, e2, t2] at k2
  have := mul_le_mul_of_nonneg_right hu (abs_nonneg (c * D - s * E))
  linarith only [k2, this, abs_nonneg (c * D - s * E)]

/-- The rotation of the two forms. -/
theorem osc_rot {e : ℝ} (a0 : 0 ≤ a) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e) (hR : Res e (343 / 2000) (1 / 5) p q)
    (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) (ψ : ℝ) :
    |rA * √(uN (a ^ 2) x) * (pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.cos (thV a (-(Real.pi / 4)) x + ψ) -
        pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.sin (thV a (-(Real.pi / 4)) x + ψ)) - (Real.cos ψ * jV a x - Real.sin ψ * yV a x)| ≤
      2 / 3 * e * (rA * √(uN (a ^ 2) x)) := by
  have h1 := (osc_j a0 hp hq he hR le_rfl le_rfl hx hN hu hg).1
  have h2 := (osc_y a0 hp hq he hR le_rfl le_rfl hx hN hu hg).1
  have th : thV a (-(Real.pi / 4) - Real.pi / 2) x = thV a (-(Real.pi / 4)) x - Real.pi / 2 := by simp only [thV]; ring
  rw [oY] at h1 h2
  rw [th, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at h2
  rw [Real.cos_add, Real.sin_add]
  have r0 : 0 ≤ rA * √(uN (a ^ 2) x) := mul_nonneg rA_pos.le (Real.sqrt_nonneg _)
  have B : 1768 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA * √(uN (a ^ 2) x)) ≤ 4218 / 10000 * e * (rA * √(uN (a ^ 2) x)) :=
    mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_left (add_le_add hu (div_le_div_of_nonneg_right hg (by norm_num : (0 : ℝ) ≤ 3))) he; linarith only [this, he]) r0
  have h1 := h1.trans B
  have h2 := h2.trans B
  have cs := Real.sin_sq_add_cos_sq ψ
  set A := rA * (√(uN (a ^ 2) x) * (pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.cos (thV a (-(Real.pi / 4)) x) -
    pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.sin (thV a (-(Real.pi / 4)) x))) - jV a x with hA
  set B' := rA * (√(uN (a ^ 2) x) * (pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.sin (thV a (-(Real.pi / 4)) x) -
    pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) * -Real.cos (thV a (-(Real.pi / 4)) x))) - yV a x with hB
  have e0 : 0 ≤ e * (rA * √(uN (a ^ 2) x)) := mul_nonneg he r0
  have sc : |Real.cos ψ| + |Real.sin ψ| ≤ 3 / 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have := sq_nonneg (|Real.cos ψ| - |Real.sin ψ|)
    have c2 := sq_abs (Real.cos ψ); have s2 := sq_abs (Real.sin ψ)
    linarith only [this, c2, s2, cs]
  calc _ = |Real.cos ψ * A - Real.sin ψ * B'| := by rw [hA, hB]; congr 1; ring
    _ ≤ |Real.cos ψ| * |A| + |Real.sin ψ| * |B'| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ |Real.cos ψ| * (4218 / 10000 * e * (rA * √(uN (a ^ 2) x))) + |Real.sin ψ| * (4218 / 10000 * e * (rA * √(uN (a ^ 2) x))) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right sc e0; linarith only [this, e0]

/-- The table `N` against `M/2^50`. -/
def otOK (M N : List (List ℤ)) (m n k t : ℕ) (S E : List ℤ) (r : ℕ) (ρ : ℚ) : Bool :=
  decide (0 < N.length ∧ matF (fun e => (e : ℤ) ^ 0) 0 M = M ∧ (r : ℚ) * 2 ^ t / (861 ^ (N.length - 1) * 201 ^ (m - 1) * 2 ^ 120) ≤ ρ) &&
  (N.all fun r => decide (r.length ≤ m)) && decide (0 < m ∧ 2 ≤ S.length ∧ 2 ≤ E.length ∧ S.getD 0 0 = 0 ∧ E.getD 0 0 = 0 ∧
    S.getD (S.length - 1) 0 = 15 ∧ E.getD (E.length - 1) 0 = 15) &&
  bxS t k 15 S E (List.replicate S.length (List.replicate E.length r)) (difM (-861) 1715 861 (-201) 400 201 m 70 n (k + 1) N M)

theorem ot_le {M N : List (List ℤ)} {m n k t : ℕ} {S E : List ℤ} {r : ℕ} {ρ : ℚ} (h : otOK M N m n k t S E r ρ = true) {u g : ℝ} (u0 : 0 ≤ u)
    (u1 : u ≤ 343 / 2000) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 5) :
    |ev2 (10000 / 861 * u - 1) (2000 / 201 * g - 1) N / 2 ^ 120 - pe 0 (polM (2000 / 343) 5 0 M) u g| ≤ (ρ : ℝ) := by
  rw [otOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨n0, id, o⟩, l⟩, m0, S2, E2, s0, e0, s1, e1⟩, B⟩ := h
  have o := (Rat.cast_le (K := ℝ)).2 o
  push_cast at o
  obtain ⟨i, hi, i0, i1⟩ := cell_of (E := S) (y := 15 * (5 * g)) (S.length - 2) (by omega) (by rw [s0, Int.cast_zero]; positivity)
    (by rw [show S.length - 2 + 1 = S.length - 1 by omega, s1]; push_cast; linarith only [g1])
  obtain ⟨j, hj, j0, j1⟩ := cell_of (E := E) (y := 15 * (2000 / 343 * u)) (E.length - 2) (by omega) (by rw [e0, Int.cast_zero]; positivity)
    (by rw [show E.length - 2 + 1 = E.length - 1 by omega, e1]; push_cast; linarith only [u1])
  have B := bxS_spec B (by norm_num) hi hj (by push_cast; exact j0) (by push_cast; exact j1) (by push_cast; exact i0) (by push_cast; exact i1)
  rw [show rAt (List.replicate S.length (List.replicate E.length r)) i j = r by
    simp [rAt, List.getD, (by omega : i < S.length), (by omega : j < E.length)]] at B
  have R := difM_le (by norm_num) (by norm_num) m0 n0 l (by norm_num) B
  have P := polM_pe (2000 / 343) 5 0 u g M 0
  rw [id, pow_zero, one_mul] at P
  push_cast at P R
  refine (le_of_eq (congrArg _ ?_)).trans (R.trans ((le_of_eq ?_).trans o))
  · rw [← P, show (-861 + 1715 * (2000 / 343 * u)) / 861 = 10000 / 861 * u - 1 by ring, show (-201 + 400 * (5 * g)) / 201 = 2000 / 201 * g - 1 by ring]
    norm_num
  · rfl

/-- The oscillating region. -/
theorem osc_fin {e : ℝ} (a0 : 0 ≤ a) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e) (hR : Res e (343 / 2000) (1 / 5) p q)
    (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) {P Q ρ σ η ε : ℝ}
    (hP : |P - pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x)| ≤ ρ) (hQ : |Q - pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x)| ≤ σ) (η0 : 0 ≤ η) (h1 : ρ ^ 2 + σ ^ 2 ≤ η ^ 2)
    (h2 : 11402 / 10000 * (η + 2 / 3 * e) ≤ ε) (ψ : ℝ) :
    |rA * √(uN (a ^ 2) x) * (P * Real.cos (thV a (-(Real.pi / 4)) x + ψ) - Q * Real.sin (thV a (-(Real.pi / 4)) x + ψ)) -
        (Real.cos ψ * jV a x - Real.sin ψ * yV a x)| ≤
      ε * (|Real.cos ψ * jV a x - Real.sin ψ * yV a x| + 2 * |Real.cos ψ * jD a x - Real.sin ψ * yD a x|) := by
  have R := osc_rot a0 hp hq he hR hx hN hu hg ψ
  have A := amp_le a0 hx hN hu hg ψ
  have r0 : 0 ≤ rA * √(uN (a ^ 2) x) := mul_nonneg rA_pos.le (Real.sqrt_nonneg _)
  generalize rA * √(uN (a ^ 2) x) = t at *
  generalize pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) = P' at *
  generalize pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) = Q' at *
  generalize Real.cos ψ * jV a x - Real.sin ψ * yV a x = f at *
  generalize |Real.cos ψ * jD a x - Real.sin ψ * yD a x| = d at *
  have cs := Real.sin_sq_add_cos_sq (thV a (-(Real.pi / 4)) x + ψ)
  generalize Real.cos (thV a (-(Real.pi / 4)) x + ψ) = c at *
  generalize Real.sin (thV a (-(Real.pi / 4)) x + ψ) = s at *
  have k : |(P - P') * c - (Q - Q') * s| ≤ η := by
    refine abs_le_of_sq_le_sq ?_ η0
    have a1 := sq_le_sq' (by linarith only [(abs_le.1 hP).1]) (abs_le.1 hP).2
    have a2 := sq_le_sq' (by linarith only [(abs_le.1 hQ).1]) (abs_le.1 hQ).2
    have : ((P - P') * c - (Q - Q') * s) ^ 2 = ((P - P') ^ 2 + (Q - Q') ^ 2) * (s ^ 2 + c ^ 2) - ((P - P') * s + (Q - Q') * c) ^ 2 := by ring
    rw [this, cs]
    linarith only [a1, a2, h1, sq_nonneg ((P - P') * s + (Q - Q') * c)]
  rw [show t * (P * c - Q * s) - f = t * ((P - P') * c - (Q - Q') * s) + (t * (P' * c - Q' * s) - f) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg r0]
  have k1 := mul_le_mul_of_nonneg_left k r0
  have s0 : 0 ≤ η + 2 / 3 * e := by positivity
  have k2 := mul_le_mul_of_nonneg_left A s0
  have F0 : 0 ≤ |f| + 2 * d := by
    have := r0.trans A; linarith only [this]
  have k3 := mul_le_mul_of_nonneg_right h2 F0
  linarith only [R, k1, k2, k3]

end Mathri.Special.BesselJV
