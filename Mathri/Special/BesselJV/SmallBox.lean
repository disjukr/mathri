/-
The cell of a number (`cell_of`), and what the comparison of a table with a certificate needs: a polynomial in affine
arguments against another one (`difM`).
-/
module

public import Mathri.Special.BesselJV.BoxPack
public import Mathri.Special.BesselN.OscRes
public import Mathri.Special.BesselV.F32.Cell
import Mathri.Special.BesselN.F32.OscCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Mathri.Special.BesselV Mathri.Special.BesselV.F32
open Mathri.Poly (force force_eq forceZ forceZ_eq)

/-- The cell of a number. -/
theorem cell_of {E : List ℤ} {y : ℝ} : ∀ n : ℕ, n + 1 < E.length → (E.getD 0 0 : ℝ) ≤ y → y ≤ (E.getD (n + 1) 0 : ℤ) →
    ∃ j, j + 1 < E.length ∧ (E.getD j 0 : ℝ) ≤ y ∧ y ≤ (E.getD (j + 1) 0 : ℤ)
  | 0, h, h0, h1 => ⟨0, h, h0, h1⟩
  | n + 1, h, h0, h1 => by
    rcases le_total y (E.getD (n + 1) 0 : ℤ) with k | k
    · exact cell_of n (by omega) h0 k
    · exact ⟨n + 1, h, k, h1⟩

/-- `cmpD` and `cmp2` with every step evaluated. -/
def cmpDF (q : List ℤ) (D : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => force (cmpDF q D p) fun X => forceZ (c * D ^ p.length) fun c => force (ax c [1] (mul1 q X)) fun r => r

def cmp2F (qa : List (List ℤ)) (A : ℤ) (qb : List ℤ) (B : ℤ) (m : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => force2 (cmp2F qa A qb B m M) fun X => force (pad m r) fun r => force (cmpDF qb B r) fun h => forceZ (A ^ M.length) fun c =>
      force2 (add2 [h.map (c * ·)] (mul2 qa X)) fun R => R

theorem cmpDF_eq (q : List ℤ) (D : ℤ) : ∀ p, cmpDF q D p = cmpD q D p
  | [] => rfl
  | c :: p => by rw [cmpDF, force_eq, forceZ_eq, force_eq, cmpDF_eq q D p, cmpD]

theorem cmp2F_eq (qa : List (List ℤ)) (A : ℤ) (qb : List ℤ) (B : ℤ) (m : ℕ) : ∀ M, cmp2F qa A qb B m M = cmp2 qa A qb B m M
  | [] => rfl
  | r :: M => by rw [cmp2F, force2_eq, force_eq, force_eq, forceZ_eq, force2_eq, cmp2F_eq qa A qb B m M, cmpDF_eq, cmp2]

/-- `A^(n-1)·B^(m-1)·2^120·(N((w₀ + w₁a)/A, (t₀ + t₁b)/B)/2^120 - J(a, b)/2^(120-e))`, `n` the rows of `N`, `m` at least their length. -/
def difM (w₀ w₁ A t₀ t₁ B : ℤ) (m e n k : ℕ) (N J : List (List ℤ)) : List (List ℤ) :=
  forceZ w₀ fun w₀ => forceZ w₁ fun w₁ => forceZ t₀ fun t₀ => forceZ t₁ fun t₁ => forceZ A fun A =>
    force2 (cmp2F [[w₀], [w₁]] A [t₀, t₁] B m N) fun X => forceZ (-(A ^ (N.length - 1) * B ^ (m - 1) * 2 ^ e)) fun c =>
    (ad2 1 (ad2 c X J) (List.replicate n [])).map (cut k)

theorem repl_ev (n : ℕ) (a b : ℝ) : ev2 a b (List.replicate n []) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ev2, ih, ev1]; ring

theorem difM_ev {w₀ w₁ A t₀ t₁ B : ℤ} {m e : ℕ} (n k : ℕ) {N J : List (List ℤ)} (hA : 0 < A) (hB : 0 < B) (hm : 0 < m) (hN : 0 < N.length)
    (l : (N.all fun r => decide (r.length ≤ m)) = true) (he : e ≤ 120) (a b : ℝ) :
    ev2 a b (difM w₀ w₁ A t₀ t₁ B m e n k N J) = (A : ℝ) ^ (N.length - 1) * (B : ℝ) ^ (m - 1) * 2 ^ 120 *
      (ev2 ((w₀ + w₁ * a) / A) ((t₀ + t₁ * b) / B) N / 2 ^ 120 - ev2 a b J / 2 ^ (120 - e)) := by
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have h := cmp2_ev [[w₀], [w₁]] A0.ne' B0.ne' [t₀, t₁] m a b N l
  rw [show ev2 a b [[w₀], [w₁]] = w₀ + w₁ * a by simp only [ev2, ev1]; ring, show ev1 b [t₀, t₁] = t₀ + t₁ * b by simp only [ev1]; ring] at h
  obtain ⟨p, hp⟩ : ∃ p, N.length = p + 1 := ⟨N.length - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have E : ev2 a b (cmp2 [[w₀], [w₁]] A [t₀, t₁] B m N) = (A : ℝ) ^ p * (B : ℝ) ^ q * ev2 ((w₀ + w₁ * a) / A) ((t₀ + t₁ * b) / B) N := by
    rw [hp, hq, pow_succ, pow_succ] at h
    refine mul_left_cancel₀ (mul_pos A0 B0).ne' ?_
    rw [hq, h]; ring
  have t : (2 : ℝ) ^ 120 = 2 ^ e * 2 ^ (120 - e) := by rw [← pow_add]; congr 1; omega
  simp only [difM, forceZ_eq, force2_eq, cmp2F_eq]
  rw [cut2_ev, ad2_ev, repl_ev, ad2_ev, E, hp, hq]
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [t]
  field_simp
  ring

theorem difM_le {w₀ w₁ A t₀ t₁ B : ℤ} {m e : ℕ} {n k : ℕ} {N J : List (List ℤ)} (hA : 0 < A) (hB : 0 < B) (hm : 0 < m) (hN : 0 < N.length)
    (l : (N.all fun r => decide (r.length ≤ m)) = true) (he : e ≤ 120) {a b r : ℝ} (h : |ev2 a b (difM w₀ w₁ A t₀ t₁ B m e n k N J)| ≤ r) :
    |ev2 ((w₀ + w₁ * a) / A) ((t₀ + t₁ * b) / B) N / 2 ^ 120 - ev2 a b J / 2 ^ (120 - e)| ≤
      r / ((A : ℝ) ^ (N.length - 1) * (B : ℝ) ^ (m - 1) * 2 ^ 120) := by
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have F : 0 < (A : ℝ) ^ (N.length - 1) * (B : ℝ) ^ (m - 1) * 2 ^ 120 := by positivity
  rw [difM_ev n k hA hB hm hN l he, abs_mul, abs_of_pos F] at h
  rw [le_div_iff₀ F, mul_comm]
  exact h

end Mathri.Special.BesselJV
