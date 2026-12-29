/-
What the inequalities of a cell (`numOK`) say in reals (`num_spec`).
-/
module

public import Mathri.Special.BesselN.F32.RowsCell

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselK Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

theorem div_near (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ b0]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) hb).le.trans (by rw [Nat.add_mul, one_mul])

/-- `numOK` in reals, in units of `U = 2^-P`. -/
theorem num_spec {n P s yY : ℕ} {E : Er} {hi cg rg ce re a b : ℕ} (h : numOK n P s yY E hi cg rg ce re a b = true) :
    let mg : ℝ := cg + (rg + E.dA)
    let m : ℝ := max mg (ce + (re + E.dE))
    let al : ℝ := a + E.dA + E.rG
    2 ^ 27 * (al + (mg + al) / 2 ^ 46) ≤ max 0 ((cg : ℝ) - (rg + E.dA)) + max 0 ((ce : ℝ) - (re + E.dE)) ∧
    2 ^ 27 * (3 * max ((hi / 2 ^ s : ℝ) ^ n * yY) 1 * (m * (al + 17 * (mg + al) / 2 ^ 36)) +
      (m * ((b + E.dH) / 2 ^ 65) + 11 / 7 * (m * E.rH))) ≤ 2 ^ P * 2 ^ P := by
  intro mg m al
  simp only [numOK, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have d1 := div_near (cg + (rg + E.dA) + (a + E.dA + E.rG)) (2 ^ 46) (by positivity)
  have d2 := div_near (17 * (cg + (rg + E.dA) + (a + E.dA + E.rG))) (2 ^ 36) (by positivity)
  have d3 := div_near (b + E.dH) (2 ^ 65) (by positivity)
  have d4 := div_near (11 * (max (cg + (rg + E.dA)) (ce + (re + E.dE)) * E.rH)) 7 (by norm_num)
  have sub : ∀ x y : ℕ, ((x - y : ℕ) : ℝ) = max (0 : ℝ) ((x : ℝ) - y) := fun x y => by
    rcases le_total y x with h | h
    · have h' : (0 : ℝ) ≤ (x : ℝ) - y := sub_nonneg.2 (by exact_mod_cast h)
      rw [Nat.cast_sub h, max_eq_right h']
    · have h' : (x : ℝ) - y ≤ 0 := sub_nonpos.2 (by exact_mod_cast h)
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left h']
  have em : ((max (cg + (rg + E.dA)) (ce + (re + E.dE)) : ℕ) : ℝ) = m := by rw [Nat.cast_max]; push_cast; rfl
  have m0 : 0 ≤ m := by rw [← em]; exact Nat.cast_nonneg _
  constructor
  · rw [Nat.cast_add (cg - _), sub, sub] at h1'
    push_cast at h1' d1
    refine le_trans ?_ h1'
    have k : al + (mg + al) / 2 ^ 46 ≤ a + E.dA + E.rG + ((cg + (rg + E.dA) + (a + E.dA + E.rG)) / 2 ^ 46 : ℕ) + 1 := by
      linarith only [d1]
    linarith only [k]
  · have eZ : ((max (hi ^ n * yY) (2 ^ (s * n)) : ℕ) : ℝ) = 2 ^ (s * n) * max ((hi / 2 ^ s : ℝ) ^ n * yY) 1 := by
      rw [mul_max_of_nonneg _ _ (by positivity), Nat.cast_max, div_pow, ← pow_mul]; push_cast
      rw [mul_one]; congr 1; field_simp
    simp only [Nat.cast_mul, Nat.cast_add, eZ, em, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] at h2' d2 d3 d4
    set Z := max ((hi / 2 ^ s : ℝ) ^ n * yY) 1
    have Z0 : 0 ≤ Z := zero_le_one.trans (le_max_right _ _)
    have S0 : (0 : ℝ) < 2 ^ (s * n) := by positivity
    have k1 : m * (al + 17 * (mg + al) / 2 ^ 36) ≤ m * (al + ((17 * (cg + (rg + E.dA) + (a + E.dA + E.rG)) / 2 ^ 36 : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [d2]) m0
    have k2 : m * ((b + E.dH) / 2 ^ 65) ≤ m * (((b + E.dH) / 2 ^ 65 : ℕ) + 1) := mul_le_mul_of_nonneg_left d3 m0
    have k3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 3 * Z)
    have k4 : 11 / 7 * (m * E.rH) ≤ ((11 * (max (cg + (rg + E.dA)) (ce + (re + E.dE)) * E.rH) / 7 : ℕ) : ℝ) + 1 := by
      linarith only [d4]
    refine le_of_mul_le_mul_left ?_ S0
    refine le_trans ?_ (h2'.trans (le_of_eq (by rw [mul_comm 2 P, pow_mul, sq]; ring)))
    have k5 := mul_le_mul_of_nonneg_left (add_le_add k3 (add_le_add k2 k4)) (by positivity : (0 : ℝ) ≤ 2 ^ (s * n) * 2 ^ 27)
    calc _ = _ := by ring
      _ ≤ _ := k5
      _ = _ := by ring

end Mathri.Special.BesselN.F32
