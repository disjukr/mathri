/-
Lommel's formula amplifies little enough (`Amp`) at every `x ≤ 55/2` where the program uses it: from `XJ n/16` on for `J_n`, from `XY n/16` on
for `Y_n` (`amp_j`, `amp_y`), by the check of `Mathri.Special.BesselN.F64.Lom` on 216 cells.
-/
module

public import Mathri.Special.BesselN.F64.LomCell
import Mathri.Special.BesselN.F64.Cert.LomJ
import Mathri.Special.BesselN.F64.Cert.LomY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselJ Mathri.Special.Ball

private theorem pi_ok : piOK 80 t2B = true := by decide +kernel

/-- `ampA` of the cell of `x`. -/
noncomputable def ampX (x : ℝ) : ℕ := if x < 13 / 2 then 346 else if x < 12 then 254 else 182

/-- The cell of `x`. -/
private theorem cell {X : ℕ} {x : ℝ} (h0 : (X : ℝ) / 16 ≤ x) (hX : 12 ≤ X) (h1 : x ≤ 55 / 2) :
    ∃ j < 216, X < 2 * j + 13 + 1 ∧ (((2 * j + 13 : ℕ) : ℝ) - 1) / 16 ≤ x ∧ x ≤ (((2 * j + 13 : ℕ) : ℝ) + 1) / 16 ∧ ampA (2 * j + 13) = ampX x := by
  have h6 : (12 : ℝ) ≤ X := by exact_mod_cast hX
  have p : 0 ≤ (16 * x - 12) / 2 := by linarith only [h0, h6]
  have f0 := Nat.floor_le p
  have f1 := Nat.lt_floor_add_one ((16 * x - 12) / 2)
  set j := ⌊(16 * x - 12) / 2⌋₊
  refine ⟨j, ?_, ?_, ?_, ?_, ?_⟩
  · have : (j : ℝ) < 216 := by linarith only [f0, h1]
    exact_mod_cast this
  · have : (X : ℝ) < 2 * j + 13 + 1 := by linarith only [f1, h0]
    exact_mod_cast this
  · push_cast; linarith only [f0]
  · push_cast; linarith only [f1]
  · unfold ampA ampX
    rcases lt_or_ge x (13 / 2) with h | h
    · have : (j : ℝ) < 46 := by linarith only [f0, h]
      have : j < 46 := by exact_mod_cast this
      rw [ite_eq_left h, ite_eq_left (by omega)]
    have : (45 : ℝ) < j := by linarith only [f1, h]
    have : 45 < j := by exact_mod_cast this
    rw [ite_eq_right (not_lt.2 h), ite_eq_right (by omega)]
    rcases lt_or_ge x 12 with h | h
    · have : (j : ℝ) < 90 := by linarith only [f0, h]
      have : j < 90 := by exact_mod_cast this
      rw [ite_eq_left h, ite_eq_left (by omega)]
    · have : (89 : ℝ) < j := by linarith only [f1, h]
      have : 89 < j := by exact_mod_cast this
      rw [ite_eq_right (not_lt.2 h), ite_eq_right (by omega)]

theorem amp_j {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : ℝ} (h0 : (XJ n : ℝ) / 16 ≤ x) (h1 : x ≤ 55 / 2) : Amp (ampX x) (jR 0) (jR 1) n x := by
  obtain ⟨j, hj, hX, x0, x1, eA⟩ := cell h0 (by unfold XJ; omega) h1
  have H := Cert.LomJ.ok j hj
  rw [lomJ, Bool.and_eq_true] at H
  obtain ⟨c, H⟩ := H
  obtain ⟨i0, i1⟩ := cenJ_ok (P := 80) c
  generalize cenJ 80 50 4 (2 * j + 13) = B at H i0 i1
  obtain ⟨F0, F1⟩ := B
  simp only [forceB_eq] at H i0 i1
  have e : n = 2 + (n - 2) := by omega
  have g := goN_spec H (n - 2) (by omega) (by rwa [← e])
  rw [← e] at g
  rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at i0 i1
  rw [← eA]
  exact lomC_ok sol_j g i0 i1 x0 x1

theorem amp_y {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : ℝ} (h0 : (XY n : ℝ) / 16 ≤ x) (h1 : x ≤ 55 / 2) : Amp (ampX x) (yR 0) (yR 1) n x := by
  obtain ⟨j, hj, hX, x0, x1, eA⟩ := cell h0 (by unfold XY; omega) h1
  have H := Cert.LomY.ok j hj
  rw [lomY, Bool.and_eq_true, forceN_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at H
  obtain ⟨c, ⟨h5, h6⟩, H⟩ := H
  obtain ⟨i0, i1⟩ := cenY_ok (P := 80) (N := 50) (Nl := 50) (j := 4) (F32.gB_ok (by norm_num)) (piOK_spec pi_ok) c h5 h6
  generalize cenY 80 50 50 (2 * j + 13).log2 4 (2 * j + 13) (F32.gB 80) t2B = B at H i0 i1
  obtain ⟨F0, F1⟩ := B
  simp only [forceB_eq] at H i0 i1
  have e : n = 2 + (n - 2) := by omega
  have g := goN_spec H (n - 2) (by omega) (by rwa [← e])
  rw [← e] at g
  rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at i0 i1
  rw [← eA]
  exact lomC_ok sol_y g i0 i1 x0 x1

end Mathri.Special.BesselN.F64
