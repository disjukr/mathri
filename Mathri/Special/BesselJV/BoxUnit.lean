/-
`|p| ≤ r` on the unit square, by the packed boxes (`bxU`).
-/
module

public import Mathri.Special.BesselJV.SmallBox
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

/-- `|p| ≤ r` for `a`, `b` in `[0, 1]`, on the cells of the edges `E/D` of `a` and `S/D` of `b`; rows of `m + 1` entries. -/
def bxU (m : ℕ) (D : ℤ) (S E : List ℤ) (r : ℕ) (M : List (List ℤ)) : Bool :=
  decide (0 < D ∧ 2 ≤ S.length ∧ 2 ≤ E.length ∧ S.getD 0 0 = 0 ∧ E.getD 0 0 = 0 ∧ S.getD (S.length - 1) 0 = D ∧ E.getD (E.length - 1) 0 = D) &&
    bxG m D S E (List.replicate S.length (List.replicate E.length r)) M

private theorem rAt_rep {n m r i j : ℕ} (hi : i < n) (hj : j < m) : rAt (List.replicate n (List.replicate m r)) i j = r := by
  simp [rAt, List.getD, hi, hj]

theorem bxU_spec {m : ℕ} {D : ℤ} {S E : List ℤ} {r : ℕ} {M : List (List ℤ)} (h : bxU m D S E r M = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) : |ev2 a b M| ≤ r := by
  rw [bxU, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨D0, S2, E2, s0, e0, s1, e1⟩, h⟩ := h
  have D0' : (0 : ℝ) < D := by exact_mod_cast D0
  have cell : ∀ (L : List ℤ) (x : ℝ), 2 ≤ L.length → L.getD 0 0 = 0 → L.getD (L.length - 1) 0 = D → 0 ≤ x → x ≤ 1 →
      ∃ j, j + 1 < L.length ∧ (L.getD j 0 : ℝ) ≤ D * x ∧ D * x ≤ (L.getD (j + 1) 0 : ℤ) := fun L x l l0 l1 x0 x1 =>
    cell_of (L.length - 2) (by omega) (by rw [l0, Int.cast_zero]; positivity)
      (by rw [show L.length - 2 + 1 = L.length - 1 by omega, l1]; exact mul_le_of_le_one_right D0'.le x1)
  obtain ⟨i, hi, i0, i1⟩ := cell S b S2 s0 s1 b0 b1
  obtain ⟨j, hj, j0, j1⟩ := cell E a E2 e0 e1 a0 a1
  have := bxG_spec h D0 hi hj j0 j1 i0 i1
  rwa [rAt_rep (by omega) (by omega)] at this

end Mathri.Special.BesselJV
