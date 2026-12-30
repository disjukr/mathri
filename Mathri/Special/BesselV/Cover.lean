/-
Covers by boxes: `chn`, the intervals `[r, r + 1]/B` of a column, one after another, and the columns `[l, l + 1]/A` themselves.
-/
module

public import Mathri.Special.BesselV.Pol
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselV

/-- Each interval starts at most where the one before ends; the first one at most at `y`. -/
def chn : ℚ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | y, (r, B) :: L => decide (0 < B ∧ (r : ℚ) ≤ B * y) && chn ((r + 1) / B) L

/-- The end of the last interval. -/
def fin : ℚ → List (ℤ × ℤ) → ℚ
  | y, [] => y
  | _, (r, B) :: L => fin ((r + 1) / B) L

theorem chn_spec : ∀ (L : List (ℤ × ℤ)) (y : ℚ) (t : ℝ), chn y L = true → (y : ℝ) < t ∨ (y : ℝ) ≤ t ∧ L ≠ [] → t ≤ fin y L →
    ∃ q ∈ L, 0 < q.2 ∧ (q.1 : ℝ) ≤ q.2 * t ∧ q.2 * t ≤ q.1 + 1
  | [], y, t, _, h1, h2 => by
    rcases h1 with h | h
    · exact absurd h2 (not_le.2 h)
    · exact absurd rfl h.2
  | (r, B) :: L, y, t, h, h1, h2 => by
    rw [chn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hB, hr⟩, h⟩ := h
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    have hr' : (r : ℝ) ≤ B * y := by exact_mod_cast hr
    have hy : (y : ℝ) ≤ t := h1.elim le_of_lt And.left
    rcases le_or_gt (B * t) (r + 1) with ht | ht
    · exact ⟨(r, B), List.mem_cons_self, hB, hr'.trans (mul_le_mul_of_nonneg_left hy hB'.le), ht⟩
    · obtain ⟨q, hq, h3⟩ := chn_spec L _ t h (.inl (by push_cast; rwa [div_lt_iff₀' hB'])) h2
      exact ⟨q, List.mem_cons_of_mem _ hq, h3⟩

/-- `colsOK` in parts. -/
theorem colsOK_append {n m : ℕ} {L L' : List (ℤ × ℤ × List (ℤ × ℤ))} {M : List (List ℤ)} (h : colsOK n m L M = true)
    (h' : colsOK n m L' M = true) : colsOK n m (L ++ L') M = true := by
  rw [colsOK, BesselN.force2_eq, Mathri.Poly.forceN_eq, BesselN.force2_eq] at *
  rw [List.all_append, h, h']; rfl

/-- The columns as intervals. -/
def colI (L : List (ℤ × ℤ × List (ℤ × ℤ))) : List (ℤ × ℤ) := L.map fun c => (c.1, c.2.1)

/-- The box of a point: the columns from `a = lo` on, and in the column from `lb l A`; `up` tells that no point is above the end. -/
theorem cover_spec {L : List (ℤ × ℤ × List (ℤ × ℤ))} {lo : ℚ} {lb : ℤ → ℤ → ℚ} {a b : ℝ} (h : chn lo (colI L) = true) (hL : L ≠ [])
    (h2 : (L.all fun c => chn (lb c.1 c.2.1) c.2.2 && !c.2.2.isEmpty) = true) (a0 : (lo : ℝ) ≤ a) (a1 : a ≤ fin lo (colI L))
    (hb : ∀ c ∈ L, 0 < c.2.1 → (c.1 : ℝ) ≤ c.2.1 * a → c.2.1 * a ≤ c.1 + 1 → (lb c.1 c.2.1 : ℝ) ≤ b ∧ b ≤ fin (lb c.1 c.2.1) c.2.2) :
    ∃ c ∈ L, ∃ q ∈ c.2.2, ((c.1 : ℝ) ≤ c.2.1 * a ∧ c.2.1 * a ≤ c.1 + 1) ∧ (q.1 : ℝ) ≤ q.2 * b ∧ q.2 * b ≤ q.1 + 1 := by
  obtain ⟨z, hz, z0, z1, z2⟩ := chn_spec _ lo a h (.inr ⟨a0, by simpa [colI] using hL⟩) a1
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  have h3 := List.all_eq_true.1 h2 c hc
  rw [Bool.and_eq_true] at h3
  obtain ⟨b0, b1⟩ := hb c hc z0 z1 z2
  obtain ⟨q, hq, -, q1, q2⟩ := chn_spec _ _ b h3.1 (.inr ⟨b0, by simpa using h3.2⟩) b1
  exact ⟨c, hc, q, hq, ⟨z1, z2⟩, q1, q2⟩

end Mathri.Special.BesselV
