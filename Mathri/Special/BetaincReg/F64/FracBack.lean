/-
The convergents of the fraction from the last term backwards (`frac_back`).
-/
module

public import Mathri.Special.BetaincReg.Frac
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

variable {a b x : ℝ} {S : ℕ → ℝ}

private theorem back {n : ℕ} (y0 y1 : ℝ) (h0 : S (n + 1) = bt a b x (n + 1 : ℕ)) (h : ∀ k ≤ n, S k = bt a b x k + al a b x (k + 1 : ℕ) / S (k + 1))
    (hS : ∀ k, 1 ≤ k → k ≤ n + 1 → S k ≠ 0) : ∀ i ≤ n, ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ y0 y1 : ℝ, rc a b x y0 y1 (n + 2) =
      ρ * (S (n + 1 - i) * rc a b x y0 y1 (n + 1 - i) + al a b x (n + 1 - i : ℕ) * rc a b x y0 y1 (n - i))
  | 0, _ => ⟨1, one_ne_zero, fun y0 y1 => by simp only [Nat.sub_zero]; rw [rc, h0]; push_cast; ring⟩
  | i + 1, hi => by
    obtain ⟨ρ, r0, e⟩ := back y0 y1 h0 h hS i (by omega)
    obtain ⟨j, hj⟩ : ∃ j, n = i + 1 + j := ⟨n - (i + 1), by omega⟩
    have e1 : n + 1 - i = j + 2 := by omega
    have e2 : n - i = j + 1 := by omega
    have e3 : n + 1 - (i + 1) = j + 1 := by omega
    have e4 : n - (i + 1) = j := by omega
    rw [e1, e2] at e
    rw [e3, e4]
    have s2 := hS (j + 2) (by omega) (by omega)
    refine ⟨ρ * S (j + 2), mul_ne_zero r0 s2, fun y0 y1 => ?_⟩
    rw [e y0 y1, rc, h (j + 1) (by omega)]
    push_cast
    field_simp
    ring_nf

/-- **The convergent as a tail.** -/
theorem frac_back {n : ℕ} (h0 : S (n + 1) = bt a b x (n + 1 : ℕ)) (h : ∀ k ≤ n, S k = bt a b x k + al a b x (k + 1 : ℕ) / S (k + 1))
    (hS : ∀ k, 1 ≤ k → k ≤ n + 1 → S k ≠ 0) : qn a b x (n + 2) = S 0 * pn a b x (n + 2) := by
  obtain ⟨ρ, -, e⟩ := back (S := S) 0 0 h0 h hS n le_rfl
  have e1 : n + 1 - n = 1 := by omega
  rw [e1, Nat.sub_self] at e
  have s1 := hS 1 le_rfl (by omega)
  unfold qn pn
  rw [e, e, rc, rc, rc, rc, h 0 (by omega)]
  push_cast
  field_simp
  ring

end Mathri.Special.BetaincReg.F64
