/-
The kernel's checks of the table of `1/Γ` (`Mathri.Special.BetaincReg.F32.RgCell`), on cells of `1/8`.
-/
module

public import Mathri.Special.BetaincReg.F32.RgCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.Real
open Mathri.Erf (dq)

private theorem c0 : rgCell (1 / 16) (1 / 16) = true := by decide +kernel
private theorem c1 : rgCell (3 / 16) (1 / 16) = true := by decide +kernel
private theorem c2 : rgCell (5 / 16) (1 / 16) = true := by decide +kernel
private theorem c3 : rgCell (7 / 16) (1 / 16) = true := by decide +kernel
private theorem c4 : rgCell (9 / 16) (1 / 16) = true := by decide +kernel
private theorem c5 : rgCell (11 / 16) (1 / 16) = true := by decide +kernel
private theorem c6 : rgCell (13 / 16) (1 / 16) = true := by decide +kernel
private theorem c7 : rgCell (15 / 16) (1 / 16) = true := by decide +kernel

/-- **`1/Γ(1+z)`, `z = i + f`.** -/
theorem rg_near {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) {i : ℕ} (hi : i < 9) :
    |pv ((wR.getD i []).map dq) (2 * f - 1) * Real.Gamma (1 + i + f) - 1| ≤ 1 / 2 ^ 34 := by
  have key : ∀ {k : ℚ}, rgCell k (1 / 16) = true → (k : ℝ) - 1 / 16 ≤ f → f ≤ k + 1 / 16 →
      |pv ((wR.getD i []).map dq) (2 * f - 1) * Real.Gamma (1 + i + f) - 1| ≤ 1 / 2 ^ 34 := fun h l u =>
    rg_cell h h0 h1 (by rw [abs_le]; push_cast; constructor <;> linarith only [l, u]) hi
  rcases le_total f (1 / 2) with a | a
  · rcases le_total f (1 / 4) with b | b
    · rcases le_total f (1 / 8) with c | c
      · exact key c0 (by push_cast; linarith only [h0]) (by push_cast; linarith only [c])
      · exact key c1 (by push_cast; linarith only [c]) (by push_cast; linarith only [b])
    · rcases le_total f (3 / 8) with c | c
      · exact key c2 (by push_cast; linarith only [b]) (by push_cast; linarith only [c])
      · exact key c3 (by push_cast; linarith only [c]) (by push_cast; linarith only [a])
  · rcases le_total f (3 / 4) with b | b
    · rcases le_total f (5 / 8) with c | c
      · exact key c4 (by push_cast; linarith only [a]) (by push_cast; linarith only [c])
      · exact key c5 (by push_cast; linarith only [c]) (by push_cast; linarith only [b])
    · rcases le_total f (7 / 8) with c | c
      · exact key c6 (by push_cast; linarith only [b]) (by push_cast; linarith only [c])
      · exact key c7 (by push_cast; linarith only [c]) (by push_cast; linarith only [h1])

end Mathri.Special.BetaincReg.F32
