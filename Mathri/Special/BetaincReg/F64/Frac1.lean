/-
Fraction 1 as a start of the recurrence in `B` (`fr1_on`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1P
public import Mathri.Special.BetaincReg.F64.KerM
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **Fraction 1 as a start.** -/
theorem fr1_on (b : Bool) : StOn (fun β _ a _ yA x _ => fr1P b β a x yA) (694 / 100) 1505 fun _ _ => 448 / 100 := by
  intro β R l ap y yA x A X fβ β0 β1 A8 A1 ha na _ _ _ _ hx nx hw nw X0 X1 _ _ _ r0 r1
  have x1 : 0 < 1 + X := by linarith only [X0]
  unfold rR0 at r0 r1
  rw [le_div_iff₀ x1] at r0
  rw [div_le_iff₀ x1] at r1
  have W1 : (1 - X) * A ≤ 1606 := by
    unfold lm at r1
    have := mul_nonneg (show 0 ≤ 1 - X by linarith only [X1]) β0.le
    linarith only [r1, this, X1, X0]
  obtain ⟨p1, p2, Q, hQ, q0, q1, h0, h⟩ := fr1P_ok b A8 A1 fβ β0 β1 ha na hx nx hw nw X0 X1 (by linarith only [r0, X0])
      (by linarith only [W1, show (1606 : ℝ) ≤ 2 ^ 11 by norm_num])
  have h9 : bPhi A (val β) X * Q ≤ 2 * 32 := mul_le_mul p2 q1 (by linarith only [q0]) (by norm_num)
  refine ⟨4, 32, 2 ^ 11, ⟨⟨Q, bPhi A (val β) X * Q, Dw.mono hQ (by norm_num), h, ?_, q1, ?_, ?_, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, le_rfl, ?_⟩ <;> norm_num <;> linarith

end Mathri.Special.BetaincReg.F64
