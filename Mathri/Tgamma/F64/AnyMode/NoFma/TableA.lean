/-
The condition on the rows of the table (`tgMOK`), and the first half of them.
-/
module

public import Mathri.Tgamma.F64.QuickIR
public import Mathri.Lgamma.F64.QuickData
public import Mathri.Lgamma.F64.QuickCheck

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma Mathri.Tgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.QuickData (tgT)

set_option maxRecDepth 10000

/-! ## The table -/

/-- What the kernel needs of the row beyond the checks of the round-to-nearest kernel. -/
def tgMOK (i : ℕ) : Bool :=
  let ws := row16 tgT 16 (BitVec.ofNat 32 i)
  let E := dq (ws.getD 13 0)
  isFinW (ws.getD 13 0) && decide (1 / 2 ^ 63 ≤ E) && decide (E ≤ 1 / (3 * 2 ^ 56)) &&
    decide (|dq (ws.getD 0 0)| ≤ 2 ^ 20) && decide (|dq (ws.getD 2 0)| ≤ 2 ^ 20) &&
    decide ((qU (row16 tgT 13 (BitVec.ofNat 32 i))).sum ≤ 2 ^ 20) &&
    decide (dq (ws.getD 2 0) = 0 ∨ 1 / 2 ^ 400 ≤ |dq (ws.getD 2 0)|)

theorem ok0 : ∀ i < 8, tgMOK (0 + i) = true := by decide +kernel
theorem ok1 : ∀ i < 8, tgMOK (8 + i) = true := by decide +kernel
theorem ok2 : ∀ i < 8, tgMOK (16 + i) = true := by decide +kernel
theorem ok3 : ∀ i < 8, tgMOK (24 + i) = true := by decide +kernel
theorem ok4 : ∀ i < 8, tgMOK (32 + i) = true := by decide +kernel
end Mathri.Tgamma.F64.AnyMode.NoFma
