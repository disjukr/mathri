/-
The terms of high degree in each row of the table of `tgamma`'s quick kernel, decided row by row.
-/
module

public import Mathri.Tgamma.F64.Quick
public import Mathri.Lgamma.F64.QuickData

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.Lgamma Mathri.Tgamma
open Mathri.Erf (dq)
open Mathri.Lgamma.F64.QuickData (tgT)

set_option maxRecDepth 10000

set_option exponentiation.threshold 2000

/-- The terms above `z⁷` of a row's polynomial are far below the others. -/
def hiOK (i : ℕ) : Bool :=
  let u := qU (row16 tgT 13 (BitVec.ofNat 32 i))
  decide (1000 * (qS (1 / 64) (u.drop 4) / 64 ^ 4) ≤ qS (1 / 64) u)

theorem hi_all : ∀ i < 64, hiOK i = true := by decide +kernel

end Mathri.Tgamma.F64.AnyMode.NoFma
