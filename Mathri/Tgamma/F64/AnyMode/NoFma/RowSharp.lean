/-
The sharper bound of each row of the table of `tgamma`'s quick kernel (`Mathri.Tgamma.F64.AnyMode.NoFma.kM_spec'`),
decided row by row.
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

/-- In each row, the error of the cell and of the quotient stays below `2.18 E_i`. -/
def shOK (i : ℕ) : Bool :=
  let ws := row16 tgT 13 (BitVec.ofNat 32 i)
  let E := dq ((row16 tgT 16 (BitVec.ofNat 32 i)).getD 13 0)
  let h := |dq (ws.getD 0 0)| - qVar ws
  decide ((E + 8 / 5 * (qErr ws / h) * (1 + 1 / 2 ^ 40) + 32 / 10 * (qLow ws / h) / 2 ^ 53 +
    1 / 2 ^ 90) * (103 / 100) ≤ 218 / 100 * E)

theorem sh_all : ∀ i < 64, shOK i = true := by decide +kernel

theorem sh_row {i : ℕ} (hi : i < 64) :
    let ws := row16 tgT 13 (BitVec.ofNat 32 i)
    let E := dq ((row16 tgT 16 (BitVec.ofNat 32 i)).getD 13 0)
    let h := |dq (ws.getD 0 0)| - qVar ws
    (E + 8 / 5 * (qErr ws / h) * (1 + 1 / 2 ^ 40) + 32 / 10 * (qLow ws / h) / 2 ^ 53 + 1 / 2 ^ 90) *
      (103 / 100) ≤ 218 / 100 * E :=
  of_decide_eq_true (sh_all i hi)

end Mathri.Tgamma.F64.AnyMode.NoFma
