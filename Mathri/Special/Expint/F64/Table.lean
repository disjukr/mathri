/-
The table that the binary64 `expint` and `expint_e1` load: the 178 rows of `Data`, filled up to 256.
-/
module

public import Mathri.Special.Expint.F64.Data
public import Mathri.Special.F64.RowSame

@[expose] public section

namespace Mathri.Special.Expint.F64.Table

open Mathri.Erf Mathri.Special.F64.LogRow

set_option maxRecDepth 100000

/-- The rows of `E₁` (64), those of `Ei` (80), and those of the factors for large `|x|` for `x < 0` and `x > 0` (17 each). -/
def T : List (BitVec 64) := Data.T ++ List.replicate 1248 0

theorem same : ∀ j < 178, RowSame T Data.T j j := fun j hj => by
  have h := rowSame_mid (A := Data.T) (B := []) (C := List.replicate 1248 0) (m := 0) (j := j) rfl
    (by rw [show Data.T.length = 2848 by decide +kernel]; omega) (by omega)
  rwa [Nat.zero_add] at h

end Mathri.Special.Expint.F64.Table
