/-
The table that the binary64 `si` loads: the 80 rows of `Data` and the 34 of the auxiliary functions (`Mathri.Special.Si.F64.DataFG`),
filled up to 128.
-/
module

public import Mathri.Special.Si.F64.Data
public import Mathri.Special.Si.F64.FarRow

@[expose] public section

namespace Mathri.Special.Si.F64.Table

open Mathri.Erf Mathri.Special.F64.LogRow

set_option maxRecDepth 100000

/-- The rows of `Si` between `1/4` and `8` (80), those of `x·f(x)` (17) and those of `x·g(x)` (17). -/
def T : List (BitVec 64) := Data.T ++ (Mathri.Special.Si.F64.DataFG.T ++ List.replicate 224 0)

private theorem len : Data.T.length = 1280 := by decide +kernel

private theorem lenFG : Mathri.Special.Si.F64.DataFG.T.length = 544 := by decide +kernel

theorem same : ∀ j < 80, RowSame T Data.T j j := fun j hj => by
  have h := rowSame_mid (A := Data.T) (B := []) (C := Mathri.Special.Si.F64.DataFG.T ++ List.replicate 224 0) (m := 0) (j := j) rfl
    (by rw [len]; omega) (by omega)
  rwa [Nat.zero_add] at h

theorem fg : Mathri.Special.Si.F64.FGIn T := fun _ hk =>
  rowSame_mid (A := Mathri.Special.Si.F64.DataFG.T) (B := Data.T) (C := List.replicate 224 0) (m := 80) len (by rw [lenFG]; omega) (by omega)

end Mathri.Special.Si.F64.Table
