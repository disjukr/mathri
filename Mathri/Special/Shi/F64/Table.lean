/-
The two tables that the binary64 `shi` loads: the 144 rows of `Data` in 128 and 16.
-/
module

public import Mathri.Special.Shi.F64.Data
public import Mathri.Special.Shi.F64.Body
public import Mathri.Special.F64.RowSame

@[expose] public section

namespace Mathri.Special.Shi.F64.Table

open Mathri.Erf Mathri.Special.F64.LogRow

set_option maxRecDepth 100000

/-- The rows below 19.875. -/
def lo : List (BitVec 64) := Data.T.take 2048

/-- Those from there to 22 (9), and those of the factor for large `x` (7). -/
def hi : List (BitVec 64) := Data.T.drop 2048

private theorem len : Data.T.length = 2304 := by decide +kernel

private theorem parts : lo ++ hi = Data.T := List.take_append_drop _ _

theorem same : Shi.F64.Split Data.T lo hi := by
  have l1 : lo.length = 2048 := by unfold lo; rw [List.length_take, len]; rfl
  have l2 : hi.length = 256 := by unfold hi; rw [List.length_drop, len]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h := rowSame_mid (A := lo) (B := []) (C := hi) (m := 0) (j := j) rfl (by omega) (by omega)
    rw [Nat.zero_add, List.nil_append, parts] at h
    exact h.symm
  · have h := rowSame_mid (A := hi) (B := lo) (C := []) (m := 128) (j := j) l1 (by omega) (by omega)
    rw [List.append_nil, parts] at h
    exact h.symm

end Mathri.Special.Shi.F64.Table
