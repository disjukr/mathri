/-
The checks of a row and of the center of `erfinv` for the programs run in the caller's mode: the
errors of the certificates of `Mathri.Special.Erfinv.F64.Cert`, added up again with the roundings
of every mode and the smaller error of the two-word logarithm.
-/
module

public import Mathri.Special.Erfinv.F64.Kernel

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv Mathri.F64 Mathri.Real
open Mathri.Exp10m1 (hornerE hornerB)
open Mathri.Erf (dq)

set_option exponentiation.threshold 2000

/-- The roundings of `polyK` but the last, in any mode. -/
def polyEm (r : ℚ) (cs : List ℚ) : ℚ :=
  r * hornerE r cs + r * (hornerB r cs + hornerE r cs) / 2 ^ 52 + 1 / 2 ^ 900

/-- The error of the row `i` before the last sum, with the argument `v` within `δ`, is at most
`K·2^-53` relatively. -/
def rowOKm (T : List (BitVec 64)) (i : ℕ) (e : TCell) (δ K : ℚ) : Bool :=
  let cs := dq (tw T i 2) :: (rowW T i).map dq
  let E := 4 * (e.a + (e.b + 5 * e.L))
  decide (E + pabs (padd e.P (psmul (-1) cs)) e.r + plip e.P e.r * δ +
    polyEm e.r ((rowW T i).map dq) ≤ K / 2 ^ 53 * (plow e.P e.r - E))

/-- `v` from a two-word `σ`. -/
def rowDD (T : List (BitVec 64)) (i : ℕ) (e : TCell) : Bool :=
  rowOKm T i e ((e.C + e.r) / 2 ^ 54 + 2 / 2 ^ 54) (14 / 10)

/-- The checks of the center's words, in any mode. -/
def cenOKm (Z : List ℕ) (e : CCell) : Bool :=
  let S := pshift e.R (1 / 8)
  let cs := dq (Z.getD 0 0) :: (Z.drop 1).map dq
  let R : ℚ := cR
  let B := hornerB R ((Z.drop 1).map dq) + hornerE R ((Z.drop 1).map dq)
  let w := 7 * (e.b + 5 * e.L)
  decide (pabs (padd S (psmul (-1) cs)) (1 / 8) + plip cs cR * (8 / 10 / 2 ^ 53) +
    R * hornerE R ((Z.drop 1).map dq) + 6 * (R * B) / 2 ^ 52 + 1 / 2 ^ 60 + w ≤ 12 / 10 / 2 ^ 53)

end Mathri.Special.Erfinv.F64.AnyMode
