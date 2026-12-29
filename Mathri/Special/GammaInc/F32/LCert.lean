/-
`L(a) = log(Γ(1 + a))/a` on `(0, 1]` by the polynomial of the words `wL`, within `2^-36`: `lpoly_near`, from its cells. The cells are kernel certificates in
modules of their own, for which the exception to the 10 s of compile time applies.
-/
module

public import Mathri.Special.GammaInc.F32.Coef
public import Mathri.Erf.F32.Poly
import Mathri.Special.GammaInc.F32.LCell0
import Mathri.Special.GammaInc.F32.LCell1
import Mathri.Special.GammaInc.F32.LCell2
import Mathri.Special.GammaInc.F32.LCell3

@[expose] public section

namespace Mathri.Special.GammaInc.F32

open Mathri.Real FloatLib.Numerics Data
open Mathri.Erf (dq)

/-- **The polynomial for `log(Γ(1 + a))/a`.** -/
theorem lpoly_near {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) : |Real.log (Real.Gamma (1 + a)) - a * pv (wL.map dq) a| ≤ 1 / 2 ^ 36 * a := by
  rcases le_or_gt a (1 / 256) with g0 | g0
  · exact lcell0 lc0 h0 g0
  · rcases le_or_gt a (1 / 4) with g6 | g6
    · rcases le_or_gt a (1 / 32) with g3 | g3
      · rcases le_or_gt a (1 / 128) with g1 | g1
        · exact lcell lc1 (by push_cast; linarith only [g0]) (by push_cast; linarith only [g1])
        · rcases le_or_gt a (1 / 64) with g2 | g2
          · exact lcell lc2 (by push_cast; linarith only [g1]) (by push_cast; linarith only [g2])
          · exact lcell lc3 (by push_cast; linarith only [g2]) (by push_cast; linarith only [g3])
      · rcases le_or_gt a (1 / 16) with g4 | g4
        · exact lcell lc4 (by push_cast; linarith only [g3]) (by push_cast; linarith only [g4])
        · rcases le_or_gt a (1 / 8) with g5 | g5
          · exact lcell lc5 (by push_cast; linarith only [g4]) (by push_cast; linarith only [g5])
          · exact lcell lc6 (by push_cast; linarith only [g5]) (by push_cast; linarith only [g6])
    · rcases le_or_gt a (5 / 8) with g9 | g9
      · rcases le_or_gt a (3 / 8) with g7 | g7
        · exact lcell lc7 (by push_cast; linarith only [g6]) (by push_cast; linarith only [g7])
        · rcases le_or_gt a (1 / 2) with g8 | g8
          · exact lcell lc8 (by push_cast; linarith only [g7]) (by push_cast; linarith only [g8])
          · exact lcell lc9 (by push_cast; linarith only [g8]) (by push_cast; linarith only [g9])
      · rcases le_or_gt a (3 / 4) with g10 | g10
        · exact lcell lc10 (by push_cast; linarith only [g9]) (by push_cast; linarith only [g10])
        · rcases le_or_gt a (7 / 8) with g11 | g11
          · exact lcell lc11 (by push_cast; linarith only [g10]) (by push_cast; linarith only [g11])
          · exact lcell lc12 (by push_cast; linarith only [g11]) (by push_cast; linarith only [h1])

end Mathri.Special.GammaInc.F32
