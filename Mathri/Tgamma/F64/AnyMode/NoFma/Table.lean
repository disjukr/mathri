/-
What the quick kernel of `tgamma` without FMA needs of a row of its table (`tgMOK_all`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.TableA
import Mathri.Tgamma.F64.AnyMode.NoFma.TableB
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

theorem tgMOK_all (i : ℕ) (hi : i < 64) : tgMOK i = true := by
  have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨
      i / 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · have := ok0 (i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at this
  · have := ok1 (i - 8) (by omega)
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := ok2 (i - 16) (by omega)
    rwa [show 16 + (i - 16) = i by omega] at this
  · have := ok3 (i - 24) (by omega)
    rwa [show 24 + (i - 24) = i by omega] at this
  · have := ok4 (i - 32) (by omega)
    rwa [show 32 + (i - 32) = i by omega] at this
  · have := ok5 (i - 40) (by omega)
    rwa [show 40 + (i - 40) = i by omega] at this
  · have := ok6 (i - 48) (by omega)
    rwa [show 48 + (i - 48) = i by omega] at this
  · have := ok7 (i - 56) (by omega)
    rwa [show 56 + (i - 56) = i by omega] at this

end Mathri.Tgamma.F64.AnyMode.NoFma
