/-
The second half of the rows (`tgMOK`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.TableA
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

theorem ok5 : ∀ i < 8, tgMOK (40 + i) = true := by decide +kernel
theorem ok6 : ∀ i < 8, tgMOK (48 + i) = true := by decide +kernel
theorem ok7 : ∀ i < 8, tgMOK (56 + i) = true := by decide +kernel

end Mathri.Tgamma.F64.AnyMode.NoFma
