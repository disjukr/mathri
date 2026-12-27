/-
The rows 3 … 7 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows0

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd3 : rowDD Data.T 3 Cert.c3 = true := by decide +kernel
theorem dd4 : rowDD Data.T 4 Cert.c4 = true := by decide +kernel
theorem dd5 : rowDD Data.T 5 Cert.c5 = true := by decide +kernel
theorem dd6 : rowDD Data.T 6 Cert.c6 = true := by decide +kernel
theorem dd7 : rowDD Data.T 7 Cert.c7 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
