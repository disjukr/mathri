/-
The rows 64 … 71 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows8

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd64 : rowDD Data.T 64 Cert.c64 = true := by decide +kernel
theorem dd65 : rowDD Data.T 65 Cert.c65 = true := by decide +kernel
theorem dd66 : rowDD Data.T 66 Cert.c66 = true := by decide +kernel
theorem dd67 : rowDD Data.T 67 Cert.c67 = true := by decide +kernel
theorem dd68 : rowDD Data.T 68 Cert.c68 = true := by decide +kernel
theorem dd69 : rowDD Data.T 69 Cert.c69 = true := by decide +kernel
theorem dd70 : rowDD Data.T 70 Cert.c70 = true := by decide +kernel
theorem dd71 : rowDD Data.T 71 Cert.c71 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
