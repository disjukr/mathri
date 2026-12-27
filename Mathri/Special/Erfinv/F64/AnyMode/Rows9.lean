/-
The rows 72 … 79 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows9

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd72 : rowDD Data.T 72 Cert.c72 = true := by decide +kernel
theorem dd73 : rowDD Data.T 73 Cert.c73 = true := by decide +kernel
theorem dd74 : rowDD Data.T 74 Cert.c74 = true := by decide +kernel
theorem dd75 : rowDD Data.T 75 Cert.c75 = true := by decide +kernel
theorem dd76 : rowDD Data.T 76 Cert.c76 = true := by decide +kernel
theorem dd77 : rowDD Data.T 77 Cert.c77 = true := by decide +kernel
theorem dd78 : rowDD Data.T 78 Cert.c78 = true := by decide +kernel
theorem dd79 : rowDD Data.T 79 Cert.c79 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
