/-
The rows 56 … 63 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows7

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd56 : rowDD Data.T 56 Cert.c56 = true := by decide +kernel
theorem dd57 : rowDD Data.T 57 Cert.c57 = true := by decide +kernel
theorem dd58 : rowDD Data.T 58 Cert.c58 = true := by decide +kernel
theorem dd59 : rowDD Data.T 59 Cert.c59 = true := by decide +kernel
theorem dd60 : rowDD Data.T 60 Cert.c60 = true := by decide +kernel
theorem dd61 : rowDD Data.T 61 Cert.c61 = true := by decide +kernel
theorem dd62 : rowDD Data.T 62 Cert.c62 = true := by decide +kernel
theorem dd63 : rowDD Data.T 63 Cert.c63 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
