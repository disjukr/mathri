/-
The rows 32 … 39 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows4

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd32 : rowDD Data.T 32 Cert.c32 = true := by decide +kernel
theorem dd33 : rowDD Data.T 33 Cert.c33 = true := by decide +kernel
theorem dd34 : rowDD Data.T 34 Cert.c34 = true := by decide +kernel
theorem dd35 : rowDD Data.T 35 Cert.c35 = true := by decide +kernel
theorem dd36 : rowDD Data.T 36 Cert.c36 = true := by decide +kernel
theorem dd37 : rowDD Data.T 37 Cert.c37 = true := by decide +kernel
theorem dd38 : rowDD Data.T 38 Cert.c38 = true := by decide +kernel
theorem dd39 : rowDD Data.T 39 Cert.c39 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
