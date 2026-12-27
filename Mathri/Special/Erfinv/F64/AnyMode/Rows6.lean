/-
The rows 48 … 55 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows6

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd48 : rowDD Data.T 48 Cert.c48 = true := by decide +kernel
theorem dd49 : rowDD Data.T 49 Cert.c49 = true := by decide +kernel
theorem dd50 : rowDD Data.T 50 Cert.c50 = true := by decide +kernel
theorem dd51 : rowDD Data.T 51 Cert.c51 = true := by decide +kernel
theorem dd52 : rowDD Data.T 52 Cert.c52 = true := by decide +kernel
theorem dd53 : rowDD Data.T 53 Cert.c53 = true := by decide +kernel
theorem dd54 : rowDD Data.T 54 Cert.c54 = true := by decide +kernel
theorem dd55 : rowDD Data.T 55 Cert.c55 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
