/-
The rows 16 … 23 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows2

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd16 : rowDD Data.T 16 Cert.c16 = true := by decide +kernel
theorem dd17 : rowDD Data.T 17 Cert.c17 = true := by decide +kernel
theorem dd18 : rowDD Data.T 18 Cert.c18 = true := by decide +kernel
theorem dd19 : rowDD Data.T 19 Cert.c19 = true := by decide +kernel
theorem dd20 : rowDD Data.T 20 Cert.c20 = true := by decide +kernel
theorem dd21 : rowDD Data.T 21 Cert.c21 = true := by decide +kernel
theorem dd22 : rowDD Data.T 22 Cert.c22 = true := by decide +kernel
theorem dd23 : rowDD Data.T 23 Cert.c23 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
