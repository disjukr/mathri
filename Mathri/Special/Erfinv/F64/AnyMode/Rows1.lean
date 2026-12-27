/-
The rows 8 … 15 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows1

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd8 : rowDD Data.T 8 Cert.c8 = true := by decide +kernel
theorem dd9 : rowDD Data.T 9 Cert.c9 = true := by decide +kernel
theorem dd10 : rowDD Data.T 10 Cert.c10 = true := by decide +kernel
theorem dd11 : rowDD Data.T 11 Cert.c11 = true := by decide +kernel
theorem dd12 : rowDD Data.T 12 Cert.c12 = true := by decide +kernel
theorem dd13 : rowDD Data.T 13 Cert.c13 = true := by decide +kernel
theorem dd14 : rowDD Data.T 14 Cert.c14 = true := by decide +kernel
theorem dd15 : rowDD Data.T 15 Cert.c15 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
