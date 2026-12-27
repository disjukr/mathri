/-
The rows 40 … 47 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows5

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd40 : rowDD Data.T 40 Cert.c40 = true := by decide +kernel
theorem dd41 : rowDD Data.T 41 Cert.c41 = true := by decide +kernel
theorem dd42 : rowDD Data.T 42 Cert.c42 = true := by decide +kernel
theorem dd43 : rowDD Data.T 43 Cert.c43 = true := by decide +kernel
theorem dd44 : rowDD Data.T 44 Cert.c44 = true := by decide +kernel
theorem dd45 : rowDD Data.T 45 Cert.c45 = true := by decide +kernel
theorem dd46 : rowDD Data.T 46 Cert.c46 = true := by decide +kernel
theorem dd47 : rowDD Data.T 47 Cert.c47 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
