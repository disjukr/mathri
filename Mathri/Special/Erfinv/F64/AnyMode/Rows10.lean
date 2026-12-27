/-
The rows 80 … 87 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows10

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd80 : rowDD Data.T 80 Cert.c80 = true := by decide +kernel
theorem dd81 : rowDD Data.T 81 Cert.c81 = true := by decide +kernel
theorem dd82 : rowDD Data.T 82 Cert.c82 = true := by decide +kernel
theorem dd83 : rowDD Data.T 83 Cert.c83 = true := by decide +kernel
theorem dd84 : rowDD Data.T 84 Cert.c84 = true := by decide +kernel
theorem dd85 : rowDD Data.T 85 Cert.c85 = true := by decide +kernel
theorem dd86 : rowDD Data.T 86 Cert.c86 = true := by decide +kernel
theorem dd87 : rowDD Data.T 87 Cert.c87 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
