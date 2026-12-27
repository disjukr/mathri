/-
The rows 24 … 31 of the tail, checked for every mode.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Check
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Special.Erfinv.F64.Cert.Rows3

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv.F64

theorem dd24 : rowDD Data.T 24 Cert.c24 = true := by decide +kernel
theorem dd25 : rowDD Data.T 25 Cert.c25 = true := by decide +kernel
theorem dd26 : rowDD Data.T 26 Cert.c26 = true := by decide +kernel
theorem dd27 : rowDD Data.T 27 Cert.c27 = true := by decide +kernel
theorem dd28 : rowDD Data.T 28 Cert.c28 = true := by decide +kernel
theorem dd29 : rowDD Data.T 29 Cert.c29 = true := by decide +kernel
theorem dd30 : rowDD Data.T 30 Cert.c30 = true := by decide +kernel
theorem dd31 : rowDD Data.T 31 Cert.c31 = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode
