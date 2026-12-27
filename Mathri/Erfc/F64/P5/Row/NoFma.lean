/-
`mathri_erfc_p5` without FMA: the cells of `mathri_erfcf_cr` on a binary64 argument (`Mathri.Erfc.erfcP5Fn`), each step
of the scheme a product and a sum. No axiom. Outside
round-to-nearest the program of `Mathri.Erfc.F64.AnyMode.NoFma.Inst` runs.
-/
module

public import Mathri.Erfc.F32.CR.Estrin.NoFma
public import Mathri.Erfc.F64.P5.Gen
public import Mathri.Erfc.F64.P5.Row.Fn
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.P5.Row.NoFma

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_p5` without FMA. -/
def p5 : CertifiedErfc where
  fn := erfcP5Fn false Mathri.Erfc.F32.CR.Estrin.Data.T "mathri_erfc_p5"
  p := 5
  theorem_ := "Mathri.Erfc.F64.P5.Row.NoFma.p5"
  sound := erfcP5Fn_spec Mathri.Erfc.F32.CR.Estrin.NoFma.ok _

end Mathri.Erfc.F64.P5.Row.NoFma
