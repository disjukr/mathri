/-
`mathri_erfc_p0` without FMA: the faithful binary64 `erfc` on the rows of `mathri_erfc_cr`'s first stage
(`Mathri.Erfc.erfcRowP0Fn`). No axiom. Outside
round-to-nearest the program of `Mathri.Erfc.F64.AnyMode.NoFma.Inst` runs.
-/
module

public import Mathri.Erfc.F64.P0.Gen
public import Mathri.Erfc.F64.P0.Row.Fn
public import Mathri.Erfc.F64.Row.Cert

@[expose] public section

namespace Mathri.Erfc.F64.P0.Row.NoFma

open Mathri.Erfc Mathri.F64 Mathri.Erfc.F64.Row

/-- `mathri_erfc_p0` without FMA. -/
def p0 : CertifiedErfc where
  fn := erfcRowP0Fn false Data.T "mathri_erfc_p0"
  p := 0
  theorem_ := "Mathri.Erfc.F64.P0.Row.NoFma.p0"
  sound := erfcRowP0Fn_spec false Cert.ok _

end Mathri.Erfc.F64.P0.Row.NoFma
