/-
`mathri_trigamma_p0` (docs/trigamma.md): `ψ₁(x)` in binary64 within one ulp for every `x > 0`, with no axiom; `p0` with
FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Trigamma.F64.P0.Spec
public import Mathri.Special.Trigamma.F64.Cert

@[expose] public section

namespace Mathri.Special.Trigamma.F64.P0.Gen

/-- Within one ulp. -/
def p0 : CertifiedTrigamma where
  fn := tgFn true Data.T "mathri_trigamma_p0"
  p := 0
  theorem_ := "Mathri.Special.Trigamma.F64.P0.Gen.p0"
  sound := tgFn_spec true Cert.rows_ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedTrigamma where
  fn := tgFn false Data.T "mathri_trigamma_p0"
  p := 0
  theorem_ := "Mathri.Special.Trigamma.F64.P0.Gen.p0NoFma"
  sound := tgFn_spec false Cert.rows_ok _

end Mathri.Special.Trigamma.F64.P0.Gen
