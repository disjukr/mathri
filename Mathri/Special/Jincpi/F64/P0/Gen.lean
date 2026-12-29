/-
`mathri_jincpi_p0` (docs/jincpi.md): `2·J_1(πx)/(πx)` in binary64 within one ulp, with no axiom.
-/
module

public import Mathri.Special.Jincpi.F64.Fn

@[expose] public section

namespace Mathri.Special.Jincpi.F64.P0.Gen

/-- `jincpi`, within one ulp. -/
def jincpi_p0 : CertifiedJincpi where
  fn := jFn true "mathri_jincpi_p0"
  p := 0
  theorem_ := "Mathri.Special.Jincpi.F64.P0.Gen.jincpi_p0"
  sound := jFn_sound true _

/-- `jincpi` without FMA, within one ulp. -/
def jincpi_p0NoFma : CertifiedJincpi where
  fn := jFn false "mathri_jincpi_p0"
  p := 0
  theorem_ := "Mathri.Special.Jincpi.F64.P0.Gen.jincpi_p0NoFma"
  sound := jFn_sound false _

end Mathri.Special.Jincpi.F64.P0.Gen
