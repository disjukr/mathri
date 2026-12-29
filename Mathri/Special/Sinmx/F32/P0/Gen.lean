/-
`mathri_sinmxf_p0` (docs/sinmx.md): `sin x - x` in binary32 within one ulp, with no axiom: `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Sinmx.F32.Fn

@[expose] public section

namespace Mathri.Special.Sinmx.F32.P0.Gen

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := sFn true "mathri_sinmxf_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinmx.F32.P0.Gen.p0"
  sound := sFn_spec true _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := sFn false "mathri_sinmxf_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinmx.F32.P0.Gen.p0NoFma"
  sound := sFn_spec false _

end Mathri.Special.Sinmx.F32.P0.Gen
