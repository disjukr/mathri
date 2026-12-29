/-
`mathri_sinmx_p0` (docs/sinmx.md): `sin x - x` in binary64 within one ulp, with no axiom: `p0` with FMA and
`p0NoFma` without. From `2` on it is a difference with the binary64 `sin` of the same accuracy.
-/
module

public import Mathri.Special.Sinmx.F64.Fn
public import Mathri.Sin.F64.P0.Gen
public import Mathri.Sin.F64.P0.NoFma

@[expose] public section

namespace Mathri.Special.Sinmx.F64.P0.Gen

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := sFn true "mathri_sinmx_p0" "sinmx_p0_sin" "sinmx_p0_tiny" Mathri.Sin.F64.P0.Gen.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Sinmx.F64.P0.Gen.p0"
  sound := sFn_spec true _ _ _ Mathri.Sin.F64.P0.Gen.certified.sound

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := sFn false "mathri_sinmx_p0" "sinmx_p0_nf_sin" "sinmx_p0_nf_tiny" Mathri.Sin.F64.P0.NoFma.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Sinmx.F64.P0.Gen.p0NoFma"
  sound := sFn_spec false _ _ _ Mathri.Sin.F64.P0.NoFma.certified.sound

end Mathri.Special.Sinmx.F64.P0.Gen
