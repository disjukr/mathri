/-
`mathri_rcbrt_p0` (docs/rcbrt.md): `1/∛x` in binary64 within one ulp, with no axiom: `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Rcbrt.F64.Fn

@[expose] public section

namespace Mathri.Special.Rcbrt.F64.P0.Gen

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := rFn true "rcbrt_p0_slow" "mathri_rcbrt_p0"
  p := 0
  theorem_ := "Mathri.Special.Rcbrt.F64.P0.Gen.p0"
  sound := rFn_spec true _ _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := rFn false "rcbrt_p0_nf_slow" "mathri_rcbrt_p0"
  p := 0
  theorem_ := "Mathri.Special.Rcbrt.F64.P0.Gen.p0NoFma"
  sound := rFn_spec false _ _

end Mathri.Special.Rcbrt.F64.P0.Gen
