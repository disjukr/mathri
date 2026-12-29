/-
`mathri_rcbrtf_p0` (docs/rcbrt.md): `1/∛x` in binary32 within one ulp, with no axiom: `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Rcbrt.F32.Fn

@[expose] public section

namespace Mathri.Special.Rcbrt.F32.P0.Gen

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := rFn true "mathri_rcbrtf_p0"
  p := 0
  theorem_ := "Mathri.Special.Rcbrt.F32.P0.Gen.p0"
  sound := rFn_spec true _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := rFn false "mathri_rcbrtf_p0"
  p := 0
  theorem_ := "Mathri.Special.Rcbrt.F32.P0.Gen.p0NoFma"
  sound := rFn_spec false _

end Mathri.Special.Rcbrt.F32.P0.Gen
