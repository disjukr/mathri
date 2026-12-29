/-
`mathri_cif_p0` (docs/ci.md): `Ci(x)` in binary32 within `tol32` (an ulp, or `2^-52/x` if that is larger and `x ≥ 8`) with no axiom: `mathri_ci_p0`, rounded once. `p0` with
FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Ci.F32.P0.Spec
public import Mathri.Special.Ci.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Ci.F32.P0.Gen

/-- Within `tol32`. -/
def p0 : Certified32 where
  fn := Mathri.IR.via64 "ci_f64" F64.P0.Gen.p0.fn "mathri_cif_p0"
  p := 0
  theorem_ := "Mathri.Special.Ci.F32.P0.Gen.p0"
  sound := cifFn_spec _ F64.P0.Gen.p0.sound _

/-- Within `tol32`, without FMA. -/
def p0NoFma : Certified32 where
  fn := Mathri.IR.via64 "ci_f64_nf" F64.P0.Gen.p0NoFma.fn "mathri_cif_p0"
  p := 0
  theorem_ := "Mathri.Special.Ci.F32.P0.Gen.p0NoFma"
  sound := cifFn_spec _ F64.P0.Gen.p0NoFma.sound _

end Mathri.Special.Ci.F32.P0.Gen
