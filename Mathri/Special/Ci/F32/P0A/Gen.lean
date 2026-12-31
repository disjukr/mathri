/-
`mathri_cif_p0a` (docs/ci.md): `Ci(x)` in binary32 within an ulp, or `2^-24/x` if that is larger and `8 ≤ x < 2^120`, and within `tol32` (`cifFn_spec`), with no axiom: `mathri_ci_p0a`, rounded once. `p0` with
FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Ci.F32.P0A.Spec
public import Mathri.Special.Ci.F64.P0A.Gen

@[expose] public section

namespace Mathri.Special.Ci.F32.P0A.Gen

/-- With FMA. -/
def p0 : Certified32 where
  fn := Mathri.IR.via64 "ci_f64" F64.P0A.Gen.p0.fn "mathri_cif_p0a"
  p := 0
  theorem_ := "Mathri.Special.Ci.F32.P0A.Gen.p0"
  sound := (cifFn_spec _ (F64.P0A.Gen.sound true _) _).spec

/-- Without FMA. -/
def p0NoFma : Certified32 where
  fn := Mathri.IR.via64 "ci_f64_nf" F64.P0A.Gen.p0NoFma.fn "mathri_cif_p0a"
  p := 0
  theorem_ := "Mathri.Special.Ci.F32.P0A.Gen.p0NoFma"
  sound := (cifFn_spec _ (F64.P0A.Gen.sound false _) _).spec

end Mathri.Special.Ci.F32.P0A.Gen
