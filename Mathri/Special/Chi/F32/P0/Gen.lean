/-
`mathri_chif_p0` (docs/chi.md): `Chi(x)` in binary32 within an ulp with no axiom: `mathri_chi_p0`, rounded once. `p0` with
FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Chi.F32.P0.Spec
public import Mathri.Special.Chi.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Chi.F32.P0.Gen

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := Mathri.IR.via64 "chi_f64" F64.P0.Gen.p0.fn "mathri_chif_p0"
  p := 0
  theorem_ := "Mathri.Special.Chi.F32.P0.Gen.p0"
  sound := chifFn_spec _ F64.P0.Gen.p0.sound _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := Mathri.IR.via64 "chi_f64_nf" F64.P0.Gen.p0NoFma.fn "mathri_chif_p0"
  p := 0
  theorem_ := "Mathri.Special.Chi.F32.P0.Gen.p0NoFma"
  sound := chifFn_spec _ F64.P0.Gen.p0NoFma.sound _

end Mathri.Special.Chi.F32.P0.Gen
