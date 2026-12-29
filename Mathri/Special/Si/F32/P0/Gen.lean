/-
`mathri_sif_p0` (docs/si.md): `Si(x)` in binary32 within an ulp with no axiom: `mathri_si_p0`, rounded once. `p0` with
FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Si.F32.P0.Spec
public import Mathri.Special.Si.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Si.F32.P0.Gen

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := Mathri.IR.via64 "si_f64" F64.P0.Gen.p0.fn "mathri_sif_p0"
  p := 0
  theorem_ := "Mathri.Special.Si.F32.P0.Gen.p0"
  sound := sifFn_spec _ F64.P0.Gen.p0.sound _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := Mathri.IR.via64 "si_f64_nf" F64.P0.Gen.p0NoFma.fn "mathri_sif_p0"
  p := 0
  theorem_ := "Mathri.Special.Si.F32.P0.Gen.p0NoFma"
  sound := sifFn_spec _ F64.P0.Gen.p0NoFma.sound _

end Mathri.Special.Si.F32.P0.Gen
