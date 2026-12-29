/-
`mathri_si_p0` (docs/si.md): `Si(x)` in binary64 within an ulp with no axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Si.F64.Range
public import Mathri.Special.Sincos.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Si.F64.P0.Gen

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := siFn true Si.F64.Table.T Sincos.F64.P0.Gen.p0.fn "mathri_si_p0"
  p := 0
  theorem_ := "Mathri.Special.Si.F64.P0.Gen.p0"
  sound := by
    rw [funext (siFn_run true _ _ _)]; exact siF_spec true Sincos.F64.P0.Gen.p0.sound

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := siFn false Si.F64.Table.T Sincos.F64.P0.Gen.p0NoFma.fn "mathri_si_p0"
  p := 0
  theorem_ := "Mathri.Special.Si.F64.P0.Gen.p0NoFma"
  sound := by
    rw [funext (siFn_run false _ _ _)]; exact siF_spec false Sincos.F64.P0.Gen.p0NoFma.sound

end Mathri.Special.Si.F64.P0.Gen
