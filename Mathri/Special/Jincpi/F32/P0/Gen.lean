/-
`mathri_jincpif_p0` (docs/jincpi.md): `2·J_1(πx)/(πx)` in binary32 within one ulp, with no axiom.
-/
module

public import Mathri.Special.Jincpi.F32.Good

@[expose] public section

namespace Mathri.Special.Jincpi.F32.P0.Gen

open Mathri.Special.BesselJ.F32

/-- `jincpif`, within one ulp. -/
def jincpif_p0 : CertifiedJincpi32 where
  fn := jFn true Data.J1 "mathri_jincpif_p0"
  p := 0
  theorem_ := "Mathri.Special.Jincpi.F32.P0.Gen.jincpif_p0"
  sound := j_spec true good (by decide +kernel) (by decide +kernel) _

/-- `jincpif` without FMA, within one ulp. -/
def jincpif_p0NoFma : CertifiedJincpi32 where
  fn := jFn false Data.J1 "mathri_jincpif_p0"
  p := 0
  theorem_ := "Mathri.Special.Jincpi.F32.P0.Gen.jincpif_p0NoFma"
  sound := j_spec false good (by decide +kernel) (by decide +kernel) _

end Mathri.Special.Jincpi.F32.P0.Gen
