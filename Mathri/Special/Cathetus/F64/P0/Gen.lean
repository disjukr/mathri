/-
`mathri_cathetus_p0` (docs/cathetus.md): `√(x² − y²)` in binary64 within one ulp, with FMA and
without.
-/
module

public import Mathri.Special.Cathetus.F64.Fn
public import Mathri.Special.Cathetus.F64.Proof

@[expose] public section

namespace Mathri.Special.Cathetus.F64.P0.Gen

/-- With FMA. -/
def p0 : Certified64 where
  fn := cathFn false "mathri_cathetus_p0"
  p := 0
  theorem_ := "Mathri.Special.Cathetus.F64.P0.Gen.p0"
  sound := cathFn_run _ _ ▸ cathF_spec _

/-- Without FMA. -/
def p0NoFma : Certified64 where
  fn := cathFn true "mathri_cathetus_p0"
  p := 0
  theorem_ := "Mathri.Special.Cathetus.F64.P0.Gen.p0NoFma"
  sound := cathFn_run _ _ ▸ cathF_spec _

end Mathri.Special.Cathetus.F64.P0.Gen
