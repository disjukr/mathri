/-
`mathri_hypot3_p0` (docs/hypot3.md): `√(x² + y² + z²)` in binary64 within one ulp, with FMA and
without.
-/
module

public import Mathri.Special.Hypot3.F64.Fn
public import Mathri.Special.Hypot3.F64.Proof

@[expose] public section

namespace Mathri.Special.Hypot3.F64.P0.Gen

/-- With FMA. -/
def p0 : Certified64 where
  fn := hypFn false "mathri_hypot3_p0"
  p := 0
  theorem_ := "Mathri.Special.Hypot3.F64.P0.Gen.p0"
  sound := hypFn_run _ _ ▸ hypF_spec _

/-- Without FMA. -/
def p0NoFma : Certified64 where
  fn := hypFn true "mathri_hypot3_p0"
  p := 0
  theorem_ := "Mathri.Special.Hypot3.F64.P0.Gen.p0NoFma"
  sound := hypFn_run _ _ ▸ hypF_spec _

end Mathri.Special.Hypot3.F64.P0.Gen
