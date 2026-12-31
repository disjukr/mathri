/-
`mathri_expintf_p0` (docs/expintf.md): the exponential integral `Ei` within an ulp in round-to-nearest,
with no axiom. It calls a binary64 `log` within 2 ulp, with FMA (`p0`) or without (`p0NoFma`).
-/
module

public import Mathri.Special.Expint.F32.P0.Spec
public import Mathri.Special.Expint.Promise
public import Mathri.Log.F64.P1.Gen

@[expose] public section

namespace Mathri.Special.Expint.F32.P0.Gen

/-- `mathri_expintf_p0`. -/
def p0 : CertifiedExpintf where
  fn := eiFn Mathri.Log.F64.P1.Gen.p1.fn "mathri_expintf_p0"
  p := 0
  theorem_ := "Mathri.Special.Expint.F32.P0.Gen.p0"
  sound := eiFn_spec Mathri.Log.F64.P1.Gen.p1.sound _ _

/-- `mathri_expintf_p0` without FMA. -/
def p0NoFma : CertifiedExpintf where
  fn := eiFn Mathri.Log.F64.P1.Gen.p1NoFma.fn "mathri_expintf_p0" "_nf"
  p := 0
  theorem_ := "Mathri.Special.Expint.F32.P0.Gen.p0NoFma"
  sound := eiFn_spec Mathri.Log.F64.P1.Gen.p1NoFma.sound _ _

end Mathri.Special.Expint.F32.P0.Gen
