/-
`mathri_expint_e1f_p0` (docs/expint_e1f.md): the exponential integral `E₁` within an ulp in
round-to-nearest, with no axiom. It calls a binary64 `log` within 2 ulp, with FMA (`p0`) or without
(`p0NoFma`).
-/
module

public import Mathri.Special.ExpintE1.F32.P0.Spec
public import Mathri.Special.ExpintE1.Promise
public import Mathri.Log.F64.P1.Gen

@[expose] public section

namespace Mathri.Special.ExpintE1.F32.P0.Gen

/-- `mathri_expint_e1f_p0`. -/
def p0 : CertifiedExpintE1f where
  fn := e1Fn Mathri.Log.F64.P1.Gen.p1.fn "mathri_expint_e1f_p0"
  p := 0
  theorem_ := "Mathri.Special.ExpintE1.F32.P0.Gen.p0"
  sound := e1Fn_spec Mathri.Log.F64.P1.Gen.p1.sound _ _

/-- `mathri_expint_e1f_p0` without FMA. -/
def p0NoFma : CertifiedExpintE1f where
  fn := e1Fn Mathri.Log.F64.P1.Gen.p1NoFma.fn "mathri_expint_e1f_p0" "_nf"
  p := 0
  theorem_ := "Mathri.Special.ExpintE1.F32.P0.Gen.p0NoFma"
  sound := e1Fn_spec Mathri.Log.F64.P1.Gen.p1NoFma.sound _ _

end Mathri.Special.ExpintE1.F32.P0.Gen
