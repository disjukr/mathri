/-
`mathri_erfcx_p3` (docs/erfcx.md): the binary64 `erfcx` within 8 ulp in round-to-nearest, with no
axiom, on the bodies of `mathri_exp_p0` and `mathri_erfc_p0` with FMA. The FMA-free ladder has
`Mathri.Special.Erfcx.F64.P3.NoFma.p3`.
-/
module

public import Mathri.Special.Erfcx.F64.P3.Spec
public import Mathri.Special.Erfcx.Promise
public import Mathri.Erfc.F64.P0.Row.Gen
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.Gen

/-- `mathri_erfcx_p3`. -/
def p3 : CertifiedErfcx where
  fn := ecFn Exp.F64.Inst.p0.fn Erfc.F64.P0.Row.Gen.p0.fn "mathri_erfcx_p3"
  p := 3
  theorem_ := "Mathri.Special.Erfcx.F64.P3.Gen.p3"
  sound := ecFn_spec Exp.F64.Inst.p0.sound Erfc.F64.P0.Row.Gen.p0.sound _ _ _

end Mathri.Special.Erfcx.F64.P3.Gen
