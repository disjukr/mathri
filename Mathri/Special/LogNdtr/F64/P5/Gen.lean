/-
`mathri_log_ndtr_p5` (docs/log_ndtr.md): the binary64 `log_ndtr` within 32 ulp in round-to-nearest,
with no axiom, on the bodies of `mathri_erfcx_p3`, `mathri_exp_p0`, `mathri_log1p_p0` and
`mathri_log_p1`: with FMA (`p5`, the `erfcx` on the FMA `exp_p0` and `erfc_p0`) or without
(`p5NoFma`).
-/
module

public import Mathri.Special.LogNdtr.F64.P5.Spec
public import Mathri.Special.LogNdtr.Promise
public import Mathri.Special.Erfcx.F64.P3.Gen
public import Mathri.Erfc.F64.P0.Gen
public import Mathri.Erfc.F64.P0.Row.Gen
public import Mathri.Exp.F64.Inst
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log.F64.P1.Gen

@[expose] public section

namespace Mathri.Special.LogNdtr.F64.P5.Gen

/-- `mathri_log_ndtr_p5`. -/
def p5 : CertifiedLogNdtr where
  fn := ln64Fn (Erfcx.ecFn Exp.F64.Inst.p0.fn Erfc.F64.P0.Row.Gen.p0.fn "mathri_erfcx_p3")
    Exp.F64.Inst.p0.fn Log1p.F64.P0.Inst.log1p_p0.fn Log.F64.P1.Gen.p1.fn "mathri_log_ndtr_p5" "_fma"
  p := 5
  theorem_ := "Mathri.Special.LogNdtr.F64.P5.Gen.p5"
  sound := ln64Fn_spec (Erfcx.ecFn_rel Exp.F64.Inst.p0.sound Erfc.F64.P0.Row.Gen.p0.sound _ _ _)
    Exp.F64.Inst.p0.sound Log1p.F64.P0.Inst.log1p_p0.sound Log.F64.P1.Gen.p1.sound _ _

/-- `mathri_log_ndtr_p5` without FMA. -/
def p5NoFma : CertifiedLogNdtr where
  fn := ln64Fn (Erfcx.ecFn Exp.F64.Inst.p0NoFma.fn Erfc.F64.P0.Gen.p0.fn "mathri_erfcx_p3" "exp_nf_frame"
      "erfcx_erfc_nf")
    Exp.F64.Inst.p0NoFma.fn Log1p.F64.P0.Inst.log1p_p0NoFma.fn
    Log.F64.P1.Gen.p1NoFma.fn "mathri_log_ndtr_p5"
  p := 5
  theorem_ := "Mathri.Special.LogNdtr.F64.P5.Gen.p5NoFma"
  sound := ln64Fn_spec (Erfcx.ecFn_rel Exp.F64.Inst.p0NoFma.sound Erfc.F64.P0.Gen.p0.sound _ _ _)
    Exp.F64.Inst.p0NoFma.sound Log1p.F64.P0.Inst.log1p_p0NoFma.sound Log.F64.P1.Gen.p1NoFma.sound _ _

end Mathri.Special.LogNdtr.F64.P5.Gen
