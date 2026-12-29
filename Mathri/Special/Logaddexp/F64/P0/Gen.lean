/-
`mathri_logaddexp_p0` (docs/logaddexp64.md): `log(e^x + e^y)` in binary64 within one ulp and `2^-183·|max(x, y)|`,
with no axiom: `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Logaddexp.F64.Spec
public import Mathri.Special.Sech.F64.P0.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Pow.F64.CR.AccData
import Mathri.Pow.F64.CR.Inst

@[expose] public section

namespace Mathri.Special.Logaddexp.F64.P0.Gen

open Mathri.Special.Logaddexp Mathri.Special.Logaddexp.F64 Mathri.Exp Mathri.Exp.F64

theorem accLin : AccLinOK Mathri.Pow.F64.CR.AccData.D where
  lin := Mathri.Pow.F64.CR.Inst.lin
  c := by decide +kernel

/-- With FMA. -/
def p0 : CertifiedLogaddexp where
  fn := laFn true (efKer64FIR Inst.E) Mathri.Log2.F64.Data.W Mathri.Pow.F64.CR.AccData.D "mathri_logaddexp_p0"
  p := 0
  theorem_ := "Mathri.Special.Logaddexp.F64.P0.Gen.p0"
  sound := la_spec true (efKer64FIR_Eval Inst.E) Mathri.Special.Sech.F64.P0.Inst.good Mathri.Log2.F64.Inst.inst
    Mathri.Pow.F64.CR.AccData.ok accLin _

/-- Without FMA. -/
def p0NoFma : CertifiedLogaddexp where
  fn := laFn false (efnKer64IR Inst.En) Mathri.Log2.F64.Data.W Mathri.Pow.F64.CR.AccData.D "mathri_logaddexp_p0"
  p := 0
  theorem_ := "Mathri.Special.Logaddexp.F64.P0.Gen.p0NoFma"
  sound := la_spec false (efnKer64IR_Eval Inst.En) Mathri.Special.Sech.F64.P0.Inst.goodNf Mathri.Log2.F64.Inst.inst
    Mathri.Pow.F64.CR.AccData.ok accLin _

end Mathri.Special.Logaddexp.F64.P0.Gen
