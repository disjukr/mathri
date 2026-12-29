/-
`mathri_beta_p0` (docs/beta64.md): `B(a, b) = Γ(a)Γ(b)/Γ(a + b)` in binary64 within an ulp, with no axiom; `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Beta.F64.P0.Spec
public import Mathri.Special.Beta.F64.Cert
public import Mathri.Special.Sech.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Special.Beta.F64.P0.Gen

open Mathri.Special.Beta Mathri.Special.Beta.F64 Mathri.Exp Mathri.Exp.F64

/-- Within one ulp. -/
def p0 : CertifiedBeta64 where
  fn := betaFn true (efKer64FIR Inst.E) Data.T Mathri.Pow.F64.CR.DdData.T "mathri_beta_p0"
  p := 0
  theorem_ := "Mathri.Special.Beta.F64.P0.Gen.p0"
  sound := betaFn_spec true (efKer64FIR_Eval Inst.E) Mathri.Special.Sech.F64.P0.Inst.good Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedBeta64 where
  fn := betaFn false (efnKer64IR Inst.En) Data.T Mathri.Pow.F64.CR.DdData.T "mathri_beta_p0"
  p := 0
  theorem_ := "Mathri.Special.Beta.F64.P0.Gen.p0NoFma"
  sound := betaFn_spec false (efnKer64IR_Eval Inst.En) Mathri.Special.Sech.F64.P0.Inst.goodNf Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _

end Mathri.Special.Beta.F64.P0.Gen
