/-
`mathri_gamma_p_p3` and `mathri_gamma_q_p3` (docs/gammainc.md): the binary64 `P(a, x)` and `Q(a, x)` within 8 ulp, with no axiom; `p`, `q` with
FMA, `pNoFma`, `qNoFma` without. All share the core, the arguments out of its range and the tables.
-/
module

public import Mathri.Special.GammaInc.F64.Prog
public import Mathri.Special.GammaInc.F64.Ends
public import Mathri.Special.GammaInc.F64.Cert.Rows
public import Mathri.Special.Sech.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.GammaInc.F64.P3.Gen

open Mathri.Exp Mathri.Exp.F64 Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech

theorem fn_spec (f : Bool) {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) (hK : ChKerGood K) (c : Bool) (name : String) :
    Spec64 c (gammaFn f KI Data.T c name).run 3 := by
  rw [show (gammaFn f KI Data.T c name).run = pqF f K (rowsOf Data.T) c from
    funext fun a => funext fun x => gammaFn_run f he Cert.Rows.er_ok Cert.Rows.log_ok c name a x]
  exact pqF_spec f hK (Cert.Rows.rows_big f hK) (Cert.Rows.rows_small f) c

/-- `mathri_gamma_p_p3`. -/
def p : Certified64 false where
  fn := gammaFn true (efKer64FIR Inst.E) Data.T false "mathri_gamma_p_p3"
  p := 3
  theorem_ := "Mathri.Special.GammaInc.F64.P3.Gen.p"
  sound := fn_spec true (efKer64FIR_Eval Inst.E) Mathri.Special.Sech.F64.P0.Inst.good _ _

/-- `mathri_gamma_p_p3` without FMA. -/
def pNoFma : Certified64 false where
  fn := gammaFn false (efnKer64IR Inst.En) Data.T false "mathri_gamma_p_p3"
  p := 3
  theorem_ := "Mathri.Special.GammaInc.F64.P3.Gen.pNoFma"
  sound := fn_spec false (efnKer64IR_Eval Inst.En) Mathri.Special.Sech.F64.P0.Inst.goodNf _ _

/-- `mathri_gamma_q_p3`. -/
def q : Certified64 true where
  fn := gammaFn true (efKer64FIR Inst.E) Data.T true "mathri_gamma_q_p3"
  p := 3
  theorem_ := "Mathri.Special.GammaInc.F64.P3.Gen.q"
  sound := fn_spec true (efKer64FIR_Eval Inst.E) Mathri.Special.Sech.F64.P0.Inst.good _ _

/-- `mathri_gamma_q_p3` without FMA. -/
def qNoFma : Certified64 true where
  fn := gammaFn false (efnKer64IR Inst.En) Data.T true "mathri_gamma_q_p3"
  p := 3
  theorem_ := "Mathri.Special.GammaInc.F64.P3.Gen.qNoFma"
  sound := fn_spec false (efnKer64IR_Eval Inst.En) Mathri.Special.Sech.F64.P0.Inst.goodNf _ _

end Mathri.Special.GammaInc.F64.P3.Gen
