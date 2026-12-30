/-
`mathri_betainc_reg_p3` (docs/betainc_reg.md): the binary64 `I_x(a, b)` within 8 ulp, with no axiom; `p3` with FMA, `p3NoFma` without.
-/
module

public import Mathri.Special.BetaincReg.F64.Main
public import Mathri.Special.BetaincReg.F64.StartIR
public import Mathri.Special.BetaincReg.F64.MidIR
public import Mathri.Special.BetaincReg.F64.Frac1IR
public import Mathri.Special.BetaincReg.F64.Ker2IR
import Mathri.Special.BetaincReg.F64.Ker2

@[expose] public section

namespace Mathri.Special.BetaincReg.F64.P3.Gen

/-- The program, for a processor with FMA or without. -/
def fn (b : Bool) : Mathri.IR.Fn3D := prog b (stE (mdStC b) (fr1PC b)) (K2IR b) "mathri_betainc_reg_p3"

theorem fn_spec (b : Bool) : Spec64 (fn b).run 3 :=
  prog_spec b (stE_ev b (fun B lh ll ah al yh yl xh xl ρ => mdStC_eval b B lh ll ah al yh yl xh xl ρ)
    fun B ah al xh xl wh wl ρ => fr1PC_eval b B ah al xh xl wh wl ρ) (K2IR_ev b) (k2_ok b) _

/-- `mathri_betainc_reg_p3`. -/
def p3 : Certified64 where
  fn := fn true
  p := 3
  theorem_ := "Mathri.Special.BetaincReg.F64.P3.Gen.p3"
  sound := fn_spec true

/-- `mathri_betainc_reg_p3` without FMA. -/
def p3NoFma : Certified64 where
  fn := fn false
  p := 3
  theorem_ := "Mathri.Special.BetaincReg.F64.P3.Gen.p3NoFma"
  sound := fn_spec false

end Mathri.Special.BetaincReg.F64.P3.Gen
