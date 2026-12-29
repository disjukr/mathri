/-
`mathri_gd_p0`: the binary64 `gd` (`Mathri.Special.Gd.F64.gdF`) on the core of the binary64 arctangent and
the kernel of `mathri_exp_p0`, and, without FMA, that of `mathri_exp_p0`'s FMA-free variant.
-/
module

public import Mathri.Special.Gd.F64.Core
public import Mathri.Special.Gd.F64.Promise
public import Mathri.Atan.F64.P0.Data
public import Mathri.Special.Sech.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Gd.F64.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Special.Sech FloatLib.Floats

theorem run {W : Mathri.Atan.A64Words} {k : Ker64IR} {ker : Ker64} {name : String} (hk : k.Eval ker)
    (h : Spec64 (gdF W ker) 0) : Spec64 (gdFn W k name).run 0 := by
  rw [show (gdFn W k name).run = gdF W ker from funext fun x => gdFn_run hk name x]; exact h

def p0 : Certified64 :=
  ⟨gdFn Mathri.Atan.F64.P0.Data.W (efKer64FIR Exp.F64.Inst.E) "mathri_gd_p0", 0,
    "Mathri.Special.Gd.F64.P0.Gen.p0",
    run (efKer64FIR_Eval _) (gdF_spec Mathri.Atan.F64.P0.Data.inst Sech.F64.P0.Inst.good)⟩

def p0NoFma : Certified64 :=
  ⟨gdFn Mathri.Atan.F64.P0.Data.W (efnKer64IR Exp.F64.Inst.En) "mathri_gd_p0", 0,
    "Mathri.Special.Gd.F64.P0.Gen.p0NoFma",
    run (efnKer64IR_Eval _) (gdF_spec Mathri.Atan.F64.P0.Data.inst Sech.F64.P0.Inst.goodNf)⟩

end Mathri.Special.Gd.F64.P0.Gen
