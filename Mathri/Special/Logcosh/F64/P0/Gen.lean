/-
`mathri_logcosh_p0` (docs/logcosh64.md): `log(cosh x)` in binary64 within one ulp, with no axiom: `p0` with
FMA (the kernels `Mathri.Exp.efKer64F` and `Mathri.Log1p.lnAddP`) and `p0NoFma` without
(`Mathri.Exp.efnKer64`, `Mathri.Log1p.lnAddD`).
-/
module

public import Mathri.Special.Logcosh.F64.Core
public import Mathri.Special.Logcosh.F64.Fn
public import Mathri.Special.Sech.F64.P0.Inst
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Logcosh.F64.P0.Gen

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Log1p Mathri.Log2.F64.Data FloatLib.Floats
open Mathri.Special.Sech.F64.P0.Inst (good goodNf)

theorem run {k : Ker64IR} {ker : Ker64} (hk : k.Eval ker) (hK : ChKerGood ker)
    {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64} {K : Binary64 → Binary64 → Binary64}
    (hKe : ∀ (pool : Nat → Binary32) {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c)
    (hL : LnAddOK K) (name : String) : Spec64 (lcFn k KIR name).run 0 := by
  rw [show (lcFn k KIR name).run = lcF ker K from funext (lcFn_run hk hKe name)]
  exact lcF_spec hK hL

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := lcFn (efKer64FIR Exp.F64.Inst.E) (lnAddPIR W) "mathri_logcosh_p0"
  p := 0
  theorem_ := "Mathri.Special.Logcosh.F64.P0.Gen.p0"
  sound := run (efKer64FIR_Eval _) good (fun pool _ x c ρ => lnAddPIR_eval W pool x c ρ)
    (fun x c => lnAddP_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst x c) _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := lcFn (efnKer64IR Exp.F64.Inst.En) (lnAddNIR true W) "mathri_logcosh_p0"
  p := 0
  theorem_ := "Mathri.Special.Logcosh.F64.P0.Gen.p0NoFma"
  sound := run (efnKer64IR_Eval _) goodNf (fun pool _ x c ρ => lnAddNIR_eval true W pool x c ρ)
    (fun x c => lnAddD_ok Mathri.Log2.F64.Inst.inst x c) _

end Mathri.Special.Logcosh.F64.P0.Gen
