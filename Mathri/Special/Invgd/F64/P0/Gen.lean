/-
`mathri_invgd_p0` (docs/invgd64.md): `asinh(tan x)` in binary64 within one ulp on `|x| < π/2`, with no axiom:
`p0` with the logarithm kernel with FMA (`Mathri.Log1p.lnAddP`) and `p0NoFma` without (`Mathri.Log1p.lnAddD`);
the steps of the polynomials are fused in `p0` only.
-/
module

public import Mathri.Special.Invgd.F64.Core
public import Mathri.Special.Invgd.F64.Promise
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Invgd.F64.P0.Gen

open Mathri.IR Mathri.Log1p Mathri.Log2.F64.Data FloatLib.Floats

theorem run (fu : Bool) {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64} {K : Binary64 → Binary64 → Binary64}
    (hKe : ∀ (pool : Nat → Binary32) {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c)
    (hL : LnAddOK K) (name : String) : Spec64 (igFn fu KIR name).run 0 := by
  rw [show (igFn fu KIR name).run = igF fu K from funext (igFn_run hKe name)]
  exact igF_spec hL

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := igFn true (lnAddPIR W) "mathri_invgd_p0"
  p := 0
  theorem_ := "Mathri.Special.Invgd.F64.P0.Gen.p0"
  sound := run true (fun pool _ x c ρ => lnAddPIR_eval W pool x c ρ)
    (fun x c => lnAddP_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst x c) _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := igFn false (lnAddNIR true W) "mathri_invgd_p0"
  p := 0
  theorem_ := "Mathri.Special.Invgd.F64.P0.Gen.p0NoFma"
  sound := run false (fun pool _ x c ρ => lnAddNIR_eval true W pool x c ρ)
    (fun x c => lnAddD_ok Mathri.Log2.F64.Inst.inst x c) _

end Mathri.Special.Invgd.F64.P0.Gen
