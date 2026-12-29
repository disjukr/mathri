/-
`Mathri.Special.BesselN.F32.phU` and `phF` as MathriIR terms.
-/
module

public import Mathri.Special.BesselN.F32.Phase
public import Mathri.Special.BesselJ.F32.FarIR

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselJ.F32 FloatLib.Floats

/-- `phU`, on `[n, ux, …]`. -/
def phUIR (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .u64 :=
  .isub (.let_ "ur" (v# 1) (redGIR HI MID (phD y))) (.shl (.zext (v# 0)) 62)

theorem phUIR_eval (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} (ux n : BitVec 32) (ρ : Env Γ) :
    (phUIR HI MID y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ux ρ)) = phU HI MID y ux n := by
  simp only [phUIR, Exp.evalM, Env.get, redGIR_eval]; rfl

/-- `phF`, on `[U, …]`. -/
def phFIR {Γ : List Ty} : Exp (.u64 :: Γ) .f64 := .mul64 (.cvt64 (v# 0)) (.f64 0x3c00000000000000)

theorem phFIR_eval {Γ : List Ty} (U : BitVec 64) (ρ : Env Γ) :
    (phFIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons U ρ) = phF U := by
  simp only [phFIR, Exp.evalM, Env.get]; rfl

end Mathri.Special.BesselN.F32
