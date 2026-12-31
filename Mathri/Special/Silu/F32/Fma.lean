/-
The core of `siluf` with FMA: `Mathri.Special.Silu.siluC` on the exponential with FMA
(`Mathri.Exp.expFE`). Its error is that of the FMA-free one (`siluCF_err`), so the exceptions and the
axiom of `mathri_siluf_cr` serve both.
-/
module

public import Mathri.Special.Silu.F32.Kernel
public import Mathri.Special.F64.ExpEC

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

/-- The core's model with FMA. -/
noncomputable def siluCF (T : List (BitVec 64)) (m : Mode) (p : Bool) (ax : BitVec 32) : Binary64 :=
  siluCG (Exp.expFE T) m p ax

/-- The core's program. -/
def siluCFIR (T : List (BitVec 64)) : Exp [.bool, .u32, .u32, .f32] .f64 :=
  -- E: [E, p, ax, ux, x]
  .let_ "E" (.let_ "" (.neg64 (.ext (.ofBits (v# 1)))) (Exp.expFEIR T)) <|
  .div64 (.ite (v# 1) (.f64 wOne) (v# 0)) (.add64 (.f64 wOne) (v# 0))

theorem siluCFIR_ok (T : List (BitVec 64)) : CoreOK (siluCFIR T) (siluCF T) := by
  intro m p ax ux x
  simp only [siluCFIR, Exp.evalM, Env.get, Exp.expFEIR_evalM, siluCF, siluCG]
  rfl

theorem siluCF_err : CoreErr siluS 18 109 (siluCF T512) :=
  siluCG_err (Ex := Exp.expFE T512) fun m _ hx h =>
    have a := Exp.expFE_spec tab512OK m hx h
    ⟨a.1, a.2.1⟩

end Mathri.Special.Silu
