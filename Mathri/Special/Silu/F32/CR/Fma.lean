/-
`mathri_siluf_cr` with FMA: the shell, the exceptions and the axiom of
`Mathri.Special.Silu.F32.CR.Gen`, which is the program without FMA, around the core
`Mathri.Special.Silu.siluCFIR`.
-/
module

public import Mathri.Special.Silu.F32.CR.Gen
public import Mathri.Special.Silu.F32.Fma

@[expose] public section

namespace Mathri.Special.Silu.F32.CR.Fma

open Mathri.Special.Silu Mathri.CellPoly Mathri.Special.Silu.F32.CR.Exc
open Mathri.Exp2.F64.AnyMode.Data (T512)
open FloatLib.Floats

/-- `mathri_siluf_cr`. -/
def fn : Mathri.IR.Fn1 :=
  gateFn (siluCFIR T512) Silu.wB Silu.wE X H "mathri_siluf_cr"

/-- **`mathri_siluf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.siluf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : SiluSpec32RM m (fn.runM m) := by
  rw [show fn.runM m = gateF m (siluCF T512) Silu.wB Silu.wE X from
    funext (gateFn_runM (siluCFIR_ok _) m Silu.wB Silu.wE CR.Gen.hashOK _)]
  exact gateF_spec silu_eq siluS_real silu_bounds siluCF_err CR.Gen.ok Mathri.TMD.siluf_cell m

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x)
    (hf : silu (Mathri.F32.val x) ≠ 0) :
    Mathri.F32.IsRound m (silu (Mathri.F32.val x)) (fn.runM m x) :=
  (spec m).1 x hx fun h => hf (by rw [h, silu_zero])

/-- `mathri_siluf_cr` with FMA in round-to-nearest. -/
def cr : CertifiedSilufCR where
  fn := fn
  theorem_ := "Mathri.Special.Silu.F32.CR.Fma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    actSpec32CR_of_RM silu_eq siluS_real (spec .nearest)

end Mathri.Special.Silu.F32.CR.Fma
