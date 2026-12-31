/-
`mathri_geluf_cr` with FMA: the shell, the exceptions and the axiom of
`Mathri.Special.Gelu.F32.CR.Gen`, which is the program without FMA, around the core
`Mathri.Special.Gelu.geluCFIR`.
-/
module

public import Mathri.Special.Gelu.F32.CR.Gen
public import Mathri.Special.Gelu.F32.Fma

@[expose] public section

namespace Mathri.Special.Gelu.F32.CR.Fma

open Mathri.Special.Silu Mathri.Special.Gelu Mathri.CellPoly Mathri.Special.Gelu.F32.CR.Exc
open Mathri.Exp2.F64.AnyMode.Data (T512)
open FloatLib.Floats

/-- `mathri_geluf_cr`. -/
def fn : Mathri.IR.Fn1 :=
  gateFn (geluCFIR T512 F32.Data.words) Gelu.wB Gelu.wE X H "mathri_geluf_cr"

/-- **`mathri_geluf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.geluf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : GeluSpec32RM m (fn.runM m) := by
  rw [show fn.runM m = gateF m (geluCF T512 F32.Data.words) Gelu.wB Gelu.wE X from
    funext (gateFn_runM (geluCFIR_ok _ _) m Gelu.wB Gelu.wE CR.Gen.hashOK _)]
  exact gateF_spec gelu_eq geluS_real gelu_bounds geluCF_err CR.Gen.ok Mathri.TMD.geluf_cell m

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x)
    (hf : gelu (Mathri.F32.val x) ≠ 0) :
    Mathri.F32.IsRound m (gelu (Mathri.F32.val x)) (fn.runM m x) :=
  (spec m).1 x hx fun h => hf (by rw [h, gelu_zero])

/-- `mathri_geluf_cr` with FMA in round-to-nearest. -/
def cr : CertifiedGelufCR where
  fn := fn
  theorem_ := "Mathri.Special.Gelu.F32.CR.Fma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    actSpec32CR_of_RM gelu_eq geluS_real (spec .nearest)

end Mathri.Special.Gelu.F32.CR.Fma
