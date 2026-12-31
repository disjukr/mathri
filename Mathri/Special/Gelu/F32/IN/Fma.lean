/-
`mathri_geluf_in` with FMA: `Mathri.Special.Gelu.F32.IN.Gen`, which is the program without FMA, around
the core `Mathri.Special.Gelu.geluCFIR`.
-/
module

public import Mathri.Special.Gelu.F32.IN.Gen
public import Mathri.Special.Gelu.F32.Fma

@[expose] public section

namespace Mathri.Special.Gelu.F32.IN.Fma

open Mathri.Special.Silu Mathri.Special.Gelu
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_geluf_in`. -/
def fn : Mathri.IR.Fn1I :=
  gateInFn (geluCFIR T512 F32.Data.words) Gelu.wB Gelu.wE CR.Exc.X CR.Exc.H "mathri_geluf_in"

/-- **`mathri_geluf_in` with FMA keeps its promise in every rounding mode**, under
`Mathri.TMD.geluf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : GeluSpec32In (fn.runM m) := by
  rw [show fn.runM m = _ from
    funext (gateInFn_runM (geluCFIR_ok _ _) m Gelu.wB Gelu.wE CR.Gen.hashOK _)]
  exact gateInF_spec gelu_eq geluS_real gelu_bounds geluCF_err CR.Gen.ok Mathri.TMD.geluf_cell m

/-- The enclosure. -/
def certified : CertifiedGelufIn where
  fn := fn
  theorem_ := "Mathri.Special.Gelu.F32.IN.Fma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_geluf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := gelufIn
  onRun f := GeluSpec32In f
  promise_iff f := by
    show GeluSpec32In f.run ↔ GeluSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Gelu.F32.IN.Fma.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Gelu.F32.IN.Fma.spec"

end Mathri.Special.Gelu.F32.IN.Fma
