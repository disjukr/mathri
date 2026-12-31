/-
`mathri_siluf_in` with FMA: `Mathri.Special.Silu.F32.IN.Gen`, which is the program without FMA, around
the core `Mathri.Special.Silu.siluCFIR`.
-/
module

public import Mathri.Special.Silu.F32.IN.Gen
public import Mathri.Special.Silu.F32.Fma

@[expose] public section

namespace Mathri.Special.Silu.F32.IN.Fma

open Mathri.Special.Silu
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_siluf_in`. -/
def fn : Mathri.IR.Fn1I :=
  gateInFn (siluCFIR T512) Silu.wB Silu.wE CR.Exc.X CR.Exc.H "mathri_siluf_in"

/-- **`mathri_siluf_in` with FMA keeps its promise in every rounding mode**, under
`Mathri.TMD.siluf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : SiluSpec32In (fn.runM m) := by
  rw [show fn.runM m = _ from
    funext (gateInFn_runM (siluCFIR_ok _) m Silu.wB Silu.wE CR.Gen.hashOK _)]
  exact gateInF_spec silu_eq siluS_real silu_bounds siluCF_err CR.Gen.ok Mathri.TMD.siluf_cell m

/-- The enclosure. -/
def certified : CertifiedSilufIn where
  fn := fn
  theorem_ := "Mathri.Special.Silu.F32.IN.Fma.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_siluf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := silufIn
  onRun f := SiluSpec32In f
  promise_iff f := by
    show SiluSpec32In f.run ↔ SiluSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Silu.F32.IN.Fma.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Silu.F32.IN.Fma.spec"

end Mathri.Special.Silu.F32.IN.Fma
