/-
`mathri_erf_cr` with FMA with the trivial results in front of its call for the inputs outside its rows
(`Mathri.Erf.erfRowLinFn`): `Mathri.Erf.F64.CR.Row.Gen` with the block, under the same C name.
-/
module

public import Mathri.Erf.F64.CR.Trivial
public import Mathri.Erf.F64.CR.Row.Gen

@[expose] public section

namespace Mathri.Erf.F64.CR.QuickInst

open Mathri.Erf Mathri.F64
open Mathri.Erf.F64.Row

/-- `mathri_erf_cr`, with FMA. -/
def fn : Mathri.IR.Fn1D := erfRowLinFn true Data.T "erf_cr_slow" "erf_cr_dir" GenFma.fn "mathri_erf_cr"

/-- **It rounds `erf x` in every rounding mode `m`**, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x)
    (h0 : FloatLib.Numerics.erf (val x) ≠ 0) :
    IsRound m (FloatLib.Numerics.erf (val x)) (fn.runM m x) :=
  erfRowLin_isRound true Cert.ok GenFma.isRound _ _ _ m hx h0

/-- It in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfCR where
  fn := fn
  theorem_ := "Mathri.Erf.F64.CR.QuickInst.cr"
  sound := erfRowLin_spec true Cert.ok GenFma.cr.sound _ _ _
  noFail := erfRowLinFn_noFail true _ _ _ _ GenFma.cr.noFail

end Mathri.Erf.F64.CR.QuickInst
