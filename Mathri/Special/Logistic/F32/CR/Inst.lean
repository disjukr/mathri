/-
`mathri_logisticf_cr`, `mathri_log1pexpf_cr` and `mathri_logitf_cr` (docs/logistic.md): correctly
rounded in round-to-nearest under the axioms of `Mathri.Special.Logistic.F32.CR.TMD`, each with FMA
and without, on the main path of binary64 `e^x` (`Mathri.Special.Logistic.F32.Exp`) and of
`log(1 + t)` (`Mathri.Special.Logistic.F32.Log`). The directed modes run the interval versions
(`Mathri.Special.Logistic.F32.IN.Inst`).
-/
module

public import Mathri.Special.Logistic.F32.Shell
public import Mathri.Special.Logistic.F32.CR.Data
public import Mathri.Special.Logistic.F32.Exp
public import Mathri.Special.Logistic.F32.Log

@[expose] public section

namespace Mathri.Special.Logistic.F32.CR.Inst

open Mathri.Special.Logistic Mathri.Special.Logistic.F32 Data

theorem logisticBelow : excLt18 logisticX = true := by decide +kernel

/-- `mathri_logisticf_cr`, with FMA (`f`) or without. -/
def logisticfCR (f : Bool) : Certified32CR DomAll logistic LogisticEnds32 where
  fn := logisticCRFn (expFn f) logisticX logisticH "mathri_logisticf_cr"
  theorem_ := if f then "Mathri.Special.Logistic.F32.CR.Inst.logisticf_cr"
    else "Mathri.Special.Logistic.F32.CR.Inst.logisticf_crNoFma"
  sound := by
    rw [logisticCRFn_run (expFn f) logisticHash]
    exact lg_cr (expFn_rel f) Mathri.TMD.logisticf_cell logisticExc logisticCover logisticBelow

def logisticf_cr : Certified32CR DomAll logistic LogisticEnds32 := logisticfCR true
def logisticf_crNoFma : Certified32CR DomAll logistic LogisticEnds32 := logisticfCR false

/-- `mathri_log1pexpf_cr`, with FMA (`f`) or without. -/
def log1pexpfCR (f : Bool) : Certified32CR DomAll log1pexp Log1pexpEnds32 where
  fn := log1pexpCRFn (expFn f) (log1pFn f) log1pexpX log1pexpH "mathri_log1pexpf_cr"
  theorem_ := if f then "Mathri.Special.Logistic.F32.CR.Inst.log1pexpf_cr"
    else "Mathri.Special.Logistic.F32.CR.Inst.log1pexpf_crNoFma"
  sound := by
    rw [log1pexpCRFn_run (expFn f) (log1pFn f) log1pexpHash]
    exact sp_cr (expFn_rel f) (log1pFn_rel f) Mathri.TMD.log1pexpf_cell log1pexpExc log1pexpCover

def log1pexpf_cr : Certified32CR DomAll log1pexp Log1pexpEnds32 := log1pexpfCR true
def log1pexpf_crNoFma : Certified32CR DomAll log1pexp Log1pexpEnds32 := log1pexpfCR false

/-- `mathri_logitf_cr`, with FMA (`f`) or without. -/
def logitfCR (f : Bool) : Certified32CR DomUnit logit LogitEnds32 where
  fn := logitCRFn (log1pFn f) logitX logitH "mathri_logitf_cr"
  theorem_ := if f then "Mathri.Special.Logistic.F32.CR.Inst.logitf_cr"
    else "Mathri.Special.Logistic.F32.CR.Inst.logitf_crNoFma"
  sound := by
    rw [logitCRFn_run (log1pFn f) logitHash]
    exact lt_cr (log1pFn_rel f) Mathri.TMD.logitf_cell logitExc logitCover

def logitf_cr : Certified32CR DomUnit logit LogitEnds32 := logitfCR true
def logitf_crNoFma : Certified32CR DomUnit logit LogitEnds32 := logitfCR false

end Mathri.Special.Logistic.F32.CR.Inst
