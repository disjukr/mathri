/-
`mathri_logisticf_in`, `mathri_log1pexpf_in` and `mathri_logitf_in`: the strict enclosures, on the
values and the axioms of the correctly rounded programs (`Mathri.Special.Logistic.F32.CR.Inst`).
-/
module

public import Mathri.Special.Logistic.F32.CR.Inst

@[expose] public section

namespace Mathri.Special.Logistic.F32.IN.Inst

open Mathri.Special.Logistic Mathri.Special.Logistic.F32 F32.CR.Data F32.CR.Inst

/-- `mathri_logisticf_in`, with FMA (`f`) or without. -/
def logisticfIn (f : Bool) : Certified32In DomAll logistic LogisticEnds32 where
  fn := logisticInFn (expFn f) logisticX logisticH "mathri_logisticf_in"
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.Inst.logisticf_in"
    else "Mathri.Special.Logistic.F32.IN.Inst.logisticf_inNoFma"
  sound := by
    rw [logisticInFn_run (expFn f) logisticHash]
    exact lg_in (expFn_rel f) Mathri.TMD.logisticf_cell logisticExc logisticCover logisticBelow

def logisticf_in : Certified32In DomAll logistic LogisticEnds32 := logisticfIn true
def logisticf_inNoFma : Certified32In DomAll logistic LogisticEnds32 := logisticfIn false

/-- `mathri_log1pexpf_in`, with FMA (`f`) or without. -/
def log1pexpfIn (f : Bool) : Certified32In DomAll log1pexp Log1pexpEnds32 where
  fn := log1pexpInFn (expFn f) (log1pFn f) log1pexpX log1pexpH "mathri_log1pexpf_in"
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.Inst.log1pexpf_in"
    else "Mathri.Special.Logistic.F32.IN.Inst.log1pexpf_inNoFma"
  sound := by
    rw [log1pexpInFn_run (expFn f) (log1pFn f) log1pexpHash]
    exact sp_in (expFn_rel f) (log1pFn_rel f) Mathri.TMD.log1pexpf_cell log1pexpExc log1pexpCover

def log1pexpf_in : Certified32In DomAll log1pexp Log1pexpEnds32 := log1pexpfIn true
def log1pexpf_inNoFma : Certified32In DomAll log1pexp Log1pexpEnds32 := log1pexpfIn false

/-- `mathri_logitf_in`, with FMA (`f`) or without. -/
def logitfIn (f : Bool) : Certified32In DomUnit logit LogitEnds32 where
  fn := logitInFn (log1pFn f) logitX logitH "mathri_logitf_in"
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.Inst.logitf_in"
    else "Mathri.Special.Logistic.F32.IN.Inst.logitf_inNoFma"
  sound := by
    rw [logitInFn_run (log1pFn f) logitHash]
    exact lt_in (log1pFn_rel f) Mathri.TMD.logitf_cell logitExc logitCover

def logitf_in : Certified32In DomUnit logit LogitEnds32 := logitfIn true
def logitf_inNoFma : Certified32In DomUnit logit LogitEnds32 := logitfIn false

end Mathri.Special.Logistic.F32.IN.Inst
