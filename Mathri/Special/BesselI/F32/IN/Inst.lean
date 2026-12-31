/-
`mathri_i0f_in` and `mathri_i1f_in` (docs/besseli.md): the strict enclosures, on the kernels, the
exceptions and the axioms of the `_cr` programs (`Mathri.Special.BesselI.F32.CR.Inst`), with FMA and without.
`_cr` takes its directed modes from them. Their series is four coefficients at a time
(`Mathri.Special.BesselI.polyIR` with `q`), but Horner's scheme in `t` in the SPMD versions on targets with
FMA (`…Spmd`, `Mathri.Registry.Entries.inSpmd`).
-/
module

public import Mathri.Special.BesselI.F32.CR.Inst

@[expose] public section

namespace Mathri.Special.BesselI.F32.IN.Inst

open Mathri.Special.BesselI Mathri.Special.BesselI.F32.Data Mathri.Special.BesselI.F32.CR.Data Mathri.Special.BesselI.F32.CR.Inst
  Mathri.Special.BesselI.F32.CR.ExcOK

theorem i0_run (fm : Bool) (name : String) : I0Spec32In (IR.Fn1I.mk name
    (besInIR true fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H)).run := by
  rw [besIn_run i0_hash]
  exact i0In_spec (i0_cell true fm)

/-- `mathri_i0f_in` with FMA. -/
def i0f_in : CertifiedI0fIn where
  fn := ⟨"mathri_i0f_in",
    besInIR true true false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H⟩
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i0f_in"
  sound := i0_run true _

/-- `mathri_i0f_in` without FMA. -/
def i0f_inNoFma : CertifiedI0fIn where
  fn := ⟨"mathri_i0f_in",
    besInIR true false false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H⟩
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i0f_inNoFma"
  sound := i0_run false _

theorem i1_run (fm : Bool) (name : String) : I1Spec32In (IR.Fn1I.mk name
    (besInIR true fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H)).run := by
  rw [besIn_run i1_hash]
  exact i1In_spec (i1_cell true fm)

/-- `mathri_i1f_in` with FMA. -/
def i1f_in : CertifiedI1fIn where
  fn := ⟨"mathri_i1f_in",
    besInIR true true true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H⟩
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i1f_in"
  sound := i1_run true _

/-- `mathri_i1f_in` without FMA. -/
def i1f_inNoFma : CertifiedI1fIn where
  fn := ⟨"mathri_i1f_in",
    besInIR true false true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H⟩
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i1f_inNoFma"
  sound := i1_run false _

theorem i0_runSpmd (fm : Bool) (name : String) : I0Spec32In (IR.Fn1I.mk name
    (besInIR false fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H)).run := by
  rw [besIn_run i0_hash]
  exact i0In_spec (i0_cell false fm)

theorem i1_runSpmd (fm : Bool) (name : String) : I1Spec32In (IR.Fn1I.mk name
    (besInIR false fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H)).run := by
  rw [besIn_run i1_hash]
  exact i1In_spec (i1_cell false fm)

/-- `mathri_i0f_in` in the SPMD versions: Horner's scheme in `t`. -/
def i0f_inSpmd : CertifiedI0fIn where
  fn := ⟨"mathri_i0f_in",
    besInIR false true false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H⟩
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i0f_inSpmd"
  sound := i0_runSpmd true _

/-- `mathri_i1f_in` in the SPMD versions: Horner's scheme in `t`. -/
def i1f_inSpmd : CertifiedI1fIn where
  fn := ⟨"mathri_i1f_in",
    besInIR false true true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H⟩
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i1f_inSpmd"
  sound := i1_runSpmd true _

end Mathri.Special.BesselI.F32.IN.Inst
