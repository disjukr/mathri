/-
The entries of `Mathri.Registry.altModes64` of the `sinh`, `cosh` and `tanh` programs on tables with the trivial
results in front of their slow paths (`Mathri.Sinh.F64.QuickInst`): those of `Mathri.Sinh.F64.AnyMode.TabInst`,
whose programs they take the place of.
-/
module

public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.AnyMode.TanhInst
public import Mathri.Sinh.F64.QuickInst

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.QuickTabInst

open Mathri.Sinh Mathri.IR Mathri.Sinh.F64.AnyMode.Inst Mathri.Sinh.F64.AnyMode.TanhInst

/-- `mathri_sinh_p0`, `anySinh` (as `mathri_sinh_p0_any`) outside round-to-nearest. -/
def sinh_p0 : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.QuickInst.sinhP0,
    Inst.anySinh "mathri_sinh_p0_any", wCoshAny,
    fun m hm => Inst.sinh_alt64_spec le_rfl Sinh.F64.QuickInst.sinhP0.sound (Inst.anySinh_spec _) (Inst.anySinh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.QuickTabInst.sinh_p0"⟩

/-- `mathri_cosh_p0`, `anyCosh` (as `mathri_cosh_p0_any`) outside round-to-nearest. -/
def cosh_p0 : AltMode64 :=
  ⟨cosh, Inst.coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh Sinh.F64.QuickInst.coshP0,
    Inst.anyCosh "mathri_cosh_p0_any", wCoshAny,
    fun m hm => Inst.cosh_alt64_spec le_rfl Sinh.F64.QuickInst.coshP0.sound (Inst.anyCosh_spec _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.QuickTabInst.cosh_p0"⟩

/-- `mathri_tanh_p0`, `anyTanh` (as `mathri_tanh_p0_any`) outside round-to-nearest. -/
def tanh_p0 : AltMode64 :=
  ⟨tanh, TanhInst.tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.QuickInst.tanhP0,
    TanhInst.anyTanh "mathri_tanh_p0_any", wTanhAny,
    fun m hm => TanhInst.tanh_alt64_spec le_rfl Sinh.F64.QuickInst.tanhP0.sound
      (TanhInst.anyTanh_spec _) (TanhInst.anyTanh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.QuickTabInst.tanh_p0"⟩

/-- `mathri_sinh_p5`, `anySinh` (as `mathri_sinh_p5_any`) outside round-to-nearest. -/
def sinh_p5 : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.QuickInst.sinhP5,
    Inst.anySinh "mathri_sinh_p5_any", wCoshAny,
    fun m hm => Inst.sinh_alt64_spec (by decide) Sinh.F64.QuickInst.sinhP5.sound
      (Inst.anySinh_spec _) (Inst.anySinh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.QuickTabInst.sinh_p5"⟩

/-- `mathri_cosh_p5`, `anyCosh` (as `mathri_cosh_p5_any`) outside round-to-nearest. -/
def cosh_p5 : AltMode64 :=
  ⟨cosh, Inst.coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh Sinh.F64.QuickInst.coshP5,
    Inst.anyCosh "mathri_cosh_p5_any", wCoshAny,
    fun m hm => Inst.cosh_alt64_spec (by decide) Sinh.F64.QuickInst.coshP5.sound (Inst.anyCosh_spec _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.QuickTabInst.cosh_p5"⟩

/-- `mathri_tanh_p2_tab`, `anyTanh` (as `mathri_tanh_p2_tab_any`) outside round-to-nearest. -/
def tanh_p2 : AltMode64 :=
  ⟨tanh, TanhInst.tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.QuickInst.tanhP2,
    TanhInst.anyTanh "mathri_tanh_p2_tab_any", wTanhAny,
    fun m hm => TanhInst.tanh_alt64_spec (by decide) Sinh.F64.QuickInst.tanhP2.sound
      (TanhInst.anyTanh_spec _) (TanhInst.anyTanh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.QuickTabInst.tanh_p2"⟩

end Mathri.Sinh.F64.AnyMode.QuickTabInst
