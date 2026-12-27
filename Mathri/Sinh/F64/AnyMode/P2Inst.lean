/-
The entries of `Mathri.Registry.altModes64` of `sinh_p2` and `cosh_p2`: in the directed modes they
run the faithful programs of every mode of `Mathri.Sinh.F64.AnyMode.Inst`, each under a name of its
own.
-/
module

public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.P2.Inst
public import Mathri.Sinh.F64.QuickInst

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.P2Inst

open Mathri.Sinh Mathri.IR Mathri.Sinh.F64.AnyMode.Inst

/-- `mathri_sinh_p2`, `anySinh` (as `mathri_sinh_p2_any`) outside round-to-nearest. -/
def sinh_p2 : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.P2.Inst.sinh_p2,
    Inst.anySinh "mathri_sinh_p2_any", wCoshAny,
    fun m hm => Inst.sinh_alt64_spec (by decide) Sinh.F64.P2.Inst.sinh_p2.sound
      (Inst.anySinh_spec _) (Inst.anySinh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.P2Inst.sinh_p2"⟩

/-- `mathri_cosh_p2`, `anyCosh` (as `mathri_cosh_p2_any`) outside round-to-nearest. -/
def cosh_p2 : AltMode64 :=
  ⟨cosh, Inst.coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh Sinh.F64.QuickInst.coshP2,
    Inst.anyCosh "mathri_cosh_p2_any", wCoshAny,
    fun m hm => Inst.cosh_alt64_spec (by decide) Sinh.F64.QuickInst.coshP2.sound
      (Inst.anyCosh_spec _) m hm,
    "Mathri.Sinh.F64.AnyMode.P2Inst.cosh_p2"⟩

end Mathri.Sinh.F64.AnyMode.P2Inst
