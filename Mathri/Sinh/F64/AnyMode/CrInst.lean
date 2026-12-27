/-
The entries of `Mathri.Registry.dirs64` of `cosh` and `sinh` (`Mathri.AltDir64`): in the directed
modes their `cr` programs run `Mathri.Sinh.chaCRFn` and `Mathri.Sinh.shaCRFn` first, on
`2^-26 ≤ |x| < 708`, and the cold path when they return NaN.
-/
module

public import Mathri.Sinh.F64.AnyMode.CoshCrSpec
public import Mathri.Sinh.F64.AnyMode.SinhCrSpec
public import Mathri.Exp.F64.Inst
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.CrInst

open Mathri.IR Mathri.F64 Mathri.Sinh FloatLib.Floats

/-- `2^-26`: below it the small paths are not proved. -/
def wLo : BitVec 64 := 0x3e50000000000000#64
/-- `708`: the domain of the kernel. -/
def wBnd : BitVec 64 := 0x4086200000000000#64

private theorem cond {x : Binary64} (hl : ¬ alt64Cond wLo x) (hc : alt64Cond wBnd x) :
    Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧ |val x| < 708 := by
  unfold alt64Cond at hl hc
  rw [word64_abs_toNat, show wLo.toNat = 0x3e50000000000000 from rfl] at hl
  rw [word64_abs_toNat, show wBnd.toNat = 0x4086200000000000 from rfl] at hc
  have hf : Fin64 x := (Mathri.Expm1.emAny_cond hc).1
  exact ⟨hf, (Mathri.Expm1.abs_cmp hf (c := 0x3e50000000000000) (by norm_num)
    (show wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 by unfold wordAbs; norm_num)).2 hl,
    (Mathri.Expm1.abs_cmp hf (c := 0x4086200000000000) (by norm_num)
    (show wordAbs 0x4086200000000000 = 708 by unfold wordAbs; norm_num)).1 hc⟩

/-- `mathri_cosh_cr` in the directed modes. -/
def cosh_cr : AltDir64 where
  func := "cosh"
  F := .mk Real.cosh
  alt := chaCRFn Mathri.Exp.F64.Inst.E "mathri_cosh_cr_any"
  lo := wLo
  bound := wBnd
  anyMode := fun m _ x _ hl hc => by
    obtain ⟨hf, h0, h1⟩ := cond hl hc
    rw [chaCRFn_runM, Erased.out_mk]
    exact chaCR_spec Mathri.Exp.F64.Inst.inst m hf h0 h1
  theorem_ := "Mathri.Sinh.F64.AnyMode.CrInst.cosh_cr"

/-- `mathri_sinh_cr` in the directed modes. -/
def sinh_cr : AltDir64 where
  func := "sinh"
  F := .mk Real.sinh
  alt := shaCRFn Mathri.Exp.F64.Inst.E "mathri_sinh_cr_any"
  lo := wLo
  bound := wBnd
  anyMode := fun m _ x _ hl hc => by
    obtain ⟨hf, h0, h1⟩ := cond hl hc
    rw [shaCRFn_runM, Erased.out_mk]
    exact shaCR_spec Mathri.Exp.F64.Inst.inst m hf h0 h1
  theorem_ := "Mathri.Sinh.F64.AnyMode.CrInst.sinh_cr"

end Mathri.Sinh.F64.AnyMode.CrInst
