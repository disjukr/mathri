/-
The real functions of the complex programs of the directed modes (`Mathri.Complex.RealsM`): the
FMA-free programs that `mathri_<func>_p0` runs in a directed mode. With FMA the names run other programs,
of the same promises.
-/
module

public import Mathri.Complex.RealsM
public import Mathri.Sin.F64.AnyMode.NoFma.Inst
public import Mathri.Cos.F64.AnyMode.NoFma.Inst
public import Mathri.Sinh.F64.AnyMode.NoFma.Inst
public import Mathri.Exp.F64.AnyMode.NoFma.Inst
import Mathri.IR.Mode64
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/- What runs for each program when the printer builds `realsM`: its name, which is all the printer
reads (`Mathri.Emit.publicCR?`). The bodies are large for Lean's interpreter. -/
def sinName : Fn1D := ⟨"mathri_sin_p0_public", v# 0⟩
def cosName : Fn1D := ⟨"mathri_cos_p0_public", v# 0⟩
def sinhName : Fn1D := ⟨"mathri_sinh_p0_public", v# 0⟩
def coshName : Fn1D := ⟨"mathri_cosh_p0_public", v# 0⟩
def expName : Fn1D := ⟨"mathri_exp_p0_public", v# 0⟩

@[implemented_by sinName]
def sinM : Fn1D := ⟨"mathri_sin_p0_public", Sin.F64.AnyMode.NoFma.Inst.p0.alt.body⟩
@[implemented_by cosName]
def cosM : Fn1D := ⟨"mathri_cos_p0_public", Cos.F64.AnyMode.NoFma.Inst.p0.alt.body⟩
@[implemented_by sinhName]
def sinhM : Fn1D := ⟨"mathri_sinh_p0_public", Sinh.F64.AnyMode.NoFma.Inst.sinh_p0.alt.body⟩
@[implemented_by coshName]
def coshM : Fn1D := ⟨"mathri_cosh_p0_public", Sinh.F64.AnyMode.NoFma.Inst.p0.alt.body⟩

@[implemented_by expName]
def expM : Fn1D := ⟨"mathri_exp_p0_public", Exp.F64.AnyMode.NoFma.Inst.p0.alt.body⟩

@[implemented_by sinName]
def sinN : Fn1D := ⟨"mathri_sin_p0_public", Sin.F64.AnyMode.NoFma.Inst.p0.impl.fn.body⟩
@[implemented_by cosName]
def cosN : Fn1D := ⟨"mathri_cos_p0_public", Cos.F64.AnyMode.NoFma.Inst.p0.impl.fn.body⟩
@[implemented_by sinhName]
def sinhN : Fn1D := ⟨"mathri_sinh_p0_public", Sinh.F64.AnyMode.NoFma.Inst.sinh_p0.impl.fn.body⟩

private theorem run_alt_n (f g : Fn1D) (b : BitVec 64) (x : Binary64) :
    f.runAlt64 g b .nearest x = f.runM .nearest x := by
  rw [Fn1D.runM_nearest]; unfold Fn1D.runAlt64
  exact ite_eq_right (fun h => h.1 rfl)

private theorem fin_cond {x : Binary64} (hx : Fin64 x) {b : BitVec 64}
    (hb : b.toNat = 0x7ff0000000000000) : alt64Cond b x := by
  unfold alt64Cond
  rw [F64.word64_abs_toNat, hb]
  have h1 := (F64.fin_iff_word64 x).1 hx
  have h2 := F64.toNatBits_lt64 x
  omega

private theorem run_alt {f g : Fn1D} {b : BitVec 64} {m : Mode} (hm : m.Dir) {x : Binary64}
    (hx : Fin64 x) (hb : b.toNat = 0x7ff0000000000000) : f.runAlt64 g b m x = g.runM m x := by
  unfold Fn1D.runAlt64
  rw [ite_eq_left_iff.2 (fun h => absurd ⟨hm.ne, fin_cond hx hb⟩ h)]

private theorem faith_of {w : Binary64} {v : ℝ} (h : Fin64 w ∧ |val w - v| ≤ 2 ^ (0 : ℤ) * F64.ulp v) :
    Faith w v := ⟨h.1, by simpa using h.2⟩

def realsM : RealsM where
  sin := sinM
  cos := cosM
  sinh := sinhM
  cosh := coshM
  exp := expM
  sin_ok := fun m hm x hx _ => by
    have h := (Sin.F64.AnyMode.NoFma.Inst.p0.anyMode m hm.inC).1 x hx
    rw [run_alt hm hx (by rfl)] at h
    exact faith_of h
  cos_ok := fun m hm x hx _ => by
    have h := (Cos.F64.AnyMode.NoFma.Inst.p0.anyMode m hm.inC).1 x hx
    rw [run_alt hm hx (by rfl)] at h
    exact faith_of h
  sinh_ok := fun m hm x hx hv => by
    have h := (Sinh.F64.AnyMode.NoFma.Inst.sinh_p0.anyMode m hm.inC).1 x hx hv
    rw [run_alt hm hx (by rfl)] at h
    exact faith_of h
  cosh_ok := fun m hm x hx hv => by
    have h := (Sinh.F64.AnyMode.NoFma.Inst.p0.anyMode m hm.inC).1 x hx hv
    rw [run_alt hm hx (by rfl)] at h
    exact faith_of h
  exp_ok := fun m hm x hx hv => by
    have h := (Exp.F64.AnyMode.NoFma.Inst.wide_spec "mathri_exp_p0_any" m hm).1 x hx hv
    exact faith_of h
  sinN := sinN
  cosN := cosN
  sinhN := sinhN
  sinN_ok := fun x hx _ => by
    have h := (Sin.F64.AnyMode.NoFma.Inst.p0.anyMode .nearest (.inl rfl)).1 x hx
    rw [run_alt_n] at h
    exact faith_of h
  cosN_ok := fun x hx _ => by
    have h := (Cos.F64.AnyMode.NoFma.Inst.p0.anyMode .nearest (.inl rfl)).1 x hx
    rw [run_alt_n] at h
    exact faith_of h
  sinhN_ok := fun x hx hv => by
    have h := (Sinh.F64.AnyMode.NoFma.Inst.sinh_p0.anyMode .nearest (.inl rfl)).1 x hx hv
    rw [run_alt_n] at h
    exact faith_of h

end Mathri.Complex
