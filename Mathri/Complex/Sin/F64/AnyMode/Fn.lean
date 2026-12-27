/-
`csin_pe3` and `ccos_pe3` for the directed modes: the programs of `csinh` and `ccosh` for them on
`y + ix` and `-y + ix`, as in round-to-nearest.
-/
module

public import Mathri.Complex.Sin.Promise
public import Mathri.Complex.Sin.F64.PE3.Fn
public import Mathri.Complex.Sinh.F64.AnyMode.Spec

@[expose] public section

namespace Mathri.Complex.Sin

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

def csinAlt (R : RealsM) : Fn2DI := csinFn (Sinh.csinhAlt R)

def ccosAlt (R : RealsM) : Fn2DI := ccosFn (Sinh.ccoshAlt R)

private theorem csinFn_runM (g : Fn2DI) (m : Mode) (x y : Binary64) :
    (csinFn g).runM m x y = (g.runM m y x).swap := rfl

private theorem ccosFn_runM (g : Fn2DI) (m : Mode) (x y : Binary64) :
    (ccosFn g).runM m x y = g.runM m (-y) x := rfl

private theorem neg_neg' (y : Binary64) : - -y = y := by
  rw [← ExecFloat.Binary.ofModel_toModel (- -y), ExecFloat.Binary.toModel_neg,
    ExecFloat.Binary.toModel_neg, Formats.BinaryInterchange.Model.neg_neg,
    ExecFloat.Binary.ofModel_toModel]

/-- A `csinh` with the arguments and the parts exchanged is a `csin`. -/
private theorem csin_of_fn {h : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (hh : Sinh.CsinhSpec64 h p) : CsinSpec64 (fun x y => (h y x).swap) p := by
  refine ⟨fun x y hx hy => ?_, hh.2⟩
  have h1 := hh.1 y x hy hx
  unfold CClose64 c64 at h1 ⊢
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2] at h1
  rw [(csin_parts _ _).1, (csin_parts _ _).2]
  exact ⟨h1.2, h1.1⟩

private theorem csinh_of_csin {F : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (hF : CsinSpec64 F p) : Sinh.CsinhSpec64 (fun a b => (F b a).swap) p := by
  refine ⟨fun x y hx hy => ?_, hF.2⟩
  have h1 := hF.1 y x hy hx
  unfold CClose64 c64 at h1 ⊢
  rw [(csin_parts _ _).1, (csin_parts _ _).2] at h1
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2]
  exact ⟨h1.2, h1.1⟩

private theorem ccos_of_fn {h : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (hh : Sinh.CcoshSpec64 h p) : CcosSpec64 (fun x y => h (-y) x) p := by
  constructor
  · intro x y hx hy
    have h1 := hh.1 (-y) x (F64.neg_fin hy) hx
    unfold CClose64 c64 at h1 ⊢
    rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2, F64.val_neg hy, Real.cosh_neg, Real.sinh_neg,
      neg_mul] at h1
    rw [(ccos_parts _ _).1, (ccos_parts _ _).2]
    exact h1
  · have e : (fun y x => h (- -y) x) = h := by
      funext y x; rw [neg_neg']
    rw [e]; exact hh.2

private theorem ccosh_of_ccos {F : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (hF : CcosSpec64 F p) : Sinh.CcoshSpec64 (fun a b => F b (-a)) p := by
  refine ⟨fun x y hx hy => ?_, hF.2⟩
  have h1 := hF.1 y (-x) hy (F64.neg_fin hx)
  unfold CClose64 c64 at h1 ⊢
  dsimp only at h1 ⊢
  rw [(ccos_parts _ _).1, (ccos_parts _ _).2, F64.val_neg hx, Real.cosh_neg, Real.sinh_neg,
    neg_mul, neg_neg] at h1
  rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2]
  exact h1

section

variable (R : RealsM) {m : Mode} (hm : m.Dir)
include hm

open Classical in
/-- **`csin_pe3` in a directed mode**: the program run in that mode, and `g`, a program keeping the
promise, where `709 < |y| ≤ 1500`. -/
theorem csinAlt_sound {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CsinSpec64 g 3) :
    CsinSpec64 (fun x y => if (Guard.expBand true).holds x y then g x y
      else (csinAlt R).runM m x y) 3 := by
  have h := csin_of_fn (Sinh.csinhAlt_sound R hm (csinh_of_csin hg))
  refine (congrArg (CsinSpec64 · 3) ?_).mp h
  funext x y
  by_cases hb : (Guard.expBand true).holds x y
  · rw [ite_eq_left (show (Guard.expBand false).holds y x from hb), ite_eq_left hb, Prod.swap_swap]
  · rw [ite_eq_right (show ¬ (Guard.expBand false).holds y x from hb), ite_eq_right hb,
      show csinAlt R = csinFn (Sinh.csinhAlt R) from rfl, csinFn_runM]

open Classical in
theorem ccosAlt_sound {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CcosSpec64 g 3) :
    CcosSpec64 (fun x y => if (Guard.expBand true).holds x y then g x y
      else (ccosAlt R).runM m x y) 3 := by
  have h := ccos_of_fn (Sinh.ccoshAlt_sound R hm (ccosh_of_ccos hg))
  refine (congrArg (CcosSpec64 · 3) ?_).mp h
  funext x y
  have e := Guard.expBand_neg x y
  by_cases hb : (Guard.expBand true).holds x y
  · rw [ite_eq_left (e.2 hb), ite_eq_left hb, neg_neg']
  · rw [ite_eq_right (mt e.1 hb), ite_eq_right hb, show ccosAlt R = ccosFn (Sinh.ccoshAlt R) from rfl, ccosFn_runM]

end

end Mathri.Complex.Sin
