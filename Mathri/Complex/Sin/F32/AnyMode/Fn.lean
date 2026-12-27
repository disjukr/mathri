/-
`csinf_pe0` and `ccosf_pe0` for the directed modes: the programs of `Mathri.Complex.Sinh.F32.AnyMode` on
`y + ix` and `-y + ix`, as `Mathri.Complex.Sin.F32.PE0.Fn` does in round-to-nearest.
-/
module

public import Mathri.Complex.Sin.F32.PE0.Fn
public import Mathri.Complex.Sinh.F32.AnyMode.Spec

@[expose] public section

namespace Mathri.Complex.Sin

open Mathri.IR FloatLib.Floats

/- In a directed mode the two wrappers exchange and negate as they do in round-to-nearest. -/
def csinfAlt (R : RealsM) : Fn2I :=
  { csinfFn (Sinh.csinhfAlt R) with name := "mathri_csinf_pe0_any" }

def ccosfAlt (R : RealsM) : Fn2I :=
  { ccosfFn (Sinh.ccoshfAlt R) with name := "mathri_ccosf_pe0_any" }

variable (R : RealsM) {m : Mode} (hm : m.Dir)
include hm

theorem csinfAlt_sound : CsinSpec32 ((csinfAlt R).runM m) 0 := by
  have e : (csinfAlt R).runM m = fun x y => ((Sinh.csinhfAlt R).runM m y x).swap := by
    funext x y
    unfold csinfAlt csinfFn Fn2I.runM
    simp only [Exp.evalM, pairE]
    rfl
  rw [e]; exact csinf_of_fun (Sinh.csinhfAlt_sound R hm)

theorem ccosfAlt_sound : CcosSpec32 ((ccosfAlt R).runM m) 0 := by
  have e : (ccosfAlt R).runM m = fun x y => (Sinh.ccoshfAlt R).runM m (-y) x := by
    funext x y
    unfold ccosfAlt ccosfFn Fn2I.runM
    simp only [Exp.evalM]
    rfl
  rw [e]; exact ccosf_of_fun (Sinh.ccoshfAlt_sound R hm)

end Mathri.Complex.Sin
