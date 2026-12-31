/-
The interval version of the binary64 `exp10m1` for `2^-1020 ≤ |x| < 2^-68`: the ends of `x·log 10`
(`Mathri.IR.Exp.tinyIn`) in front of the slow path, in every rounding mode.
-/
module

public import Mathri.F64.TinyIn
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.F64.CR.Trivial
import Mathri.Exp10m1.Real
import Mathri.F64.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `f` with the ends of `x·log 10` in front of its slow path. -/
def exp10m1TinyIn (f : Fn1DI) : Fn1DI := f.tinyIn 0x40026bb1b8000000 0x3e5daaa8ac16ea57 0x3bb0000000000000#64

private theorem c_ok : TinyC 0x40026bb1b8000000 0x3e5daaa8ac16ea57 (Real.log 10) := by
  have a := of_decodes (w := 0x40026bb1b8000000) (q := 38630967 / 2 ^ 24) (by decide +kernel)
  have b := of_decodes (w := 0x3e5daaa8ac16ea57) (q := 8350415743019607 / 2 ^ 78) (by decide +kernel)
  have a2 : val (ExecFloat.Binary.ofNatBits 0x40026bb1b8000000 : Binary64) = 38630967 / 2 ^ 24 := by
    rw [a.2]; norm_num
  have b2 : val (ExecFloat.Binary.ofNatBits 0x3e5daaa8ac16ea57 : Binary64) = 8350415743019607 / 2 ^ 78 := by
    rw [b.2]; norm_num
  refine ⟨⟨38630967, 24, by norm_num, by norm_num, a.1, by rw [a2]; norm_num⟩, by rw [a2]; norm_num,
    by rw [a2]; norm_num, b.1, by rw [b2]; norm_num, ?_⟩
  rw [a2, b2]
  have h := ln10_256
  unfold l10N l54N Mathri.Real.ln2N256 at h
  push_cast at h
  norm_num at h
  refine abs_le.2 ⟨?_, ?_⟩
  · have := h.2; norm_num at this ⊢; linarith only [this]
  · have := h.1; norm_num at this ⊢; linarith only [this]

/-- **The program with the block encloses strictly** in the mode `m` if the program does. -/
theorem exp10m1TinyIn_spec {f : Fn1DI} {m : Mode} (h : Exp10m1Spec64In (f.runM m)) :
    Exp10m1Spec64In ((exp10m1TinyIn f).runM m) := by
  have wS : wordAbs (0x3bb0000000000000#64).toNat = 1 / 2 ^ 68 := by unfold wordAbs; norm_num
  have cs : ∀ x, (exp10m1TinyIn f).runM m x = f.runM m x ∨ (Fin64 x ∧ val x ≠ 0 ∧
      EnclX ((exp10m1TinyIn f).runM m x).1 ((exp10m1TinyIn f).runM m x).2 (e10m1 (val x))) := fun x => by
    refine (tinyIn_runM m f _ _ _ f.name x).imp id fun h => ?_
    obtain ⟨a, b, -, c⟩ := tinyIn_ends m c_ok (v := e10m1 (val x)) (by decide) (by decide) h.1
      fun h => by rw [wS] at h; exact exp10m1_tiny h
    exact ⟨a, b, by unfold exp10m1TinyIn; rw [h.2]; exact c⟩
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases cs x with e | e
    · rw [e]; exact g1 x hx
    · exact e.2.2
  · rcases cs x with e | e
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (cs _).elim (·.trans g3) fun e => absurd e.1 (by decide +kernel)
  · exact (cs _).elim (·.trans g4) fun e => absurd e.1 (by decide +kernel)

theorem exp10m1TinyIn_sound {f : Fn1DI} (h : Exp10m1Spec64In f.run) : Exp10m1Spec64In (exp10m1TinyIn f).run := by
  rw [← Fn1DI.runM_nearest] at h ⊢
  exact exp10m1TinyIn_spec h

end Mathri.Exp10m1
