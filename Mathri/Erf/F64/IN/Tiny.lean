/-
The interval version of the binary64 `erf` for `2^-1020 ≤ |x| < 2^-32`: the ends of `2/√π·x`
(`Mathri.IR.Exp.tinyIn`) in front of the slow path, in every rounding mode.
-/
module

public import Mathri.F64.TinyIn
public import Mathri.Erf.Spec
import Mathri.Erf.F64.CR.Trivial
import Mathri.Erf.F64.Range
import Mathri.F64.Class
import Mathri.Real.Erf

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf)

/-- `f` with the ends of `2/√π·x` in front of its slow path. -/
def erfTinyIn (f : Fn1DI) : Fn1DI := f.tinyIn 0x3ff20dd750000000 0x3e10a6db446b8ea4 0x3df0000000000000#64

private theorem c_ok : TinyC 0x3ff20dd750000000 0x3e10a6db446b8ea4 (2 / √Real.pi) := by
  have a := of_decodes (w := 0x3ff20dd750000000) (q := 37862122 / 2 ^ 25) (by decide +kernel)
  have b := of_decodes (w := 0x3e10a6db446b8ea4) (q := 1171765075829673 / 2 ^ 80) (by decide +kernel)
  have a2 : val (ExecFloat.Binary.ofNatBits 0x3ff20dd750000000 : Binary64) = 37862122 / 2 ^ 25 := by
    rw [a.2]; norm_num
  have b2 : val (ExecFloat.Binary.ofNatBits 0x3e10a6db446b8ea4 : Binary64) = 1171765075829673 / 2 ^ 80 := by
    rw [b.2]; norm_num
  refine ⟨⟨37862122, 25, by norm_num, by norm_num, a.1, by rw [a2]; norm_num⟩, by rw [a2]; norm_num,
    by rw [a2]; norm_num, b.1, by rw [b2]; norm_num, ?_⟩
  rw [a2, b2]
  have h : (37862122 / 2 ^ 25 + 1171765075829673 / 2 ^ 80 : ℚ) - 1 / 2 ^ 76 ≤ (erfK0Encl 130).lo ∧
      (erfK0Encl 130).hi ≤ (37862122 / 2 ^ 25 + 1171765075829673 / 2 ^ 80 : ℚ) + 1 / 2 ^ 76 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at h1 h2
  have c := erfK0Encl_contains 130
  unfold FloatLib.Numerics.RationalInterval.Contains at c
  exact abs_le.2 ⟨by linarith only [h2, c.2], by linarith only [h1, c.1]⟩

/-- **The program with the block encloses strictly** in the mode `m` if the program does. -/
theorem erfTinyIn_spec {f : Fn1DI} {m : Mode} (h : ErfSpec64In (f.runM m)) :
    ErfSpec64In ((erfTinyIn f).runM m) := by
  have wS : wordAbs (0x3df0000000000000#64).toNat = 1 / 2 ^ 32 := by unfold wordAbs; norm_num
  have cs : ∀ x, (erfTinyIn f).runM m x = f.runM m x ∨ (Fin64 x ∧ val x ≠ 0 ∧
      EnclX ((erfTinyIn f).runM m x).1 ((erfTinyIn f).runM m x).2 (erf (val x))) := fun x => by
    refine (tinyIn_runM m f _ _ _ f.name x).imp id fun h => ?_
    obtain ⟨a, b, -, c⟩ := tinyIn_ends m c_ok (v := erf (val x)) (by decide) (by decide) h.1
      fun h => by rw [wS] at h; exact (erf_tiny h).1
    exact ⟨a, b, by unfold erfTinyIn; rw [h.2]; exact c⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e
    · rw [e]; exact g1 x hx
    · exact e.2.2
  · exact (cs _).elim (·.trans g2) fun e => absurd e.1 (by decide +kernel)
  · exact (cs _).elim (·.trans g3) fun e => absurd e.1 (by decide +kernel)
  · rcases cs x with e | e
    · rw [e]; exact g4 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (cs x).elim (·.trans (g5 x hx h0)) fun e => absurd h0 e.2.1

theorem erfTinyIn_sound {f : Fn1DI} (h : ErfSpec64In f.run) : ErfSpec64In (erfTinyIn f).run := by
  rw [← Fn1DI.runM_nearest] at h ⊢
  exact erfTinyIn_spec h

end Mathri.Erf
