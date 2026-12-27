/-
What a binary32 program needs of the binary64 `log` it calls (`LogAt`): a faithful one has it, and so
does `Mathri.Log.F64.AnyMode.NoFma.Inst.any` in every mode (`Mathri.Special.F32.logAt_any`).
-/
module

public import Mathri.Log.Spec
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.F32

open Mathri.F64 FloatLib.Floats

/-- What a binary32 program needs of its binary64 `log`. -/
def LogAt (L : Binary64 → Binary64) : Prop :=
  ∀ z : Binary64, Fin64 z → 1 / 2 ^ 149 ≤ val z →
    Fin64 (L z) ∧ |val (L z) - Real.log (val z)| ≤ 2 ^ 4 * ulp (Real.log (val z))

theorem LogAt.of_spec {L : Binary64 → Binary64} (h : Mathri.Log.LogSpec64 L 1) : LogAt L := by
  intro z fz hz
  have hz0 : 0 < val z := lt_of_lt_of_le (by positivity) hz
  obtain ⟨f, e⟩ := h.1 z fz hz0
  have u0 : 0 ≤ ulp (Real.log (val z)) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) u0)⟩

end Mathri.Special.F32
