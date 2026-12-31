/-
The last rounding of the inverses of the incomplete gamma functions, up to just above the largest binary32 value.
-/
module

public import Mathri.Special.GammaInc.Rt
public import Mathri.F64.Cvt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 FloatLib.Floats Mathri.Special.GammaInc

/-- Within `2^-26` relatively, and `2^-152`. -/
def Close (X : Binary64) (x : ℝ) : Prop := Fin64 X ∧ |val X - x| ≤ 1 / 2 ^ 26 * x + 1 / 2 ^ 152

theorem close_rnd {X : Binary64} {x : ℝ} (h : Close X x) (x0 : 0 ≤ x) (x1 : x ≤ 340282346638528859811704183484516925440 * (1 + 1 / 2 ^ 30)) :
    F32.Fin32 (rndF X) ∧ |F32.val (rndF X) - x| ≤ 2 ^ (0 : ℤ) * F32.ulp x := by
  rcases le_total x 1 with hx | hx
  · exact rnd26 h.1 x0 hx h.2
  obtain ⟨fX, k⟩ := h
  obtain ⟨k1, k2⟩ := abs_le.1 k
  norm_num at k1 k2 x1
  obtain ⟨f, e⟩ := rnd_spec_ovf fX (by linarith only [k1, hx]) (by linarith only [k2, x1])
  refine ⟨f, ?_⟩
  rw [e, zpow_zero, one_mul]
  refine F32.faithful ?_
  have h1 := F32.ulp_ge x
  rw [abs_of_nonneg x0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  norm_num at k h1 ⊢
  linarith only [k, h1, hx]

end Mathri.Special.GammaIncInv.F32
