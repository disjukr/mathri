/-
`small_end`: the rounding test of the small paths of `Mathri.Sinh.chaCR` and `Mathri.Sinh.shaCR`.
-/
module

public import Mathri.Expm1.F64.AnyMode.Ends
public import Mathri.F64.Mode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR
open Mathri.Expm1 (zwF zw_spec isRound_fin)

set_option exponentiation.threshold 2000

/-- A finite value within the width of `V`, `1/2^60 ≤ |V|`: the small paths' test. -/
theorem small_end (m : Mode) {s l w : Binary64} {V δ : ℝ} (fs : Fin64 s) (fl : Fin64 l)
    (fw : Fin64 w) (hs : |val s| ≤ 1) (hl : |val l| ≤ 1) (hw : |val w| ≤ 1)
    (hV : |val s + val l - V| ≤ δ) (hδ : δ + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w)
    (hV1 : 1 / 2 ^ 60 ≤ |V|) :
    zwF m s l w id = altNaN64 ∨ IsRound m V (zwF m s l w id) := by
  have h80 : (1 : ℝ) ≤ 2 ^ 80 := one_le_pow₀ (by norm_num)
  rcases zw_spec m id fs fl fw (hs.trans h80) (hl.trans h80) (hw.trans h80) hV hδ with
    h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  right
  rw [e]
  refine isRound_fin fy vy (le_trans ?_ hV1)
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Sinh
