/-
**The accuracy `_pNa`**: within `2^N` ulp of the result or `2^N` units of the function's amplitude, whichever is larger, for functions that
oscillate about zero with a known amplitude `A` (`ci`: `1/x`). Next to a zero an ulp of the result is as small as the zero is near, which no
one knows; the unit `2^-24·A` (`2^-53·A`) is about an ulp of what the function reaches between two zeros. It is that of an error in ulps
wherever `|f|` is not well below `A`, and `A = 0` asks for ulps alone.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.EFT
public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats

/-- `y` is finite and within `2^n·max(ulp v, 2^-24·A)` of `v`. -/
def AmpClose (y : Binary32) (v A : ℝ) (n : ℤ) : Prop := Fin32 y ∧ |val y - v| ≤ 2 ^ n * max (ulp v) (2 ^ (-24 : ℤ) * A)

/-- A stronger accuracy implies a weaker one. -/
theorem AmpClose.mono {y : Binary32} {v A : ℝ} {m n : ℤ} (h : AmpClose y v A m) (hmn : m ≤ n) : AmpClose y v A n :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
    (((mul_nonneg (by positivity) (abs_nonneg v)).trans (ulp_ge v)).trans (le_max_left _ _)))⟩

end Mathri.F32

namespace Mathri.F64

open FloatLib.Floats

/-- `y` is finite and within `2^n·max(ulp v, 2^-53·A)` of `v`. -/
def AmpClose (y : Binary64) (v A : ℝ) (n : ℤ) : Prop := Fin64 y ∧ |val y - v| ≤ 2 ^ n * max (ulp v) (2 ^ (-53 : ℤ) * A)

/-- A stronger accuracy implies a weaker one. -/
theorem AmpClose.mono {y : Binary64} {v A : ℝ} {m n : ℤ} (h : AmpClose y v A m) (hmn : m ≤ n) : AmpClose y v A n :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
    (((mul_nonneg (by positivity) (abs_nonneg v)).trans (ulp_ge v)).trans (le_max_left _ _)))⟩

end Mathri.F64
