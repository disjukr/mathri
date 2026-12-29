/-
What the first quadrant of the binary64 `ellint_3` gives (`QOk`), for the parameters it computes with (`νe`, `me`): `ν = 1` and
`k² = 1` are replaced by numbers a little below 1.
-/
module

public import Mathri.Special.F64.EllStart
public import Mathri.Special.Real.EllP
public import Mathri.Special.Real.EllPHalf

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real _root_.Real

/-- The parameters of the program. -/
noncomputable def νe (n : Binary64) : ℝ := if val n = 1 then 1 - 1 / 2 ^ 200 else val n
noncomputable def me (k : Binary64) : ℝ := if val k = 1 then 1 - 1 / 2 ^ 201 else val k ^ 2

/-- `|sin φ|/(|1 - ν sin²φ|Δ)`, at most `|φ·∂Π/∂φ|`. -/
noncomputable def gG (ν m φ : ℝ) : ℝ := |sin φ| / (|1 - ν * sin φ ^ 2| * dl m φ)

/-- `p` for `Π(ν, r)`, `0 < r ≤ π/2`. For `1 < ν` the parts are `Π = T - X`; the first bound on `E` is for the angles beyond `π/2`,
the second for this quadrant. -/
structure QOk (ν m r : ℝ) (p : Pair) : Prop where
  f1 : Fin64 p.1
  f2 : Fin64 p.2
  b1 : |val p.1| ≤ 2 ^ 800
  b2 : |val p.2| ≤ 2 ^ 800
  below : ν < 1 → |val p.1 + val p.2 - incP ν m r| ≤ 437 / 1000 / 2 ^ 53 * incP ν m r ∧ |val p.2| ≤ 1 / 2 ^ 48 * incP ν m r
  above : 1 < ν → ∃ T E, incP ν m r = T - incX (m / ν) m r ∧ 0 ≤ T ∧ 0 ≤ E ∧ E + 19 / 100 * T ≤ 49 / 100 * gG ν m r ∧
    437 / 1000 * incX (m / ν) m r + E ≤ 4996 / 10000 * |incP ν m r| + 49 / 100 * gG ν m r ∧
    |val p.1 + val p.2 - incP ν m r| ≤ (437 / 1000 * incX (m / ν) m r + E) / 2 ^ 53 ∧ |val p.2| ≤ 1 / 2 ^ 48 * (T + incX (m / ν) m r + gG ν m r)

end Mathri.Special.Ellint3.F64
