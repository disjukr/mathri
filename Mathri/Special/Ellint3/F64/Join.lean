/-
`Π(ν, φ)` past `π/2` (`joinP`): with `φ = jπ + σ r` and the pair `q` of `Π(ν, r)`,

    2j·Π(ν, π/2) + σ·Π(ν, r),   2j = (φ - σ r)·(2/π),

the complete integral by `Mathri.Special.CompEllint3.F64.compS` in six steps. `z` is the pair of `σ r`. `φ` and the result are taken times
a power of two `xs`, for a `φ` so large that the products would overflow.
-/
module

public import Mathri.Special.CompEllint3.F64.Pair

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

/-- `2/π`. -/
def p2oPi : Pair := (d64 0x3fe45f306dc9c883, d64 0xbc86b01ec5417056)

/-- `2j·xs`. -/
def turnP (b : Bool) (x xs : Binary64) (z : Pair) : Pair :=
  pMul b (pAd2 (x * xs, d64 0) (-(xs * z.1), -(xs * z.2))) p2oPi

/-- `2j·xs·Π(ν, π/2)`. -/
def perP (b : Bool) (k n x xs : Binary64) (z : Pair) : Pair :=
  let c := compS b true k n
  let v := pMul b c.v (turnP b x xs z)
  (v.1 * c.s1 * c.s2, v.2 * c.s1 * c.s2)

/-- `xs·Π(ν, φ)`; `sg` is `σ`. -/
def joinP (b : Bool) (k n x xs sg : Binary64) (z q : Pair) : Pair :=
  if d64 0x3ff921fb54442d18 < x then pAd2 (perP b k n x xs z) (sg * xs * q.1, sg * xs * q.2) else q

end Mathri.Special.Ellint3.F64
