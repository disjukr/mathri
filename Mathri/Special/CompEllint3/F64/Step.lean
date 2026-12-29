/-
The steps of the arithmetic-geometric mean of `Mathri.Special.Real.CelInt` in pairs, and its end: the state `(a, b, P, A, W)`
stands for `cJ(a, b, P, A, W)`.

- `cjStep`: a step;
- `cjTail`: a last step, and what remains by `Mathri.Real.CS.Gap.tail`: `cjD`, in doubles, on `A`, times `cjK`, `(π/2)/agm(a, b)`
  by the series of `ell1F`;
- `cjSix`: `cjTail` after four more steps.
-/
module

public import Mathri.Special.F64.EllStep
public import Mathri.Special.F64.EllEnd
public import Mathri.Special.F64.EllPoly

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

/-- A state in pairs. -/
structure CVars where
  a : Pair
  b : Pair
  P : Pair
  A : Pair
  W : Pair

/-- A step. -/
def cjStep (b : Bool) (s : CVars) : CVars :=
  let m := pMul b s.a s.b
  let g := pDiv b m s.P
  ⟨gMeanA s.a s.b, pSqrt b m, gMeanA s.P g, gMeanA s.A (pDiv b s.W s.P), gMeanA (pMul b s.A g) s.W⟩

/-- `E/(2P) + E'/(2P') + E''/(a'' + P'')`, `E = W - P A`, in doubles. -/
def cjD (b : Bool) (s : CVars) : Binary64 :=
  let q := pMul b s.P s.A
  let E := (s.W.1 - q.1) + (s.W.2 - q.2)
  let i := d64 0x3ff0000000000000 / s.P.1
  let g := s.a.1 * s.b.1 * i
  let F := E * d64 0x3fd0000000000000 * pFm b (-g) i (d64 0x3ff0000000000000)
  let R := d64 0x3fe0000000000000 * (s.P.1 + g)
  let x := d64 0x3fe0000000000000 * (s.a.1 + s.b.1)
  let y := d64 0x3fe0000000000000 * (s.a.1 - s.b.1)
  let j := d64 0x3ff0000000000000 / R
  let h := pFm b x x (-(d64 0x3fe0000000000000 * (y * y))) * j
  let e := F * d64 0x3fd0000000000000 * pFm b (-h) j (d64 0x3ff0000000000000)
  pFm b (d64 0x3fe0000000000000 * E) i (pFm b (d64 0x3fe0000000000000 * F) j
    (e / (pFm b (y * y) (i * d64 0xbfd0000000000000) x + d64 0x3fe0000000000000 * (R + h))))

/-- `π/2`. -/
def pPio2 : Pair := (d64 0x3ff921fb54442d18, d64 0x3c91a62633145c07)

/-- `(π/2)/agm(a, b)`, `x = (a + b)/2`. -/
def cjK (fma : Bool) (a b x : Pair) : Pair :=
  let r := pDiv fma pPio2 x
  let v := endF a b * r.1
  let m := v * (v * d64 0x3fd9f02f6222c720)
  pF2 r.1 (pFm fma r.1 (m * p0F fma m) r.2)

/-- The integral, by one more step. -/
def cjTail (b : Bool) (s : CVars) : Pair :=
  let t := cjStep b s
  pMul b (pF2 t.A.1 (t.A.2 + cjD b t)) (cjK b s.a s.b t.a)

/-- The integral, by five more steps. -/
def cjSix (b : Bool) (s : CVars) : Pair := cjTail b (cjStep b (cjStep b (cjStep b (cjStep b s))))

end Mathri.Special.CompEllint3.F64
