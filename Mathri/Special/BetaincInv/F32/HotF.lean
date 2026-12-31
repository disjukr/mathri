/-
The fast path from a start in binary64 (docs/betainc_reg_inv.md): `zbF` takes the smaller of the start's `x`, `y` as a binary32, evaluates the
forward function's small form or fraction there and takes one step; `ubF` steps from the uniform form at the start itself. `finF` is the step, with
its check, and the result; `C` is the result of the slow path.
-/
module

public import Mathri.Special.BetaincInv.F32.Point
public import Mathri.Special.BetaincReg.F32.Mid

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32
open St

/-- `-2^-20`, `2^-149`. -/
def wm20 : Nat := 0xbeb0000000000000
def w149 : Nat := 0x36a0000000000000

def orb (p q : Bool) : Bool := if p then true else q
def andb (p q : Bool) : Bool := if p then q else false

/-- The check of the step `d`, `F` the residual. -/
def chkG (U G H M F dl : Binary64) : Bool :=
  let DD := ddF dl G
  let AU := ab U
  let GD := G * DD
  let HD := ab H * DD
  let MD := M * (DD * DD)
  andb (andb (andb (decide (AU < f64w z4)) (decide (AU * G < f64w z2))) (andb (decide (AU * ab H < f64w z3)) (decide (AU * AU * M < f64w z8))))
    (andb (orb (andb (andb (decide (DD < f64w a1)) (decide (GD < f64w a1))) (andb (decide (HD < f64w a3)) (decide (MD < f64w a4))))
        (andb (andb (decide (DD < f64w b1)) (decide (GD < f64w b2))) (andb (decide (HD < f64w b3)) (decide (MD < f64w b4)))))
      (decide (ab F < f64w e12 * DD)))

/-- `d` and the residual. -/
def stp (U G H M Sg : Binary64) : Binary64 × Binary64 :=
  let d := d1F U G H M
  let F := resF U G H M Sg d
  (dlF F G H M d, F)

/-- The step and the result: the root of the variable of `Z`, or with `s` that of `W`. `tiny`: the root is below `2^-149` or, with `up`, above
`1 - 2^-149`. -/
def finF (s up tiny ok : Bool) (Z W D R U G : Binary64) (C : Binary32) : Binary32 :=
  let H := hhF G D
  let M := R * Z * W
  let Sg := W - Z
  let t := stp U G H M Sg
  if orb tiny (andb ok (chkG U G H M t.2 t.1)) then
    rndF (if tiny then (if xor s up then cN 1 else cN 0) else (if s then W else Z * (cN 1 + emF t.1)) / denF Z t.1)
  else C

/-- The start's variable `z = x` or, above 1/2, `y`, as a positive binary32 (`2^-149` for what is none). -/
def zF (X Y : Binary64) : Binary64 :=
  let Z := extF (rndF (if c64 wHalf < X then Y else X))
  if c64 w149 < Z then Z else c64 w149

/-- From the small form or the fraction; `K0` is the small form's `K` for the side `uk`. -/
def zbF (f : Bool) (A B P Q R X Y K0 : Binary64) (uk sw : Bool) (C : Binary32) : Binary32 :=
  let big := decide (c64 wHalf < X)
  let Z := zF X Y
  let Y1 := cN 1 - Z
  let A0 := if big then B else A
  let B0 := if big then A else B
  let D := lamF A0 B0 Z
  let up := sideIF A0 B0 Z Y1 R D
  let ok := andb (if c64 wHalf < Z then false else true) (orb (decide (A < cN 8)) (decide (s0F A0 B0 Z < c64 w3 * ab D)))
  let r := xor big up
  let A1 := if r then B else A
  let B1 := if r then A else B
  let V := if r then Q else P
  let W := if r then P else Q
  let z := if up then Y1 else Z
  let w := if up then Z else Y1
  let D1 := if up then -D else D
  let K := if xor r uk then kF A1 B1 V W else K0
  let U := atU f A1 B1 z w D1 R V K
  let G := atG f A1 B1 z w D1 R
  let tiny := andb ok (andb (if c64 w149 < Z then false else true) (decide ((if up then -U else U) < c64 wm20)))
  finF (xor r sw) up tiny ok z w D1 R U G C

/-- `x`, `y`, `s` from the start `D` of `(a+b) x - a`. -/
def uxF (A D R : Binary64) : Binary64 := (A + D) / R
def usF (A B D R : Binary64) : Binary64 := (cN 2 * (A * B) + D * (B - A)) / R

/-- From the uniform form. -/
def ubF (f : Bool) (A B P Q R D : Binary64) (sw : Bool) (C : Binary32) : Binary32 :=
  let r := ge0 D
  let X := uxF A D R
  let Y := uxF B (-D) R
  let S := usF A B D R
  let V := if r then Q else P
  finF (xor r sw) false false true (if r then Y else X) (if r then X else Y) (if r then -D else D) R
    (if c64 w110 < miE A B D then c64 wInf else unirF f A B D S V / ungF f A B D S) (ungF f A B D S) C

/-- Where the uniform form serves. -/
def uokF (A B D R : Binary64) : Bool :=
  if A < cN 8 then false else andb (decide (c64 w3 * ab D < usF A B D R)) (decide (ab D < B))

end Mathri.Special.BetaincInv.F32
