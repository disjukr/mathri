/-
The values of the words of `geoO`, `farX` and `nearX` (`Mathri.Special.BesselN.F64.OscFn`), as doubles.
-/
module

public import Mathri.Special.BesselN.F64.Run
public import Mathri.Special.BesselN.F64.ProgData

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

variable (b : Bool) (n x : Binary64)

/-- The scale, and the scaled arguments. -/
def oSg : Binary64 := if word 0x5f30000000000000 < x then word 0x1e30000000000000 else word 0x3ff0000000000000
def oXs : Binary64 := x * oSg x
def oNs : Binary64 := n * oSg x
/-- `u² - v²`. -/
def oSq (u v : Binary64) : Binary64 × Binary64 := nrmD (pmul b (t2s u (-v)) (t2s u v))
/-- `r`, scaled. -/
def oR : Binary64 × Binary64 := rootdD b (oSq b (oXs x) (oNs n x))
/-- `1/r`, scaled; `u` and `g`. -/
def oIr : Binary64 := word 0x3ff0000000000000 / (oR b n x).1
def oU : Binary64 := oSg x * oIr b n x
def oG : Binary64 := oNs n x * oIr b n x * (oNs n x * oIr b n x) * oU b n x
/-- `x + r` and `x + n`, scaled. -/
def oE : Binary64 × Binary64 := nrmD ((t2s (oXs x) (oR b n x).1).1, (t2s (oXs x) (oR b n x).1).2 + (oR b n x).2)
def oA : Binary64 × Binary64 := nrmD (t2s (oXs x) (oNs n x))
/-- `x > 2n`. -/
def OFar : Prop := word 0x4000000000000000 * n < x
instance : Decidable (OFar n x) := by unfold OFar; infer_instance
/-- `t`, `z = t²`, the polynomial and `q`. -/
def oT : Binary64 × Binary64 := nrmD (divdD b (if OFar n x then oNs n x else (oR b n x).1, if OFar n x then word 0 else (oR b n x).2)
  (if OFar n x then (oE b n x).1 else (oA n x).1, if OFar n x then (oE b n x).2 else (oA n x).2))
def oZ (T : Binary64 × Binary64) : Binary64 × Binary64 := nrmD (pmul b T T)
def oP (Z : Binary64 × Binary64) : Binary64 := horD b (ProgData.at_.map word) Z.1
def oQ₁ (Z : Binary64 × Binary64) : Binary64 × Binary64 := nrmD (padd (word 0x3fc999999999999a, word 0xbc6999999999999a) (mdsD b Z (oP b Z)))
def oQ (Z : Binary64 × Binary64) : Binary64 × Binary64 := nrmD (padd (word 0xbfd5555555555555, word 0xbc75555555555555) (pmul b Z (oQ₁ b Z)))

/-- The words of `farX`, from `t`, `z`, `q`: `1 + 2zq`, `n·t` times it, and `X`. -/
def oC₁ (Z Q : Binary64 × Binary64) : Binary64 × Binary64 :=
  nrmD ((t2s (word 0x3ff0000000000000) (word 0x4000000000000000 * (pmul b Z Q).1)).1,
    (t2s (word 0x3ff0000000000000) (word 0x4000000000000000 * (pmul b Z Q).1)).2 + word 0x4000000000000000 * (pmul b Z Q).2)
def oC₂ (T Z Q : Binary64 × Binary64) : Binary64 × Binary64 := nrmD (mdsD b (pmul b T (oC₁ b Z Q)) n)
def oFx (T Z Q : Binary64 × Binary64) : Binary64 × Binary64 :=
  nrmD ((t2s x (oC₂ b n T Z Q).1).1, (t2s x (oC₂ b n T Z Q).1).2 + (oC₂ b n T Z Q).2)
/-- `X` of `nearX`. -/
def oNx (T Z Q R : Binary64 × Binary64) : Binary64 × Binary64 :=
  nrmD (pmul b Z (nrmD (padd R (mdsD b (pmul b T Q) (word 0xc000000000000000 * n)))))

/-- **The phase**, but for `π/4` and the multiple of `π/2`. -/
def oX : Binary64 × Binary64 :=
  let T := oT b n x
  let Z := oZ b T
  if OFar n x then oFx b n x T Z (oQ b Z) else oNx b n T Z (oQ b Z) (oR b n x)

end Mathri.Special.BesselN.F64
