/-
The uniform form of the inverse in binary64, `a, b ≥ 8` and `3|d| ≤ S0`, `d = (a+b)·x - a`, `S0 = x·b + (1-x)·a`: the logarithm of `v` over
the value and the slope of that logarithm (`bi_unir`), from the pieces of `betainc_regf` (`BetaincReg.F32.Mid`). With `c = 1/a + 1/b`, `E` the
exponent and `T = erfcx(√E)/2 ± S(c, m, w)·√(c/(2π))`, the value is `J = e^-E·T`, about: the tail on the side of `d` (`1 - I` for `d ≥ 0`), and

    unirF = log(v/T) + E  (∞ for E > 110, where J < 2^-151),      ungF = G(1/a)·G(1/b)/(G(1/(a+b))·√c·√(2π)·T).
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.BetaincReg.F32.HG

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

/-- `√(2π)` and `∞`. -/
def wQ2P : Nat := 0x40040d931ff62706
def wInf : Nat := 0x7ff0000000000000

/-- `T` (`hh`), from the correction `R` and the exponent `E`, `s` for the right tail. -/
def unhF (s : Bool) (R E : Binary64) : Binary64 := c64 wHalf * ecF (ExecFloat.Binary.sqrt E) + if s then -R else R

/-- `hh` of the program. -/
def unTF (f : Bool) (A B D S0 : Binary64) : Binary64 := unhF (ge0 D) (miR f A B D S0) (miE A B D)

/-- `log(v/J)`: the result of `bi_unir`. -/
def unirF (f : Bool) (A B D S0 V : Binary64) : Binary64 :=
  if c64 w110 < miE A B D then c64 wInf else lg0F (V / unTF f A B D S0) + miE A B D

/-- `x·(1-x)·|J'|/J`: `*gp` of `bi_unir`. -/
def ungF (f : Bool) (A B D S0 : Binary64) : Binary64 :=
  hF (cN 1 / A) * hF (cN 1 / B) / (hF (cN 1 / (A + B)) * ExecFloat.Binary.sqrt (cN 1 / A + cN 1 / B) * c64 wQ2P * unTF f A B D S0)

end Mathri.Special.BetaincInv.F32
