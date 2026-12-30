/-
The program's table of `F(n, b, t)` (`Mathri.Special.BetaincReg.F64.Mid`), in `s0 = 2b - 1`, `s1 = 112 n - 1` and `s2 = 4t - 101/64`: the
polynomial `mdR` of the words of `Mathri.Special.BetaincReg.F64.Tab.Mid`, its evaluation `mdF` as a pair, and a bound of the rounding errors
that the kernel computes (`mdF_err`).
-/
module

public import Mathri.Special.BetaincReg.F64.HornerE
public import Mathri.Special.BetaincReg.F64.Tab.Mid
public import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.Mid FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A word's real. -/
noncomputable def wR (w : BitVec 64) : ℝ := val (d64 w.toNat)

/-- The rows of a block: 4 powers of `s0`, each of 4 powers of `s2`. -/
def mdBlk (i : ℕ) : List (List (BitVec 64)) :=
  (List.range 4).map fun r => if i < 64 then (mid0.drop (16 * i + 4 * r)).take 4 else (mid1.drop (16 * (i - 64) + 4 * r)).take 4

/-- By powers of `s1`, `s2⁴`, `s0` and `s2`. -/
def mdT : List (List (List (List (BitVec 64)))) := midP.map (List.map (List.flatMap mdBlk))

/-- The factor of a power of `s1`. -/
noncomputable def mdJ (s0 s2 : ℝ) (l : List (List (List (BitVec 64)))) : ℝ := hR (s2 ^ 4) (hR s0 (hR s2 wR)) l

/-- The part without `s1`. -/
noncomputable def mdM (s0 s2 : ℝ) : ℝ :=
  wR (midA.getD 0 0) + wR (midA.getD 1 0) + s2 * hR s2 wR midC + s0 * mdJ s0 s2 (mdT.headD [])

/-- The factor of `s1`. -/
noncomputable def mdW (s0 s1 s2 : ℝ) : ℝ := hR s1 (mdJ s0 s2) mdT.tail

/-- The polynomial. -/
noncomputable def mdR (s0 s1 s2 : ℝ) : ℝ := mdM s0 s2 + s1 * mdW s0 s1 s2

/-- `mdJ` in doubles, `q = s2⁴`. -/
def mdJF (b : Bool) (s0 s2 q : Binary64) (l : List (List (List (BitVec 64)))) : Binary64 :=
  hF b q (hF0 b s0 (hF b s2 fun w => d64 w.toNat)) l

def mdQ (s2 : Binary64) : Binary64 := s2 * s2 * (s2 * s2)

/-- The three factors. -/
def mdC (b : Bool) (s2 : Binary64) : Binary64 := hF b s2 (fun w => d64 w.toNat) midC
def mdU (b : Bool) (s0 s2 : Binary64) : Binary64 := mdJF b s0 s2 (mdQ s2) (mdT.headD [])
def mdV (b : Bool) (s0 s1 s2 : Binary64) : Binary64 := hF b s1 (mdJF b s0 s2 (mdQ s2)) mdT.tail

/-- The program. -/
def mdF (b : Bool) (s0 s1 s2 : Binary64) : Pair :=
  pAd2 (pAd2 (pAd2 (d64 (midA.getD 0 0).toNat, d64 (midA.getD 1 0).toNat) (pMulD b (mdC b s2, d64 0) s2)) (pMulD b (mdU b s0 s2, d64 0) s0))
    (pMulD b (mdV b s0 s1 s2, d64 0) s1)

/-! ## The rounding errors -/

/-- The bounds of `mdQ`. -/
def mdQA (a : SL.AV) : Option SL.AV := (SL.absRun polyCfg [.mul (.v 0) (.v 0), .mul (.v 0) (.v 0)] [a]).bind List.head?

def mdJA (b : Bool) (s0 s2 q : SL.AV) (l : List (List (List (BitVec 64)))) : Option SL.AV := hA b q (hA0 b s0 (hA b s2 cA)) l

/-- The bounds of `mdC` and `mdU`. -/
def mdA (b : Bool) (s0 s2 : SL.AV) : Option (SL.AV × SL.AV) :=
  (mdQA s2).bind fun q => (hA b s2 cA midC).bind fun c => (mdJA b s0 s2 q (mdT.headD [])).bind fun u => some (c, u)

/-- The bounds of `mdV`. -/
def mdVA (b : Bool) (s0 s1 s2 : SL.AV) : Option SL.AV := (mdQA s2).bind fun q => hA b s1 (mdJA b s0 s2 q) mdT.tail

end Mathri.Special.BetaincReg.F64
