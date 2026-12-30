/-
The program's `S(c, w, m)` (both parameters at least 32), a polynomial in `C = 32c - 1`, `m` and `W = 13w/2` with coefficients in
`Mathri.Special.BetaincReg.F64.Tab.S`: over the reals (`spR`), in doubles (`spF`), and the bounds of its rounding errors (`spA`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidFn
public import Mathri.Special.BetaincReg.F64.Tab.S
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Tab.S FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words by the powers of `C`, `m` and `W²`; `true` if a factor `W` follows. -/
def spT : List (List (Bool × List (BitVec 64))) :=
  sSh.map (List.map fun p => (p.1, ((Tab.S.sA ++ Tab.S.sB).drop p.2.1).take p.2.2))

/-- The coefficient of a power of `m`. -/
noncomputable def scR (W : ℝ) (p : Bool × List (BitVec 64)) : ℝ := if p.1 then W * hR (W * W) wR p.2 else hR (W * W) wR p.2

noncomputable def spR (C m W : ℝ) : ℝ := hR C (hR m (scR W)) spT

def scF (b : Bool) (W : Binary64) (p : Bool × List (BitVec 64)) : Binary64 :=
  if p.1 then hF b (W * W) (fun w => d64 w.toNat) p.2 * W else hF b (W * W) (fun w => d64 w.toNat) p.2

def spF (b : Bool) (C m W : Binary64) : Binary64 := hF b C (hF b m (scF b W)) spT

/-- The bounds of a product. -/
def muA (x y : SL.AV) : Option SL.AV := (SL.absRun polyCfg [.mul (.v 0) (.v 1)] [x, y]).bind List.head?

def spcA (b : Bool) (W Q : SL.AV) (p : Bool × List (BitVec 64)) : Option SL.AV :=
  (hA b Q cA p.2).bind fun c => if p.1 then muA c W else some c

def spA (b : Bool) (C m W : SL.AV) : Option SL.AV := (muA W W).bind fun Q => hA b C (hA b m (spcA b W Q)) spT

/-- The conditions: `|S| ≤ M/2^256`, its error at most `E/2^256`. -/
def spE (b : Bool) (c m w : ℕ) (M E : ℕ) : Bool :=
  (spA b (avB (2 ^ 256) c) (avB (2 ^ 256) m) (avB (39 * 2 ^ 256 / 40 + 1) w)).any fun r => r.p == 0 && decide (r.m ≤ M) && decide (r.e ≤ E)

end Mathri.Special.BetaincReg.F64
