/-
The program of the slow path (`Cold.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.IrF
public import Mathri.Special.BetaincInv.F32.Cold

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32


/-! ## The slow path -/

/-- `hvF`. -/
def hvI {Γ : List Ty} (m : Exp Γ .u32) : Exp Γ .f64 :=
  .mul64 (.f64 wHalf) (.add64 (.ext (.ofBits (.shr m 1))) (.ext (.ofBits (.shr (.iadd m (.word 1#32)) 1))))

def stC (nm : String) (b : Exp [.u32, .u32, .f64, .f64, .f64, .f64] .u32) {Γ : List Ty} (A B V W : Exp Γ .f64) (N K : Exp Γ .u32) : Exp Γ .u32 :=
  .call (ps := [.f64, .f64, .f64, .f64, .u32, .u32]) (params := ["a", "b", "v", "w", "n", "k"]) nm .cold b
    (.tcons A (.tcons B (.tcons V (.tcons W (.tcons N (.tcons K .tnil))))))

/-- `bs1`, on `[k, n, w, v, b, a]`. -/
def bs1I (n : Nms) (f : Bool) : Exp [.u32, .u32, .f64, .f64, .f64, .f64] .u32 :=
  .note (.rem "One step of the bisection. n counts the binary32 numbers up to 1/2 and the middles between them; m = n + k unless the root is below.") <|
  .let_ "m" (.iadd (v# 1) (v# 0)) <|
  .ite (.ult (.word 0x7e000000#32) (v# 0)) (v# 2)
    (.let_ "s" (resC' n f (v# 6) (v# 5) (v# 4) (v# 3) (hvI (v# 0))) <| .ite (.lt64 (v# 0) (.f64 (wN 0))) (v# 3) (v# 1))

/-- `bsF`: `2^j` steps. -/
def bsI (n : Nms) (f : Bool) : ℕ → Exp [.u32, .u32, .f64, .f64, .f64, .f64] .u32
  | 0 => bs1I n f
  | j + 1 =>
    .let_ "m" (stC (n.p ++ "bisect_" ++ toString (2 ^ j) ++ n.t) (bsI n f j) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
    stC (n.p ++ "bisect_" ++ toString (2 ^ j) ++ n.t) (bsI n f j) (v# 6) (v# 5) (v# 4) (v# 3) (v# 0) (.shr (v# 1) (2 ^ j))

/-- `coldF`, on `[q, p, b, a]`. -/
def coldB (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64] .f32 :=
  .note (.rem "The rare starts whose step fails its check: the smaller of x and 1 - x by bisection, 32 steps.") <|
  .let_ "s" (.ite (.lt64 (resC' n f (v# 3) (v# 2) (v# 1) (v# 0) (.f64 wHalf)) (.f64 (wN 0))) (.bconst false) (.bconst true)) <|
  .let_ "a1" (.ite (v# 0) (v# 3) (v# 4)) <|
  .let_ "b1" (.ite (v# 1) (v# 5) (v# 4)) <|
  .let_ "v" (.ite (v# 2) (v# 3) (v# 4)) <|
  .let_ "w" (.ite (v# 3) (v# 5) (v# 4)) <|
  .let_ "n" (stC (n.p ++ "bisect_32" ++ n.t) (bsI n f 5) (v# 3) (v# 2) (v# 1) (v# 0) (.word 1#32) (.word 0x80000000#32)) <|
  .let_ "z" (.ofBits (.shr (.iadd (v# 0) (.word 1#32)) 1)) <|
  .ite (v# 6) (.rnd (.sub64 (.f64 (wN 1)) (.ext (v# 0)))) (v# 0)

def coldC (n : Nms) (f : Bool) {Γ : List Ty} (A B P Q : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["a", "b", "p", "q"]) (n.p ++ "bisect" ++ n.t) .cold (coldB n f)
    (.tcons A (.tcons B (.tcons P (.tcons Q .tnil))))


end Mathri.Special.BetaincInv.F32
