/-
The boxes of the fraction of 27 steps for two parameters of at least 8.
-/
module

public import Mathri.Special.BetaincReg.F64.FrBox

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg PE

/-- The mean `a/(a+b)`. -/
def frMn (A B K : PE) : BE := ⟨A, B, K, A, add A B⟩

/-- `(b·x0 - a·(1-x0))/(b·x0 + a·(1-x0)) = -37/250`. -/
def frW2 (A B K : PE) : BE := ⟨A, B, K, mul (c 213) A, add (mul (c 213) A) (mul (c 287) B)⟩

/-- This number is `-3u/(20(1+u))`, with `2w²/(1/a+1/b) = 69/5` and `a/b = v`. -/
def frE2 : BE :=
  let h := mul (c 69) (mul (o1 v) (mul (lin 20 20 u) (lin 20 20 u)))
  ⟨mul h v, h, mul (c 90) (mul (mul u u) v), mul v (lin 20 17 u), add (mul v (lin 20 17 u)) (lin 20 23 u)⟩

/-- `a` in `[8, 32]`; `b` in `[8, 32]`; `b` in `[8, 27]`; both at least 32; any. -/
def fr2A : BE := bu frMn 8 32 8
def fr2B : BE := ub frMn 8 8 32
def fr2C : BE := ub frMn 8 8 27
def fr2W : BE := uu frW2 32 32

end Mathri.Special.BetaincReg.F64
