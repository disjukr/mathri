/-
The comparison of a rational with a piece of path U, for the kernel, as `TCmp.lean`.
-/
module

public import Mathri.Special.GammaIncInv.UCell
public import Mathri.Special.GammaIncInv.TCmp

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb

/-- A piece of path U for the `I = 1/a` of a row, as one of `RatCmp.lean`. -/
def uPiece (I : AI) (P : UP) : PieceP := ⟨P.tm, P.th, P.q0, I.am, I.ah, I.q1, P.k, 12, transp P.Q⟩

/-- `cmpAt` on it. -/
def uCmp (F : RatP) (I : AI) (P : UP) (g : ℕ) (z0 : Int) (ez : ℕ) (c : Cut) : Bool :=
  fP (transp P.Q) fun q => F.cmpAt ⟨P.tm, P.th, P.q0, I.am, I.ah, I.q1, P.k, 12, q⟩ g z0 ez c

theorem uCmp_eq (F : RatP) (I : AI) (P : UP) (g : ℕ) (z0 : Int) (ez : ℕ) (c : Cut) : uCmp F I P g z0 ez c = F.cmpAt (uPiece I P) g z0 ez c := by
  rw [uCmp, fP_eq]; rfl

end Mathri.Special.GammaIncInv
