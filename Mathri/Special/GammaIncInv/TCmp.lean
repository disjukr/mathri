/-
The comparison of a rational with a piece of path T, for the kernel: the exchange of the variables is evaluated once, before the boxes.
-/
module

public import Mathri.Special.GammaIncInv.T
public import Mathri.Special.GammaIncInv.RatCmp

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb

/-- `k p`, with the coefficients of `p` evaluated first (`Mathri.Poly.force`). -/
def fP {α : Type} : Poly → (Poly → α) → α
  | [], k => k []
  | r :: p, k => Mathri.Poly.force r fun r => fP p fun p => k (r :: p)

theorem fP_eq {α : Type} : ∀ (p : Poly) (k : Poly → α), fP p k = k p
  | [], _ => rfl
  | r :: p, k => by simp only [fP, Mathri.Poly.force_eq, fP_eq p]

/-- `cmpAt` on a piece of path T. -/
def tCmp (F : RatP) (P : LP) (g : ℕ) (z0 : Int) (ez : ℕ) (c : Cut) : Bool :=
  fP (transp P.Q) fun q => F.cmpAt ⟨P.tm, P.th, P.q0, 2, 1, 4, P.k, 17, q⟩ g z0 ez c

theorem tCmp_eq (F : RatP) (P : LP) (g : ℕ) (z0 : Int) (ez : ℕ) (c : Cut) : tCmp F P g z0 ez c = F.cmpAt (tPiece P) g z0 ez c := by
  rw [tCmp, fP_eq]; rfl

end Mathri.Special.GammaIncInv
