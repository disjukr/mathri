/-
The program's `S` (`Mathri.Special.BetaincReg.F64.SFn`) with integers, and the check that it is near the table of
`Mathri.Special.BetaincReg.F64.UniOK` (`sTBox`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidProg
public import Mathri.Special.BetaincReg.F64.SFn
public import Mathri.Special.BetaincReg.F64.Tab.SZ
public import Mathri.Special.BetaincReg.F64.UniCheck

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Tab.SZ

section
variable {α : Type} (A : Alg α)

/-- `2^143` times the coefficient of a power of `m`; `V = 13w`, `Q = V²`. -/
def scG (V Q : α) (p : Bool × List ℤ) : α :=
  if p.1 then A.mul V (tabN A Q 4 A.c 6 p.2) else A.sm 2 (tabN A Q 4 A.c 6 p.2)

/-- `2^143·spR`. -/
def spG (w m c : α) : α :=
  A.fo (A.sm 13 w) fun V => A.fo (A.mul V V) fun Q => A.fo (A.add (A.sm 32 c) (A.c (-1))) fun C => tab A C (tab A m (scG A V Q)) sZ
end

/-- The integers are those of the words, and the lengths fit the evaluation. -/
def spOK : Bool :=
  spT.map (List.map fun p => (p.1, p.2.map iv)) == sZ && spT.all fun r => r.all fun p => p.2.length ≤ 7 && p.2.all ivOK

/-- `spR` is within `2^-e` of `S`. -/
def sTBox (S : List (List (List ℤ))) (e T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun w => forceH (hy b) fun m => forceH (hz b) fun c =>
    forceH ((Alg.hp b).sm (2 ^ e : ℕ) ((Alg.hp b).sub ((Alg.hp b).sm (2 ^ 43 : ℕ) (t3 (Alg.hp b) c w m S)) (spG (Alg.hp b) w m c))) fun d =>
      hnS b T ((Alg.hp b).add ((Alg.hp b).c (2 ^ 143 : ℕ)) d) && hnS b T ((Alg.hp b).sub ((Alg.hp b).c (2 ^ 143 : ℕ)) d)

end Mathri.Special.BetaincReg.F64
