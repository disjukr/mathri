/-
A row of the uniform path: the pieces for all `I = 1/a` of an interval, and its check (`URow.ok`). What it gives is in `UNear.lean`.
-/
module

public import Mathri.Special.GammaIncInv.USpl
public import Mathri.Special.GammaIncInv.UZero

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb

/-- The pieces `P, Ps` from the left to the right, the one from `η = 0` on (number `j`), and the data for `η = 0`. -/
structure URow where
  un : Bool
  I : AI
  C : UP.Cst
  P : UP
  Ps : List UP
  j : ℕ
  B : Base

def lastP : UP → List UP → UP
  | P, [] => P
  | _, Q :: Ps => lastP Q Ps

/-- `r·√I ≤ n/q` for the `I` of a row. -/
def reach (I : AI) (r : ℚ) (n : Int) (q : ℕ) : Bool :=
  decide (0 ≤ n) && decide (r ^ 2 * (I.am + 2 * I.ah) * q ^ 2 ≤ n ^ 2 * I.q1)

/-- `λ' ≥ 1/2`. -/
def UP.half (P : UP) : Bool := decide ((P.th * 2 ^ P.k : Int) ≤ 2 * (Ex.poly (pmap rder P.Q)).lo * P.q0)

namespace URow

/-- The piece from `η = 0` on. -/
def Z (r : URow) : UP := ((r.P :: r.Ps)[r.j]?).getD r.P

open Ex in
def ok (r : URow) : Bool :=
  let l := lastP r.P r.Ps
  let v := pat (-2) r.Z.Q
  joins r.P r.Ps && r.B.ok r.un r.I r.Z &&
  decide (r.C.c ≤ 9) && decide (r.C.b ^ 2 * (r.I.am + 2 * r.I.ah) ≤ 36 * r.I.q1) &&
  if r.un then reach r.I (33 / 2) (-(r.P.tm - 2 * r.P.th)) r.P.q0 && reach r.I (1 / 40) (l.tm + 2 * l.th) l.q0 &&
    decide (rat (-2) v ≤ 2 ^ r.Z.k) && decide (0 ≤ (poly [rsc (-1) (rder v)]).lo)
  else reach r.I (1 / 40) (-(r.P.tm - 2 * r.P.th)) r.P.q0 && reach r.I (33 / 2) (l.tm + 2 * l.th) l.q0 && (r.P :: r.Ps).all UP.half &&
    decide (2 ^ r.Z.k * ((r.I.q1 : Int) - (r.I.am - 2 * r.I.ah)) ≤ rat (-2) v * r.I.q1) &&
    decide (0 ≤ (add (mul (cst r.I.q1) (poly [rder v])) (cst (2 ^ r.Z.k * r.I.ah))).lo)

end URow

end Mathri.Special.GammaIncInv
