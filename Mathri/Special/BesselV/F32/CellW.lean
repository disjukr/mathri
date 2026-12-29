/-
The words of a cell of a table of the binary32 `iv` and `kv`, by the rows of the powers of the first argument (`cwT`), and their values in
units of `2^-120` (`cwN`).
-/
module

public import Mathri.Special.BesselV.F32.Cell

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.RiemannZeta

/-- The rows of a cell: start and length. -/
def spI : List (ℕ × ℕ) := [(0, 10), (10, 10), (20, 9), (29, 9), (38, 8), (46, 7), (53, 6), (59, 5)]
def spK : List (ℕ × ℕ) := [(0, 6), (6, 6), (12, 6), (18, 5), (23, 4), (27, 3), (30, 2)]
def spH : List (ℕ × ℕ) := [(0, 9), (9, 8), (17, 8), (25, 8), (33, 7), (40, 7), (47, 6), (53, 6), (59, 6), (65, 5), (70, 4), (74, 3), (77, 2), (79, 1)]
def spG : List (ℕ × ℕ) := [(0, 7), (7, 7), (14, 6), (20, 6), (26, 6), (32, 5), (37, 5), (42, 5), (47, 4), (51, 4), (55, 3), (58, 3), (61, 2), (63, 1)]

/-- The words of the cell at `o`. -/
def cwT (sp : List (ℕ × ℕ)) (T : List (BitVec 64)) (o : ℕ) : List (List ℕ) :=
  sp.map fun p => (List.range p.2).map fun j => (T.getD (o + (p.1 + j)) 0).toNat

def cwN (sp : List (ℕ × ℕ)) (T : List (BitVec 64)) (o : ℕ) : List (List ℤ) := (cwT sp T o).map fun r => r.map (wz 120)

end Mathri.Special.BesselV.F32
