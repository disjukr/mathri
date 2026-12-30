/-
The tables of `ejK` and `eyK` on the cells of the form below the transition, for the checks of `Mathri.Special.BesselN.F64.ExpFit`: the cell `k` of the
program (one of 6) on the cell `j`, `m` of `wY`, and on the one cell of `wJ`.
-/
module

public import Mathri.Special.BesselN.F64.ExpData
public import Mathri.Special.BesselN.F64.ExpFit
public import Mathri.Special.BesselN.F64.ProgData

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpFit

open Mathri.Special.RiemannZeta (wz)

/-- The words of the row `k`. -/
def ejW (k : ℕ) : List ℕ := ((List.range 64).map fun i => (ProgData.ExpJ.getD (64 * k + i) 0).toNat) ++ (List.range 4).map fun i => (ProgData.SmallJ.getD (8 * (k + 56) + 4 + i) 0).toNat
def eyW (k : ℕ) : List ℕ := ((List.range 128).map fun i => (ProgData.ExpY.getD (128 * k + i) 0).toNat) ++ (List.range 32).map fun i => (ProgData.ExpY.getD (32 * (k + 24) + i) 0).toNat
/-- `C`, `r`, `G`, `q`. -/
def scW (k i : ℕ) : ℕ := (ProgData.SmallJ.getD (8 * (k + 56) + i) 0).toNat

def ejL : List ℕ := [12, 11, 10, 9, 8, 7, 6, 5]
def eyL : List ℕ := [14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10]

def tab (c N j m : ℕ) (L ws : List ℕ) (k : ℕ) : Tab :=
  Mathri.Poly.forceZ (((j * 2 ^ 160 - c * wz 160 (scW k 0)) * wz 160 (scW k 1)) / (c * 2 ^ 190)) fun t₀ => Mathri.Poly.forceZ (wz 160 (scW k 1) / (c * 2 ^ 30)) fun t₁ =>
    ⟨c, N, j, m, L, ws, scW k 0, scW k 1, scW k 2, scW k 3, t₀, t₁, (t₀.natAbs + t₁.natAbs) / 2 ^ 130 + 1⟩

def jT (k : ℕ) : Tab := tab 1 10 0 0 ejL (ejW k) k
def yT (k j m : ℕ) : Tab := tab 4 30 j m eyL (eyW k) k

/-- The bounds of the cell `k`: `g` and `u` in units of `10^-9`. -/
def gLo (k : ℕ) : ℕ := [0, 32999999, 52999999, 0, 0, 0].getD k 0
def gHi (k : ℕ) : ℕ := [33000001, 53000001, 101000000, 101000000, 101000000, 101000000].getD k 0
def uLo (k : ℕ) : ℕ := [0, 0, 0, 35087718, 43478259, 54054053].getD k 0
def uHi (k : ℕ) : ℕ := [35087721, 35087721, 35087721, 43478262, 54054055, 101000000].getD k 0

end Mathri.Special.BesselN.F64.ExpFit
