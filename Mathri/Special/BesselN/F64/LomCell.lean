/-
The cells of the check of Lommel's formula (`Mathri.Special.BesselN.F64.Lom`) for `J_n` and `Y_n`: `lomJ a` and `lomY a` for `|x - a/16| ≤ 1/16`.
-/
module

public import Mathri.Special.BesselN.F64.Lom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselJ Mathri.Special.Ball

/-- Bounds of the arguments from below, in sixteenths. -/
def XJ (n : ℕ) : ℕ := (870 * n - 551) * 16 / 1000
def XY (n : ℕ) : ℕ := 450 * n * 16 / 1000

/-- A ball of `2/π`. -/
def t2B : B := ⟨769626080092356929518631, 1⟩

/-- The error of `P·f₁ + Q·f₀` over that of `|P| + |Q|`, in units of `2^-12·2^-53`: less from `x = 6.5` on
and from `x = 12` on. -/
def ampA (a : ℕ) : ℕ := if a < 104 then 346 else if a < 192 then 254 else 182

def lomJ (a : ℕ) : Bool :=
  cenOK 50 a 4 && match cenJ 80 50 4 a with
    | (F0, F1) => forceB F0 fun F0 => forceB F1 fun F1 => goN (ampA a) 80 a F0 F1 XJ 14 2 (lomP 2) (lomQ 2) (lomP 3) (lomQ 3)

def lomY (a : ℕ) : Bool :=
  cenOK 50 a 4 && forceN a.log2 fun e => decide (2 ^ e ≤ a) && decide (a ≤ 3 * 2 ^ e) &&
    match cenY 80 50 50 e 4 a (F32.gB 80) t2B with
    | (F0, F1) => forceB F0 fun F0 => forceB F1 fun F1 => goN (ampA a) 80 a F0 F1 XY 14 2 (lomP 2) (lomQ 2) (lomP 3) (lomQ 3)

/-- From blocks of 6 to all 216 cells. -/
theorem blocks {p : ℕ → Prop} (h : ∀ k < 36, ∀ i < 6, p (6 * k + i)) (j : ℕ) (hj : j < 216) : p j := by
  have := h (j / 6) (by omega) (j % 6) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

end Mathri.Special.BesselN.F64
