/-
The bounds of `K(σ)` that `TurnDom` uses, checked on cells (`kAll`): the reach of `t` and `σ` in the region near `x = n`.
-/
module

public import Mathri.Special.BesselN.F64.BorderCell

@[expose] public section

namespace Mathri.Special.BesselN.F64.TurnDom

open Border

def kGe (m : ℚ) (_ _ k₀ _ : ℚ) : Bool := decide (m ≤ k₀)

def pE (s₀ s₁ k₀ k₁ : ℚ) : Bool := (decide (9999 / 10000 ≤ k₀) && decide (k₁ ≤ 103 / 100)) || pLo ((50387 / 10000) ^ 3) (1023 / 2) s₀ s₁ k₀ k₁

theorem low : kAll pE 0 (-633) [(-604, 9750, 9832), (-549, 9829, 9966), (-452, 9963, 10149), (-306, 10146, 10281), (-159, 10232, 10286), (-69, 10121, 10235),
    (-27, 10050, 10124), (-10, 10018, 10053), (-4, 10006, 10021), (-1, 10000, 10009), (0, 9999, 10005)] = true := by decide +kernel
theorem kl : kAll (kGe (9810 / 10000)) (-610) (-611) [(-610, 9810, 9815)] = true := by decide +kernel
theorem kh : kAll (kGe (8010 / 10000)) 634 633 [(634, 8010, 8050)] = true := by decide +kernel

theorem kz0 : kAll (kGe (9 / 10)) 0 (-1) [(0, 9999, 10005)] = true := by decide +kernel

end Mathri.Special.BesselN.F64.TurnDom
