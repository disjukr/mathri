/-
The polynomial of the scaled `I_v` on its three pieces, `a ≤ 1/9`, `a ≤ 1/3`, `a ≤ 1`: `iPc 0 = iQ0`, `iPc 1 = iQ0 + (9a - 1)³·iQ1`,
`iPc 2 = iPc 1 + (3a - 1)³·iQ2`.
-/
module

public import Mathri.Special.BesselV.FarI
public import Mathri.Special.BesselV.FarData
public import Mathri.Special.BesselV.PolSpl

@[expose] public section

namespace Mathri.Special.BesselV

def iPc : ℕ → List (List ℤ)
  | 0 => iQ0
  | 1 => add2 iQ0 (mul2 (cube 9 1) iQ1)
  | _ => add2 (add2 iQ0 (mul2 (cube 9 1) iQ1)) (mul2 (cube 3 1) iQ2)

end Mathri.Special.BesselV
