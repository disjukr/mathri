/-
The certified programs of the binary64 `comp_ellint_3` (docs/comp_ellint_3_64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.CompEllint3.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_comp_ellint_3_*`. -/
def compEllint3 : Fam where
  F := CompEllint3.compEllint3
  ladder := [prog CompEllint3.ofCompEllint3 CompEllint3.F64.P0.Gen.p0]
  ladderNoFma := [prog CompEllint3.ofCompEllint3 CompEllint3.F64.P0.Gen.p0NoFma]

def compEllint364Entries : Entries where
  fams := [compEllint3]

end Mathri.Registry
