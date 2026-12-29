/-
The `comp_ellint_3f` family (docs/comp_ellint_3.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.CompEllint3.Promise
public import Mathri.Special.CompEllint3.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_comp_ellint_3f_*`. -/
def compEllint3f : Fam where
  F := CompEllint3.compEllint3f
  ladder := [prog CompEllint3.ofCompEllint3f CompEllint3.F32.P0.Gen.p0]
  ladderNoFma := [prog CompEllint3.ofCompEllint3f CompEllint3.F32.P0.Gen.p0]

def compEllint3Entries : Entries where
  fams := [compEllint3f]

end Mathri.Registry
