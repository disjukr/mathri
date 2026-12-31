/-
The `ellint_3f` family (docs/ellint_3.md), of the accuracies `_pNk`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ellint3.Promise
public import Mathri.Special.Ellint3.F32.P0K.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_ellint_3f_*k`. -/
def ellint3f : Fam where
  F := Ellint3.ellint3f
  ladder := [prog Ellint3.ofEllint3f Ellint3.F32.P0K.Gen.p0]
  ladderNoFma := [prog Ellint3.ofEllint3f Ellint3.F32.P0K.Gen.p0NoFma]
  unit := .cond

def ellint3Entries : Entries where
  fams := [ellint3f]

end Mathri.Registry
