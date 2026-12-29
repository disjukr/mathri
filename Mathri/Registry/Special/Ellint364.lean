/-
The `ellint_3` family (docs/ellint_3.md), of the accuracies `_pNk`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ellint3.Promise
public import Mathri.Special.Ellint3.F64.P0K.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_ellint_3_*k`. -/
def ellint3 : Fam where
  F := Ellint3.ellint3
  ladder := [prog Ellint3.ofEllint3 Ellint3.F64.P0K.Gen.p0]
  ladderNoFma := [prog Ellint3.ofEllint3 Ellint3.F64.P0K.Gen.p0NoFma]
  condK := true

def ellint364Entries : Entries where
  fams := [ellint3]

end Mathri.Registry
