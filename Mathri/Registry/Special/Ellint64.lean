/-
The certified programs of the binary64 `ellint_1` and `ellint_2` (docs/ellint64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ellint1.F64.P0.Gen
public import Mathri.Special.Ellint2.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_ellint_1_*`. -/
def ellint1 : Fam where
  F := Ellint1.ellint1
  ladder := [prog Ellint1.ofEllint1 Ellint1.F64.P0.Gen.p0]
  ladderNoFma := [prog Ellint1.ofEllint1 Ellint1.F64.P0.Gen.p0NoFma]

/-- `mathri_ellint_2_*`. -/
def ellint2 : Fam where
  F := Ellint2.ellint2
  ladder := [prog Ellint2.ofEllint2 Ellint2.F64.P0.Gen.p0]
  ladderNoFma := [prog Ellint2.ofEllint2 Ellint2.F64.P0.Gen.p0NoFma]

def ellint64Entries : Entries where
  fams := [ellint1, ellint2]

end Mathri.Registry
