/-
The `ellint_1f` and `ellint_2f` families (docs/ellint_1.md, docs/ellint_2.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ellint1.Promise
public import Mathri.Special.Ellint1.F32.P0.Gen
public import Mathri.Special.Ellint2.Promise
public import Mathri.Special.Ellint2.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_ellint_1f_*`. -/
def ellint1f : Fam where
  F := Ellint1.ellint1f
  ladder := [prog Ellint1.ofEllint1f Ellint1.F32.P0.Gen.p0]
  ladderNoFma := [prog Ellint1.ofEllint1f Ellint1.F32.P0.Gen.p0NoFma]

/-- `mathri_ellint_2f_*`. -/
def ellint2f : Fam where
  F := Ellint2.ellint2f
  ladder := [prog Ellint2.ofEllint2f Ellint2.F32.P0.Gen.p0]
  ladderNoFma := [prog Ellint2.ofEllint2f Ellint2.F32.P0.Gen.p0NoFma]

def ellintEntries : Entries where
  fams := [ellint1f, ellint2f]

end Mathri.Registry
