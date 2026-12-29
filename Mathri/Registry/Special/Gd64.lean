/-
The registration of the binary64 `gd` (docs/gd64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Gd.F64.Promise
public import Mathri.Special.Gd.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_gd_*`. -/
def gd : Fam where
  F := Gd.F64.gd
  ladder := [prog Gd.F64.of64 Gd.F64.P0.Gen.p0]
  ladderNoFma := [prog Gd.F64.of64 Gd.F64.P0.Gen.p0NoFma]

/-- What the family registers. -/
def gd64Entries : Entries where
  fams := [gd]

end Mathri.Registry
