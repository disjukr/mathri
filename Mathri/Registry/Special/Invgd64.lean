/-
The registration of the binary64 `invgd` (docs/invgd64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Invgd.F64.Promise
public import Mathri.Special.Invgd.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_invgd_*`. -/
def invgd : Fam where
  F := Invgd.F64.invgd
  ladder := [prog Invgd.F64.of64 Invgd.F64.P0.Gen.p0]
  ladderNoFma := [prog Invgd.F64.of64 Invgd.F64.P0.Gen.p0NoFma]

/-- What the family registers. -/
def invgd64Entries : Entries where
  fams := [invgd]

end Mathri.Registry
