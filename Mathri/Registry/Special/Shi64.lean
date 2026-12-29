/-
The registration of the binary64 `shi` (docs/shi.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Shi.F64.Promise
public import Mathri.Special.Shi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_shi_*`. -/
def shi : Fam where
  F := Shi.F64.shi
  ladder := [prog Shi.F64.of64 Shi.F64.P0.Gen.p0]
  ladderNoFma := [prog Shi.F64.of64 Shi.F64.P0.Gen.p0NoFma]

/-- What the family registers. -/
def shi64Entries : Entries where
  fams := [shi]

end Mathri.Registry
