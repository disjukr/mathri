/-
The registration of the binary64 `expint` (docs/expint.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Expint.F64.Promise
public import Mathri.Special.Expint.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_expint_*`. -/
def expint : Fam where
  F := Expint.F64.expint
  ladder := [prog Expint.F64.of64 Expint.F64.P0.Gen.p0]
  ladderNoFma := [prog Expint.F64.of64 Expint.F64.P0.Gen.p0NoFma]

/-- What the family registers. -/
def expint64Entries : Entries where
  fams := [expint]

end Mathri.Registry
