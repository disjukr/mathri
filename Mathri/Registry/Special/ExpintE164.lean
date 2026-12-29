/-
The registration of the binary64 `expint_e1` (docs/expint.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.ExpintE1.F64.Promise
public import Mathri.Special.ExpintE1.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_expint_e1_*`. -/
def expintE1 : Fam where
  F := ExpintE1.F64.expintE1
  ladder := [prog ExpintE1.F64.of64 ExpintE1.F64.P0.Gen.p0]
  ladderNoFma := [prog ExpintE1.F64.of64 ExpintE1.F64.P0.Gen.p0NoFma]

/-- What the family registers. -/
def expintE164Entries : Entries where
  fams := [expintE1]

end Mathri.Registry
