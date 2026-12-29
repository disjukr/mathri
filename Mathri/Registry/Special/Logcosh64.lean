/-
The registration of the binary64 `logcosh` (docs/logcosh64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Logcosh.F64.Promise
public import Mathri.Special.Logcosh.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_logcosh_*`. -/
def logcosh : Fam where
  F := Logcosh.F64.logcosh
  ladder := [prog Logcosh.F64.of64 Logcosh.F64.P0.Gen.p0]
  ladderNoFma := [prog Logcosh.F64.of64 Logcosh.F64.P0.Gen.p0NoFma]

/-- What the family registers. -/
def logcosh64Entries : Entries where
  fams := [logcosh]

end Mathri.Registry
