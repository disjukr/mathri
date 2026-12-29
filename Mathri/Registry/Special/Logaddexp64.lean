/-
The certified programs of the binary64 `logaddexp` (docs/logaddexp64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Logaddexp.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_logaddexp_*`. -/
def logaddexp : Fam where
  F := Logaddexp.logaddexp
  ladder := [prog Logaddexp.ofLogaddexp Logaddexp.F64.P0.Gen.p0]
  ladderNoFma := [prog Logaddexp.ofLogaddexp Logaddexp.F64.P0.Gen.p0NoFma]

def logaddexp64Entries : Entries where
  fams := [logaddexp]

end Mathri.Registry
