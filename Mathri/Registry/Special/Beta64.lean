/-
The certified programs of the binary64 `beta` (docs/beta64.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Beta.Promise64
public import Mathri.Special.Beta.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_beta_*`. -/
def beta : Fam where
  F := Beta.beta
  ladder := [prog Beta.ofBeta Beta.F64.P0.Gen.p0]
  ladderNoFma := [prog Beta.ofBeta Beta.F64.P0.Gen.p0NoFma]

def beta64Entries : Entries where
  fams := [beta]

end Mathri.Registry
