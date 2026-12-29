/-
The `log1pmx` family (docs/log1pmx.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Log1pmx.Promise
public import Mathri.Special.Log1pmx.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_log1pmx_*`. -/
def log1pmx : Fam where
  F := Log1pmx.log1pmx
  ladder := [prog Log1pmx.ofLog1pmx Log1pmx.F64.P0.Gen.p0]
  ladderNoFma := [prog Log1pmx.ofLog1pmx Log1pmx.F64.P0.Gen.p0NoFma]

def log1pmxEntries : Entries where
  fams := [log1pmx]

end Mathri.Registry
