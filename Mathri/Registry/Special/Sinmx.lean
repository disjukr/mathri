/-
The `sinmxf` and `sinmx` families (docs/sinmx.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sinmx.Promise
public import Mathri.Special.Sinmx.F32.P0.Gen
public import Mathri.Special.Sinmx.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sinmxf_*`. -/
def sinmxf : Fam where
  F := Sinmx.sinmxf
  ladder := [prog Sinmx.ofSinmxf Sinmx.F32.P0.Gen.p0]
  ladderNoFma := [prog Sinmx.ofSinmxf Sinmx.F32.P0.Gen.p0NoFma]

/-- `mathri_sinmx_*`. -/
def sinmx : Fam where
  F := Sinmx.sinmx
  ladder := [prog Sinmx.ofSinmx Sinmx.F64.P0.Gen.p0]
  ladderNoFma := [prog Sinmx.ofSinmx Sinmx.F64.P0.Gen.p0NoFma]

def sinmxEntries : Entries where
  fams := [sinmxf, sinmx]

end Mathri.Registry
