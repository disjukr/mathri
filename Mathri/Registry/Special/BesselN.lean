/-
The registration of `jnf` and `ynf` (docs/jn.md), of the accuracies `_pNk`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselN.Promise
public import Mathri.Special.BesselN.F32.P0K.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_jnf_*k`. -/
def jnf : Fam where
  F := BesselN.jnf
  ladder := [prog BesselN.ofJnf BesselN.F32.P0K.Inst.jnf_p0k]
  ladderNoFma := [prog BesselN.ofJnf BesselN.F32.P0K.Inst.jnf_p0kNoFma]
  condK := true

/-- `mathri_ynf_*k`. -/
def ynf : Fam where
  F := BesselN.ynf
  ladder := [prog BesselN.ofYnf BesselN.F32.P0K.Inst.ynf_p0k]
  ladderNoFma := [prog BesselN.ofYnf BesselN.F32.P0K.Inst.ynf_p0kNoFma]
  condK := true

def besselNEntries : Entries where
  fams := [jnf, ynf]

end Mathri.Registry
