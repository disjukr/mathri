/-
The registration of `ivf` and `kvf` (docs/iv.md), of the accuracies `_pNk`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselV.Promise
public import Mathri.Special.BesselV.F32.P0K.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_ivf_*k`. -/
def ivf : Fam where
  F := BesselV.ivf
  ladder := [prog BesselV.ofIvf BesselV.F32.P0K.Inst.ivf_p0k]
  ladderNoFma := [prog BesselV.ofIvf BesselV.F32.P0K.Inst.ivf_p0kNoFma]
  condK := true

/-- `mathri_kvf_*k`. -/
def kvf : Fam where
  F := BesselV.kvf
  ladder := [prog BesselV.ofKvf BesselV.F32.P0K.Inst.kvf_p0k]
  ladderNoFma := [prog BesselV.ofKvf BesselV.F32.P0K.Inst.kvf_p0kNoFma]
  condK := true

def besselVEntries : Entries where
  fams := [ivf, kvf]

end Mathri.Registry
