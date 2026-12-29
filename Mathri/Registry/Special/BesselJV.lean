/-
The registration of `jvf` and `yvf` (docs/jv.md), of the accuracies `_pNk`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselJV.Promise
public import Mathri.Special.BesselJV.F32.P0K.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_jvf_*k`. -/
def jvf : Fam where
  F := BesselJV.jvf
  ladder := [prog BesselJV.ofJvf BesselJV.F32.P0K.Inst.jvf_p0k]
  ladderNoFma := [prog BesselJV.ofJvf BesselJV.F32.P0K.Inst.jvf_p0kNoFma]
  condK := true

/-- `mathri_yvf_*k`. -/
def yvf : Fam where
  F := BesselJV.yvf
  ladder := [prog BesselJV.ofYvf BesselJV.F32.P0K.Inst.yvf_p0k]
  ladderNoFma := [prog BesselJV.ofYvf BesselJV.F32.P0K.Inst.yvf_p0kNoFma]
  condK := true

def besselJVEntries : Entries where
  fams := [jvf, yvf]

end Mathri.Registry
