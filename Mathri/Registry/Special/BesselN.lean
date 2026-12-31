/-
The registration of `jnf`, `ynf`, `jn` and `yn` (docs/jn.md), of the accuracies `_pNk`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselN.Promise
public import Mathri.Special.BesselN.F32.P0K.Inst
public import Mathri.Special.BesselN.F64.Promise
public import Mathri.Special.BesselN.F64.P0K.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_jnf_*k`. -/
def jnf : Fam where
  F := BesselN.jnf
  ladder := [prog BesselN.ofJnf BesselN.F32.P0K.Inst.jnf_p0k]
  ladderNoFma := [prog BesselN.ofJnf BesselN.F32.P0K.Inst.jnf_p0kNoFma]
  unit := .cond

/-- `mathri_ynf_*k`. -/
def ynf : Fam where
  F := BesselN.ynf
  ladder := [prog BesselN.ofYnf BesselN.F32.P0K.Inst.ynf_p0k]
  ladderNoFma := [prog BesselN.ofYnf BesselN.F32.P0K.Inst.ynf_p0kNoFma]
  unit := .cond

/-- `mathri_jn_*k`. -/
def jn : Fam where
  F := BesselN.F64.jn
  ladder := [prog BesselN.F64.ofJn BesselN.F64.P0K.Inst.jn_p0k]
  ladderNoFma := [prog BesselN.F64.ofJn BesselN.F64.P0K.Inst.jn_p0kNoFma]
  unit := .cond

/-- `mathri_yn_*k`. -/
def yn : Fam where
  F := BesselN.F64.yn
  ladder := [prog BesselN.F64.ofYn BesselN.F64.P0K.Inst.yn_p0k]
  ladderNoFma := [prog BesselN.F64.ofYn BesselN.F64.P0K.Inst.yn_p0kNoFma]
  unit := .cond

def besselNEntries : Entries where
  fams := [jnf, ynf, jn, yn]

end Mathri.Registry
