/-
The registration of `i0ef`, `i1ef`, `i2f` and, in binary64, of `i0`, `i1`, `i2`, `i0e`, `i1e` (docs/besselin.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselIn.Promise
public import Mathri.Special.BesselIn.F32.P0.Inst
public import Mathri.Special.BesselIn.F64.Promise
public import Mathri.Special.BesselIn.F64.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_i0ef_*`. -/
def i0ef : Fam where
  F := BesselIn.i0ef
  ladder := [prog BesselIn.ofI0ef BesselIn.F32.P0.Inst.i0ef_p0]
  ladderNoFma := [prog BesselIn.ofI0ef BesselIn.F32.P0.Inst.i0ef_p0NoFma]

/-- `mathri_i1ef_*`. -/
def i1ef : Fam where
  F := BesselIn.i1ef
  ladder := [prog BesselIn.ofI1ef BesselIn.F32.P0.Inst.i1ef_p0]
  ladderNoFma := [prog BesselIn.ofI1ef BesselIn.F32.P0.Inst.i1ef_p0NoFma]

/-- `mathri_i2f_*`. -/
def i2f : Fam where
  F := BesselIn.i2f
  ladder := [prog BesselIn.ofI2f BesselIn.F32.P0.Inst.i2f_p0]
  ladderNoFma := [prog BesselIn.ofI2f BesselIn.F32.P0.Inst.i2f_p0NoFma]

/-- `mathri_i0_*`. -/
def i0 : Fam where
  F := BesselIn.F64.i0
  ladder := [prog BesselIn.F64.ofI0 BesselIn.F64.P0.Inst.i0_p0]
  ladderNoFma := [prog BesselIn.F64.ofI0 BesselIn.F64.P0.Inst.i0_p0NoFma]

/-- `mathri_i1_*`. -/
def i1 : Fam where
  F := BesselIn.F64.i1
  ladder := [prog BesselIn.F64.ofI1 BesselIn.F64.P0.Inst.i1_p0]
  ladderNoFma := [prog BesselIn.F64.ofI1 BesselIn.F64.P0.Inst.i1_p0NoFma]

/-- `mathri_i2_*`. -/
def i2 : Fam where
  F := BesselIn.F64.i2
  ladder := [prog BesselIn.F64.ofI2 BesselIn.F64.P0.Inst.i2_p0]
  ladderNoFma := [prog BesselIn.F64.ofI2 BesselIn.F64.P0.Inst.i2_p0NoFma]

/-- `mathri_i0e_*`. -/
def i0e : Fam where
  F := BesselIn.F64.i0e
  ladder := [prog BesselIn.F64.ofI0e BesselIn.F64.P0.Inst.i0e_p0]
  ladderNoFma := [prog BesselIn.F64.ofI0e BesselIn.F64.P0.Inst.i0e_p0NoFma]

/-- `mathri_i1e_*`. -/
def i1e : Fam where
  F := BesselIn.F64.i1e
  ladder := [prog BesselIn.F64.ofI1e BesselIn.F64.P0.Inst.i1e_p0]
  ladderNoFma := [prog BesselIn.F64.ofI1e BesselIn.F64.P0.Inst.i1e_p0NoFma]

def besselInEntries : Entries where
  fams := [i0ef, i1ef, i2f, i0, i1, i2, i0e, i1e]

end Mathri.Registry
