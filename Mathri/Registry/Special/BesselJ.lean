/-
The registration of `j0f`, `j1f`, `y0f`, `y1f` and, in binary64, of `j0`, `j1`, `y0`, `y1` (docs/besselj.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselJ.Promise
public import Mathri.Special.BesselJ.F32.P0.Inst
public import Mathri.Special.BesselJ.F64.Promise
public import Mathri.Special.BesselJ.F64.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_j0f_*`. -/
def j0f : Fam where
  F := BesselJ.j0f
  ladder := [prog BesselJ.ofJ0f BesselJ.F32.P0.Inst.j0f_p0]
  ladderNoFma := [prog BesselJ.ofJ0f BesselJ.F32.P0.Inst.j0f_p0NoFma]

/-- `mathri_j1f_*`. -/
def j1f : Fam where
  F := BesselJ.j1f
  ladder := [prog BesselJ.ofJ1f BesselJ.F32.P0.Inst.j1f_p0]
  ladderNoFma := [prog BesselJ.ofJ1f BesselJ.F32.P0.Inst.j1f_p0NoFma]

/-- `mathri_y0f_*`. -/
def y0f : Fam where
  F := BesselJ.y0f
  ladder := [prog BesselJ.ofY0f BesselJ.F32.P0.Inst.y0f_p0]
  ladderNoFma := [prog BesselJ.ofY0f BesselJ.F32.P0.Inst.y0f_p0NoFma]

/-- `mathri_y1f_*`. -/
def y1f : Fam where
  F := BesselJ.y1f
  ladder := [prog BesselJ.ofY1f BesselJ.F32.P0.Inst.y1f_p0]
  ladderNoFma := [prog BesselJ.ofY1f BesselJ.F32.P0.Inst.y1f_p0NoFma]

/-- `mathri_j0_*`. -/
def j0 : Fam where
  F := BesselJ.F64.j0
  ladder := [prog BesselJ.F64.ofJ0 BesselJ.F64.P0.Inst.j0_p0]
  ladderNoFma := [prog BesselJ.F64.ofJ0 BesselJ.F64.P0.Inst.j0_p0NoFma]

/-- `mathri_j1_*`. -/
def j1 : Fam where
  F := BesselJ.F64.j1
  ladder := [prog BesselJ.F64.ofJ1 BesselJ.F64.P0.Inst.j1_p0]
  ladderNoFma := [prog BesselJ.F64.ofJ1 BesselJ.F64.P0.Inst.j1_p0NoFma]

/-- `mathri_y0_*`. -/
def y0 : Fam where
  F := BesselJ.F64.y0
  ladder := [prog BesselJ.F64.ofY0 BesselJ.F64.P0.Inst.y0_p0]
  ladderNoFma := [prog BesselJ.F64.ofY0 BesselJ.F64.P0.Inst.y0_p0NoFma]

/-- `mathri_y1_*`. -/
def y1 : Fam where
  F := BesselJ.F64.y1
  ladder := [prog BesselJ.F64.ofY1 BesselJ.F64.P0.Inst.y1_p0]
  ladderNoFma := [prog BesselJ.F64.ofY1 BesselJ.F64.P0.Inst.y1_p0NoFma]

def besselJEntries : Entries where
  fams := [j0f, j1f, y0f, y1f, j0, j1, y0, y1]

end Mathri.Registry
