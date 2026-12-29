/-
The binary64 arc sine, arc cosine and arc tangent in degrees: `asind`, `acosd`, `atand`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.ArcDeg.F64.Promise
public import Mathri.Special.ArcDeg.F64.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- A binary64 program of its own family. -/
def arcDeg64 (c : ArcDeg.CertifiedArcDeg64) : Rung (ArcDeg.arcDeg64 c.which) := { impl := ArcDeg.ofArcDeg64 c }

def asind : Fam where
  F := ArcDeg.arcDeg64 .sin
  ladder := [arcDeg64 ArcDeg.F64.P0.Inst.asind_p0]
  ladderNoFma := [arcDeg64 ArcDeg.F64.P0.Inst.asind_p0NoFma]

def acosd : Fam where
  F := ArcDeg.arcDeg64 .cos
  ladder := [arcDeg64 ArcDeg.F64.P0.Inst.acosd_p0]
  ladderNoFma := [arcDeg64 ArcDeg.F64.P0.Inst.acosd_p0NoFma]

def atand : Fam where
  F := ArcDeg.arcDeg64 .tan
  ladder := [arcDeg64 ArcDeg.F64.P0.Inst.atand_p0]
  ladderNoFma := [arcDeg64 ArcDeg.F64.P0.Inst.atand_p0NoFma]

/-- The binary64 inverse functions in degrees. -/
def arcDeg64Entries : Entries where
  fams := [asind, acosd, atand]

end Mathri.Registry
