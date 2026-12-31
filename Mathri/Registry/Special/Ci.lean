/-
The `cif` and `ci` families (docs/ci.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ci.Promise
public import Mathri.Special.Ci.F32.P0A.Gen
public import Mathri.Special.Ci.F64.P0A.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cif_*a`. -/
def cif : Fam where
  F := Ci.cif
  ladder := [prog Ci.ofCif Ci.F32.P0A.Gen.p0]
  ladderNoFma := [prog Ci.ofCif Ci.F32.P0A.Gen.p0NoFma]
  unit := .amp

/-- `mathri_ci_*a`. -/
def ci : Fam where
  F := Ci.ci
  ladder := [prog Ci.ofCi Ci.F64.P0A.Gen.p0]
  ladderNoFma := [prog Ci.ofCi Ci.F64.P0A.Gen.p0NoFma]
  unit := .amp

/-- What the families register. -/
def ciEntries : Entries where
  fams := [cif, ci]

end Mathri.Registry
