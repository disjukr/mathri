/-
The `cif` and `ci` families (docs/ci.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ci.Promise
public import Mathri.Special.Ci.F32.P0.Gen
public import Mathri.Special.Ci.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cif_*`. -/
def cif : Fam where
  F := Ci.cif
  ladder := [prog Ci.ofCif Ci.F32.P0.Gen.p0]
  ladderNoFma := [prog Ci.ofCif Ci.F32.P0.Gen.p0NoFma]

/-- `mathri_ci_*`. -/
def ci : Fam where
  F := Ci.ci
  ladder := [prog Ci.ofCi Ci.F64.P0.Gen.p0]
  ladderNoFma := [prog Ci.ofCi Ci.F64.P0.Gen.p0NoFma]

/-- What the families register. -/
def ciEntries : Entries where
  fams := [cif, ci]

end Mathri.Registry
