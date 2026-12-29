/-
The `sif` and `si` families (docs/si.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Si.Promise
public import Mathri.Special.Si.F32.P0.Gen
public import Mathri.Special.Si.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sif_*`. -/
def sif : Fam where
  F := Si.sif
  ladder := [prog Si.ofSif Si.F32.P0.Gen.p0]
  ladderNoFma := [prog Si.ofSif Si.F32.P0.Gen.p0NoFma]

/-- `mathri_si_*`. -/
def si : Fam where
  F := Si.si
  ladder := [prog Si.ofSi Si.F64.P0.Gen.p0]
  ladderNoFma := [prog Si.ofSi Si.F64.P0.Gen.p0NoFma]

/-- What the families register. -/
def siEntries : Entries where
  fams := [sif, si]

end Mathri.Registry
