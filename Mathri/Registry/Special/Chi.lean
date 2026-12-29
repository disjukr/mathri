/-
The `chif` and `chi` families (docs/chi.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Chi.Promise
public import Mathri.Special.Chi.F32.P0.Gen
public import Mathri.Special.Chi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_chif_*`. -/
def chif : Fam where
  F := Chi.chif
  ladder := [prog Chi.ofChif Chi.F32.P0.Gen.p0]
  ladderNoFma := [prog Chi.ofChif Chi.F32.P0.Gen.p0NoFma]

/-- `mathri_chi_*`. -/
def chi : Fam where
  F := Chi.chi
  ladder := [prog Chi.ofChi Chi.F64.P0.Gen.p0]
  ladderNoFma := [prog Chi.ofChi Chi.F64.P0.Gen.p0NoFma]

/-- What the families register. -/
def chiEntries : Entries where
  fams := [chif, chi]

end Mathri.Registry
