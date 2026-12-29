/-
The `cotpif` and `cotpi` families (docs/cotpi.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cotpi.Promise
public import Mathri.Special.Cotpi.F32.P0.Gen
public import Mathri.Special.Cotpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cotpif_*`. -/
def cotpif : Fam where
  F := Cotpi.cotpif
  ladder := [prog Cotpi.ofCotpif Cotpi.F32.P0.Gen.p0]
  ladderNoFma := [prog Cotpi.ofCotpif Cotpi.F32.P0.Gen.p0NoFma]

/-- `mathri_cotpi_*`. -/
def cotpi : Fam where
  F := Cotpi.cotpi
  ladder := [prog Cotpi.ofCotpi Cotpi.F64.P0.Gen.p0]
  ladderNoFma := [prog Cotpi.ofCotpi Cotpi.F64.P0.Gen.p0NoFma]

def cotpiEntries : Entries where
  fams := [cotpif, cotpi]

end Mathri.Registry
