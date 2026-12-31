/-
The `cotpif` and `cotpi` families (docs/cotpi.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cotpi.Promise
public import Mathri.Special.Cotpi.F32.P0.Gen
public import Mathri.Special.Cotpi.F32.Any
public import Mathri.Special.Cotpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cotpif_*`. -/
def cotpif : Fam where
  F := Cotpi.cotpif
  ladder := [prog Cotpi.ofCotpif Cotpi.F32.P0.Gen.p0]
  ladderNoFma := [prog Cotpi.ofCotpif Cotpi.F32.P0.Gen.p0NoFma]
  work := [prog Cotpi.ofCotpif Cotpi.F32.Any.certified]
  workNoFma := [prog Cotpi.ofCotpif Cotpi.F32.Any.certified]

/-- `mathri_cotpi_*`. -/
def cotpi : Fam where
  F := Cotpi.cotpi
  ladder := [prog Cotpi.ofCotpi Cotpi.F64.P0.Gen.p0]
  ladderNoFma := [prog Cotpi.ofCotpi Cotpi.F64.P0.Gen.p0NoFma]

def cotpiEntries : Entries where
  fams := [cotpif, cotpi]
  -- what `mathri_cotpif_p0` runs outside round-to-nearest
  anyModes32 := [Cotpi.F32.Any.alt]
  altModes32 := [Cotpi.F32.Any.altP0]
  altModes32NoFma := [Cotpi.F32.Any.altP0NoFma]

end Mathri.Registry
