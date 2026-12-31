/-
The registration of `gdf` (docs/gd.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Gd.Promise
public import Mathri.Special.Gd.F32.P0.Gen
public import Mathri.Special.Gd.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_gdf_p0`: one program with FMA and one without. -/
def gdf : Fam where
  F := Gd.gdf
  ladder := [prog Gd.of32 Gd.F32.P0.Gen.certified]
  ladderNoFma := [prog Gd.of32 Gd.F32.P0.Gen.noFma]
  work := [prog Gd.of32 Gd.F32.P0.Any.certified]
  workNoFma := [prog Gd.of32 Gd.F32.P0.Any.certified]

/-- What the family registers. -/
def gdEntries : Entries where
  fams := [gdf]
  -- what `mathri_gdf_p0` runs outside round-to-nearest
  anyModes32 := [Gd.F32.P0.Any.alt]
  altModes32 := [Gd.F32.P0.Any.altP0]
  altModes32NoFma := [Gd.F32.P0.Any.altP0NoFma]

end Mathri.Registry
