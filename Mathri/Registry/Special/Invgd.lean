/-
The registration of `invgdf` (docs/invgd.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Invgd.Promise
public import Mathri.Special.Invgd.F32.P0.Gen
public import Mathri.Special.Invgd.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_invgdf_p0`: one program with FMA and one without. -/
def invgdf : Fam where
  F := Invgd.invgdf
  ladder := [prog Invgd.of32 Invgd.F32.P0.Gen.certified]
  ladderNoFma := [prog Invgd.of32 Invgd.F32.P0.Gen.noFma]
  work := [prog Invgd.of32 Invgd.F32.P0.Any.certified]
  workNoFma := [prog Invgd.of32 Invgd.F32.P0.Any.certified]

/-- What the family registers. -/
def invgdEntries : Entries where
  fams := [invgdf]
  -- what `mathri_invgdf_p0` runs outside round-to-nearest
  anyModes32 := [Invgd.F32.P0.Any.alt]
  altModes32 := [Invgd.F32.P0.Any.altP0]
  altModes32NoFma := [Invgd.F32.P0.Any.altP0NoFma]

end Mathri.Registry
