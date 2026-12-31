/-
The certified programs of `rel_entrf` and `rel_entr`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.RelEntr.Promise
public import Mathri.Special.RelEntr.F32.P0.Gen
public import Mathri.Special.RelEntr.F64.P0.Gen
public import Mathri.Special.RelEntr.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def rel_entrf : Fam where
  F := RelEntr.rel_entrf
  ladder := [prog RelEntr.ofRel_entrf RelEntr.F32.P0.Gen.certified]
  ladderNoFma := [prog RelEntr.ofRel_entrf RelEntr.F32.P0.Gen.noFma]
  work := [prog RelEntr.ofRel_entrf RelEntr.F32.P0.Any.relCertified]
  workNoFma := [prog RelEntr.ofRel_entrf RelEntr.F32.P0.Any.relCertified]

def rel_entr : Fam where
  F := RelEntr.rel_entr
  ladder := [prog RelEntr.ofRel_entr RelEntr.F64.P0.Gen.certified]
  ladderNoFma := [prog RelEntr.ofRel_entr RelEntr.F64.P0.Gen.noFma]

def relEntrEntries : Entries where
  fams := [rel_entrf, rel_entr]
  -- what `mathri_rel_entrf_p0` runs outside round-to-nearest
  anyModes32Of2 := [RelEntr.F32.P0.Any.relAlt]
  altModes32Of2 := [RelEntr.F32.P0.Any.relAltP0]
  altModes32Of2NoFma := [RelEntr.F32.P0.Any.relAltP0NoFma]

end Mathri.Registry
