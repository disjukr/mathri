/-
The certified programs of `kl_divf` and `kl_div`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.KlDiv.Promise
public import Mathri.Special.KlDiv.F32.P0.Gen
public import Mathri.Special.KlDiv.F64.P0.Gen
public import Mathri.Special.RelEntr.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def kl_divf : Fam where
  F := KlDiv.kl_divf
  ladder := [prog KlDiv.ofKl_divf KlDiv.F32.P0.Gen.certified]
  ladderNoFma := [prog KlDiv.ofKl_divf KlDiv.F32.P0.Gen.noFma]
  work := [prog KlDiv.ofKl_divf RelEntr.F32.P0.Any.klCertified]
  workNoFma := [prog KlDiv.ofKl_divf RelEntr.F32.P0.Any.klCertified]

def kl_div : Fam where
  F := KlDiv.kl_div
  ladder := [prog KlDiv.ofKl_div KlDiv.F64.P0.Gen.certified]
  ladderNoFma := [prog KlDiv.ofKl_div KlDiv.F64.P0.Gen.noFma]

def klDivEntries : Entries where
  fams := [kl_divf, kl_div]
  -- what `mathri_kl_divf_p0` runs outside round-to-nearest
  anyModes32Of2 := [RelEntr.F32.P0.Any.klAlt]
  altModes32Of2 := [RelEntr.F32.P0.Any.klAltP0]
  altModes32Of2NoFma := [RelEntr.F32.P0.Any.klAltP0NoFma]

end Mathri.Registry
