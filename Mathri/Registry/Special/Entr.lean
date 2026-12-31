/-
The certified programs of `entrf` and `entr`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Entr.Promise
public import Mathri.Special.Entr.F32.P0.Gen
public import Mathri.Special.Entr.F64.P0.Gen
public import Mathri.Special.Entr.F64.P2.Gen
public import Mathri.Special.Entr.F64.AnyMode
public import Mathri.Special.Entr.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def entrf : Fam where
  F := Entr.entrf
  -- in scalar code the program proved in every mode is the faster one
  ladder := [progV Entr.ofEntrf Entr.F32.P0.Any.cert0 Entr.F32.P0.Gen.certified]
  ladderNoFma := [progV Entr.ofEntrf Entr.F32.P0.Any.cert0 Entr.F32.P0.Gen.noFma]
  work := [prog Entr.ofEntrf Entr.F32.P0.Any.certified]
  workNoFma := [prog Entr.ofEntrf Entr.F32.P0.Any.certified]

def entr : Fam where
  F := Entr.entr
  ladder := [prog Entr.ofEntr Entr.F64.P2.Gen.certified,
    prog Entr.ofEntr Entr.F64.P0.Gen.certified]
  ladderNoFma := [prog Entr.ofEntr Entr.F64.P2.Gen.noFma,
    prog Entr.ofEntr Entr.F64.P0.Gen.noFma]

def entrEntries : Entries where
  fams := [entrf, entr]
  -- what `mathri_entr_p2` runs outside round-to-nearest
  altModes64 := [Entr.F64.AnyMode.alt]
  altModes64NoFma := [Entr.F64.AnyMode.altNoFma]
  -- what the SPMD versions of `mathri_entrf_p0` run outside round-to-nearest
  anyModes32 := [Entr.F32.P0.Any.any0, Entr.F32.P0.Any.alt]
  anyModes32NoFma := [Entr.F32.P0.Any.any0]
  altModes32 := [Entr.F32.P0.Any.altP0]
  altModes32NoFma := [Entr.F32.P0.Any.altP0NoFma]

end Mathri.Registry
