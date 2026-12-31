/-
The certified programs of `xlogyf` and `xlogy`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Xlogy.Promise
public import Mathri.Special.Xlogy.F32.P0.Gen
public import Mathri.Special.Xlogy.F64.P0.Gen
public import Mathri.Special.Xlogy.F64.P2.Gen
public import Mathri.Special.Xlogy.F64.AnyMode
public import Mathri.Special.Xlogy.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def xlogyf : Fam where
  F := Xlogy.xlogyf
  -- in scalar code the program proved in every mode is the faster one
  ladder := [progV Xlogy.ofXlogyf Xlogy.F32.P0.Any.cert0 Xlogy.F32.P0.Gen.certified]
  ladderNoFma := [progV Xlogy.ofXlogyf Xlogy.F32.P0.Any.cert0 Xlogy.F32.P0.Gen.noFma]
  work := [prog Xlogy.ofXlogyf Xlogy.F32.P0.Any.certified]
  workNoFma := [prog Xlogy.ofXlogyf Xlogy.F32.P0.Any.certified]

def xlogy : Fam where
  F := Xlogy.xlogy
  ladder := [prog Xlogy.ofXlogy Xlogy.F64.P2.Gen.certified,
    prog Xlogy.ofXlogy Xlogy.F64.P0.Gen.certified]
  ladderNoFma := [prog Xlogy.ofXlogy Xlogy.F64.P2.Gen.noFma,
    prog Xlogy.ofXlogy Xlogy.F64.P0.Gen.noFma]

def xlogyEntries : Entries where
  fams := [xlogyf, xlogy]
  -- what `mathri_xlogy_p2` runs outside round-to-nearest
  tryModes := [Xlogy.F64.AnyMode.alt]
  tryModesNoFma := [Xlogy.F64.AnyMode.altNoFma]
  -- what the SPMD versions of `mathri_xlogyf_p0` run outside round-to-nearest
  anyModes32Of2 := [Xlogy.F32.P0.Any.any0, Xlogy.F32.P0.Any.alt]
  anyModes32Of2NoFma := [Xlogy.F32.P0.Any.any0]
  altModes32Of2 := [Xlogy.F32.P0.Any.altP0]
  altModes32Of2NoFma := [Xlogy.F32.P0.Any.altP0NoFma]

end Mathri.Registry
