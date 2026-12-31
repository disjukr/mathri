/-
The certified programs of `xlog1pyf` and `xlog1py`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Xlog1py.Promise
public import Mathri.Special.Xlog1py.F32.P0.Gen
public import Mathri.Special.Xlog1py.F64.P0.Gen
public import Mathri.Special.Xlog1py.F64.P2.Gen
public import Mathri.Special.Xlog1py.F64.AnyMode
public import Mathri.Special.Xlog1py.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def xlog1pyf : Fam where
  F := Xlog1py.xlog1pyf
  -- in scalar code the program proved in every mode is the faster one
  ladder := [progV Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Any.cert0 Xlog1py.F32.P0.Gen.certified]
  ladderNoFma := [progV Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Any.cert0 Xlog1py.F32.P0.Gen.noFma]
  work := [prog Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Any.certified]
  workNoFma := [prog Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Any.certified]

def xlog1py : Fam where
  F := Xlog1py.xlog1py
  ladder := [prog Xlog1py.ofXlog1py Xlog1py.F64.P2.Gen.certified,
    prog Xlog1py.ofXlog1py Xlog1py.F64.P0.Gen.certified]
  ladderNoFma := [prog Xlog1py.ofXlog1py Xlog1py.F64.P2.Gen.noFma,
    prog Xlog1py.ofXlog1py Xlog1py.F64.P0.Gen.noFma]

def xlog1pyEntries : Entries where
  fams := [xlog1pyf, xlog1py]
  -- what `mathri_xlog1py_p2` runs outside round-to-nearest
  tryModes := [Xlog1py.F64.AnyMode.alt]
  tryModesNoFma := [Xlog1py.F64.AnyMode.altNoFma]
  -- what the SPMD versions of `mathri_xlog1pyf_p0` run outside round-to-nearest
  anyModes32Of2 := [Xlog1py.F32.P0.Any.any0, Xlog1py.F32.P0.Any.alt]
  anyModes32Of2NoFma := [Xlog1py.F32.P0.Any.any0]
  altModes32Of2 := [Xlog1py.F32.P0.Any.altP0]
  altModes32Of2NoFma := [Xlog1py.F32.P0.Any.altP0NoFma]

end Mathri.Registry
