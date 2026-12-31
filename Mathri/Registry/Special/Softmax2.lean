/-
The certified programs of `softmax2f` and `softmax2`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Softmax2.Promise
public import Mathri.Special.Softmax2.F32.P0.Gen
public import Mathri.Special.Softmax2.F64.P0.Gen
public import Mathri.Special.Softmax2.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def softmax2f : Fam where
  F := Softmax2.softmax2f
  ladder := [prog Softmax2.ofSoftmax2f Softmax2.F32.P0.Gen.certified]
  ladderNoFma := [prog Softmax2.ofSoftmax2f Softmax2.F32.P0.Gen.noFma]
  work := [prog Softmax2.ofSoftmax2f Softmax2.F32.P0.Any.certified]
  workNoFma := [prog Softmax2.ofSoftmax2f Softmax2.F32.P0.Any.certified]

def softmax2 : Fam where
  F := Softmax2.softmax2
  ladder := [prog Softmax2.ofSoftmax2 Softmax2.F64.P0.Gen.certified]
  ladderNoFma := [prog Softmax2.ofSoftmax2 Softmax2.F64.P0.Gen.noFma]

def softmax2Entries : Entries where
  fams := [softmax2f, softmax2]
  -- what `mathri_softmax2f_p0` runs outside round-to-nearest
  anyModes32Of2 := [Softmax2.F32.P0.Any.alt]
  altModes32Of2 := [Softmax2.F32.P0.Any.altP0]
  altModes32Of2NoFma := [Softmax2.F32.P0.Any.altP0NoFma]

end Mathri.Registry
