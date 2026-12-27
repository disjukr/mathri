/-
The registration of `trigammaf` (`Mathri.Registry.Base`): one program without FMA, within one ulp for
`x > 0`, for both ladders.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Trigamma.Promise
public import Mathri.Special.Trigamma.F32.P0.Gen
public import Mathri.Special.Trigamma.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def trigammaf : Fam where
  F := Trigamma.trigammaf
  ladder := [prog Trigamma.ofTrigammaf Trigamma.F32.P0.Gen.certified]
  ladderNoFma := [prog Trigamma.ofTrigammaf Trigamma.F32.P0.Gen.certified]
  work := [prog Trigamma.ofTrigammaf Trigamma.F32.P0.Any.certified]
  workNoFma := [prog Trigamma.ofTrigammaf Trigamma.F32.P0.Any.certified]

/-- `trigammaf`. -/
def trigammaEntries : Entries where
  fams := [trigammaf]
  -- what `mathri_trigammaf_p0` runs outside round-to-nearest
  anyModes32 := [Trigamma.F32.P0.Any.alt]
  altModes32 := [Trigamma.F32.P0.Any.altP0]

end Mathri.Registry
