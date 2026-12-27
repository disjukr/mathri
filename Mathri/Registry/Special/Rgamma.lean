/-
The `rgammaf` and `rgamma` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Rgamma.Promise
public import Mathri.Special.Rgamma.F32.P0.Gen
public import Mathri.Special.Rgamma.F32.P0.Any
public import Mathri.Special.Rgamma.F64.P2.Gen
public import Mathri.Special.Rgamma.F64.P2.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_rgammaf_*`: one program, with no FMA. -/
def rgammaf : Fam where
  F := Rgamma.rgammaf
  ladder := [prog Rgamma.ofRgammaf Rgamma.F32.P0.Gen.certified]
  ladderNoFma := [prog Rgamma.ofRgammaf Rgamma.F32.P0.Gen.certified]
  work := [prog Rgamma.ofRgammaf Rgamma.F32.P0.Any.certified]
  workNoFma := [prog Rgamma.ofRgammaf Rgamma.F32.P0.Any.certified]

/-- `mathri_rgamma_pN` from `N = 2` on: one program, with no FMA. -/
def rgamma : Fam where
  F := Rgamma.rgamma
  ladder := [prog Rgamma.ofRgamma Rgamma.F64.P2.Gen.certified]
  ladderNoFma := [prog Rgamma.ofRgamma Rgamma.F64.P2.Gen.certified]
  minP := 2

def rgammaEntries : Entries where
  fams := [rgammaf, rgamma]
  -- what `mathri_rgammaf_p0` runs outside round-to-nearest
  anyModes32 := [Rgamma.F32.P0.Any.alt]
  altModes32 := [Rgamma.F32.P0.Any.altP0]
  -- what `mathri_rgamma_p2` runs outside round-to-nearest
  tryModes := [Rgamma.F64.P2.Any.alt]

end Mathri.Registry
