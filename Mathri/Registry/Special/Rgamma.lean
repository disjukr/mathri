/-
The `rgammaf` and `rgamma` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Rgamma.Promise
public import Mathri.Special.Rgamma.F32.P0.Gen
public import Mathri.Special.Rgamma.F64.P2.Gen
public import Mathri.Special.Rgamma.F64.P2.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_rgammaf_*`: one program, without FMA. -/
def rgammaf : Fam where
  F := Rgamma.rgammaf
  ladder := [prog Rgamma.ofRgammaf Rgamma.F32.P0.Gen.certified]
  ladderNoFma := [prog Rgamma.ofRgammaf Rgamma.F32.P0.Gen.certified]

/-- `mathri_rgamma_pN` from `N = 2` on: one program with FMA and one without. -/
def rgamma : Fam where
  F := Rgamma.rgamma
  ladder := [prog Rgamma.ofRgamma Rgamma.F64.P2.Gen.certified]
  ladderNoFma := [prog Rgamma.ofRgamma Rgamma.F64.P2.Gen.noFma]
  minP := 2

def rgammaEntries : Entries where
  fams := [rgammaf, rgamma]
  -- `mathri_rgammaf_p0` is proved in every mode
  anyModes32 := [Rgamma.F32.P0.Gen.alt]
  -- what `mathri_rgamma_p2` runs outside round-to-nearest
  tryModes := [Rgamma.F64.P2.Any.alt]
  tryModesNoFma := [Rgamma.F64.P2.Any.altNoFma]

end Mathri.Registry
