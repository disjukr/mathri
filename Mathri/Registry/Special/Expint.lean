/-
The registration of `expintf` (docs/expintf.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Expint.F32.P0.Gen
public import Mathri.Special.Expint.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `expintf`: the programs have no FMA and serve both ladders. `mathri_expintf_p0` is proved in
round-to-nearest, and runs the program of every mode outside it. -/
def expintfFam : Fam where
  F := Expint.expintf
  ladder := [prog Expint.ofExpintf Expint.F32.P0.Gen.p0]
  ladderNoFma := [prog Expint.ofExpintf Expint.F32.P0.Gen.p0]
  work := [prog Expint.ofExpintf Expint.F32.P0.Any.certified]
  workNoFma := [prog Expint.ofExpintf Expint.F32.P0.Any.certified]

/-- What this module registers. -/
def expintEntries : Entries where
  fams := [expintfFam]
  anyModes32 := [Expint.F32.P0.Any.alt]
  altModes32 := [Expint.F32.P0.Any.altP0]

end Mathri.Registry
