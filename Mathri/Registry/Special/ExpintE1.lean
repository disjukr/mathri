/-
The registration of `expint_e1f` (docs/expint_e1f.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.ExpintE1.F32.P0.Gen
public import Mathri.Special.ExpintE1.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `expint_e1f`: one program with FMA and one without. `mathri_expint_e1f_p0` is proved
in round-to-nearest, and runs the program of every mode outside it. -/
def expintE1fFam : Fam where
  F := ExpintE1.expintE1f
  ladder := [prog ExpintE1.ofExpintE1f ExpintE1.F32.P0.Gen.p0]
  ladderNoFma := [prog ExpintE1.ofExpintE1f ExpintE1.F32.P0.Gen.p0NoFma]
  work := [prog ExpintE1.ofExpintE1f ExpintE1.F32.P0.Any.certified]
  workNoFma := [prog ExpintE1.ofExpintE1f ExpintE1.F32.P0.Any.certified]

/-- What this module registers. -/
def expintE1Entries : Entries where
  fams := [expintE1fFam]
  anyModes32 := [ExpintE1.F32.P0.Any.alt]
  altModes32 := [ExpintE1.F32.P0.Any.altP0]
  altModes32NoFma := [ExpintE1.F32.P0.Any.altP0NoFma]

end Mathri.Registry
