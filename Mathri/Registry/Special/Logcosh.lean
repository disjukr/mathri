/-
The registration of `logcoshf` (docs/logcosh.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Logcosh.Promise
public import Mathri.Special.Logcosh.F32.P0.Gen
public import Mathri.Special.Logcosh.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_logcoshf_p0`: one program with FMA and one without. -/
def logcoshf : Fam where
  F := Logcosh.logcoshf
  ladder := [prog Logcosh.of32 Logcosh.F32.P0.Gen.certified]
  ladderNoFma := [prog Logcosh.of32 Logcosh.F32.P0.Gen.noFma]
  work := [prog Logcosh.of32 Logcosh.F32.P0.Any.certified]
  workNoFma := [prog Logcosh.of32 Logcosh.F32.P0.Any.certified]

/-- What the family registers. -/
def logcoshEntries : Entries where
  fams := [logcoshf]
  -- what `mathri_logcoshf_p0` runs outside round-to-nearest
  anyModes32 := [Logcosh.F32.P0.Any.alt]
  altModes32 := [Logcosh.F32.P0.Any.altP0]
  altModes32NoFma := [Logcosh.F32.P0.Any.altP0NoFma]

end Mathri.Registry
