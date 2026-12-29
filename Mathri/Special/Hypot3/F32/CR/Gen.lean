/-
`mathri_hypot3f_cr` (docs/hypot3.md): `√(x² + y² + z²)` in binary32, correctly rounded with no axiom.
One program for targets with FMA and without.
-/
module

public import Mathri.Special.Hypot3.F32.Fn
public import Mathri.Special.Hypot3.F32.Proof

@[expose] public section

namespace Mathri.Special.Hypot3.F32.CR.Gen

/-- Correctly rounded. -/
def cr : CertifiedCR32 where
  fn := crFn
  theorem_ := "Mathri.Special.Hypot3.F32.CR.Gen.cr"
  sound := crFn_run ▸ hypF_spec

end Mathri.Special.Hypot3.F32.CR.Gen
