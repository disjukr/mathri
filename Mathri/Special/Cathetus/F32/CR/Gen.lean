/-
`mathri_cathetusf_cr` (docs/cathetus.md): `√(x² − y²)` in binary32, correctly rounded with no axiom.
One program for targets with FMA and without.
-/
module

public import Mathri.Special.Cathetus.F32.Fn
public import Mathri.Special.Cathetus.F32.Proof

@[expose] public section

namespace Mathri.Special.Cathetus.F32.CR.Gen

/-- Correctly rounded. -/
def cr : CertifiedCR32 where
  fn := crFn
  theorem_ := "Mathri.Special.Cathetus.F32.CR.Gen.cr"
  sound := crFn_run ▸ cathF_spec

end Mathri.Special.Cathetus.F32.CR.Gen
