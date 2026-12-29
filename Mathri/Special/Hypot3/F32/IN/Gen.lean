/-
`mathri_hypot3f_in` (`Mathri.Special.Hypot3.F32.IN.Fn`), with its proof.
-/
module

public import Mathri.Special.Hypot3.F32.IN.Proof

@[expose] public section

namespace Mathri.Special.Hypot3.F32.IN.Gen

def hypot3f_in : CertifiedIn32 :=
  ⟨inFn, "Mathri.Special.Hypot3.F32.inF_spec", by rw [inFn_run]; exact inF_spec⟩

end Mathri.Special.Hypot3.F32.IN.Gen
