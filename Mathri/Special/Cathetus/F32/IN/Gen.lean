/-
`mathri_cathetusf_in` (`Mathri.Special.Cathetus.F32.IN.Fn`), with its proof.
-/
module

public import Mathri.Special.Cathetus.F32.IN.Proof

@[expose] public section

namespace Mathri.Special.Cathetus.F32.IN.Gen

def cathetusf_in : CertifiedIn32 :=
  ⟨inFn, "Mathri.Special.Cathetus.F32.inF_spec", by rw [inFn_run]; exact inF_spec⟩

end Mathri.Special.Cathetus.F32.IN.Gen
