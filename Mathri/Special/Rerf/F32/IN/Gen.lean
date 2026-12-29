/-
`mathri_rerff_in` (docs/rerf.md): the strict enclosure of the binary32 `1/erf`, the ends of the binary64 of
`mathri_rerff_cr`, under the same axiom `Mathri.TMD.rerff_cell`. It has no FMA and serves both ladders.
-/
module

public import Mathri.Special.Rerf.F32.CR.Gen

@[expose] public section

namespace Mathri.Special.Rerf.F32.IN.Gen

open Mathri.Special.Rerf Mathri.Special.Rerf.F32 Mathri.Erf.F32.CR.Estrin

/-- `mathri_rerff_in`. -/
def certified : CertifiedIn :=
  ⟨inFn false Data.T "mathri_rerff_in", "Mathri.Special.Rerf.F32.IN.Gen.certified",
    inFn_spec Mathri.Erf.F32.CR.Estrin.NoFma.ok Mathri.TMD.rerff_cell CR.Gen.nearN _⟩

end Mathri.Special.Rerf.F32.IN.Gen
