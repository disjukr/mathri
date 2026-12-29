/-
`mathri_rerff_cr` (docs/rerf.md): the binary32 `1/erf`, correctly rounded under `Mathri.TMD.rerff_cell`, on
the cells of `mathri_erff_cr`, with FMA (`certified`) and without (`noFma`). The directed modes run
`mathri_rerff_in`.
-/
module

public import Mathri.Special.Rerf.F32.CR.Spec
public import Mathri.Erf.F32.CR.Estrin.Gen
public import Mathri.Erf.F32.CR.Estrin.NoFma

@[expose] public section

namespace Mathri.Special.Rerf.F32.CR.Gen

open Mathri.Special.Rerf Mathri.Special.Rerf.F32 Mathri.Erf.F32.CR.Estrin

set_option maxRecDepth 100000 in
/-- The inputs the axiom lists. -/
theorem near : nearOK true Data.T Mathri.TMD.rerffCellNear = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nearN : nearOK false Data.T Mathri.TMD.rerffCellNear = true := by decide +kernel

/-- `mathri_rerff_cr` with FMA. -/
def certified : CertifiedCR :=
  ⟨crFn true Data.T "mathri_rerff_cr", "Mathri.Special.Rerf.F32.CR.Gen.certified",
    crFn_spec Mathri.Erf.F32.CR.Estrin.Gen.ok Mathri.TMD.rerff_cell near _⟩

/-- `mathri_rerff_cr` without FMA. -/
def noFma : CertifiedCR :=
  ⟨crFn false Data.T "mathri_rerff_cr", "Mathri.Special.Rerf.F32.CR.Gen.noFma",
    crFn_spec Mathri.Erf.F32.CR.Estrin.NoFma.ok Mathri.TMD.rerff_cell nearN _⟩

end Mathri.Special.Rerf.F32.CR.Gen
