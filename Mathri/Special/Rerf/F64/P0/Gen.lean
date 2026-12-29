/-
`mathri_rerf_p0` (docs/rerf.md): the faithful binary64 `1/erf` on the rows of `mathri_erf_cr`'s first stage
(`Mathri.Special.Rerf.F64.rerfFn`), with FMA (`certified`) and without (`noFma`). No axiom.
-/
module

public import Mathri.Special.Rerf.F64.Spec
public import Mathri.Erf.F64.Row.Cert

@[expose] public section

namespace Mathri.Special.Rerf.F64.P0.Gen

open Mathri.Special.Rerf Mathri.Special.Rerf.F64

/-- `mathri_rerf_p0` with FMA. -/
def certified : Certified64 :=
  ⟨rerfFn true Mathri.Erf.F64.Row.Data.T "mathri_rerf_p0", 0, "Mathri.Special.Rerf.F64.P0.Gen.certified",
    rerfFn_spec true Mathri.Erf.F64.Row.Cert.ok _⟩

/-- `mathri_rerf_p0` without FMA. -/
def noFma : Certified64 :=
  ⟨rerfFn false Mathri.Erf.F64.Row.Data.T "mathri_rerf_p0", 0, "Mathri.Special.Rerf.F64.P0.Gen.noFma",
    rerfFn_spec false Mathri.Erf.F64.Row.Cert.ok _⟩

end Mathri.Special.Rerf.F64.P0.Gen
