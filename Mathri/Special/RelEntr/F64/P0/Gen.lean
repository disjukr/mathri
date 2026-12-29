/-
`mathri_rel_entr_p0` (docs/rel_entr.md): the faithful binary64 `x·log(x/y)`, with FMA (`certified`) and without
(`noFma`), on the logarithm of the binary64 `log2_cr`. No axiom.
-/
module

public import Mathri.Special.RelEntr.F64.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.RelEntr.F64.P0.Gen

open Mathri.Special.RelEntr Mathri.Special.RelEntr.F64

/-- `mathri_rel_entr_p0` with FMA. -/
def certified : Certified64 false :=
  ⟨reFn false true "rel_entr" Mathri.Log2.F64.Data.W "mathri_rel_entr_p0", 0,
    "Mathri.Special.RelEntr.F64.P0.Gen.certified", reFn_spec _ _ _ Mathri.Log2.F64.Inst.inst _⟩

/-- `mathri_rel_entr_p0` without FMA. -/
def noFma : Certified64 false :=
  ⟨reFn false false "rel_entr_nofma" Mathri.Log2.F64.Data.W "mathri_rel_entr_p0", 0,
    "Mathri.Special.RelEntr.F64.P0.Gen.noFma", reFn_spec _ _ _ Mathri.Log2.F64.Inst.inst _⟩

end Mathri.Special.RelEntr.F64.P0.Gen
