/-
`mathri_kl_div_p0` (docs/kl_div.md): the faithful binary64 `x·log(x/y) - x + y`, with FMA (`certified`) and without
(`noFma`), on the logarithm of the binary64 `log2_cr`. No axiom.
-/
module

public import Mathri.Special.RelEntr.F64.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.KlDiv.F64.P0.Gen

open Mathri.Special.RelEntr Mathri.Special.RelEntr.F64

/-- `mathri_kl_div_p0` with FMA. -/
def certified : Certified64 true :=
  ⟨reFn true true "kl_div" Mathri.Log2.F64.Data.W "mathri_kl_div_p0", 0,
    "Mathri.Special.KlDiv.F64.P0.Gen.certified", reFn_spec _ _ _ Mathri.Log2.F64.Inst.inst _⟩

/-- `mathri_kl_div_p0` without FMA. -/
def noFma : Certified64 true :=
  ⟨reFn true false "kl_div_nofma" Mathri.Log2.F64.Data.W "mathri_kl_div_p0", 0,
    "Mathri.Special.KlDiv.F64.P0.Gen.noFma", reFn_spec _ _ _ Mathri.Log2.F64.Inst.inst _⟩

end Mathri.Special.KlDiv.F64.P0.Gen
