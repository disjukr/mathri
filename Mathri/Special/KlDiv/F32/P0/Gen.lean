/-
`mathri_kl_divf_p0` (docs/kl_div.md): the faithful binary32 `x·log(x/y) - x + y`, with FMA (`certified`) and without
(`noFma`), one rounding of a binary64 value around the binary64 `log` within `2^20` ulp. No axiom.
-/
module

public import Mathri.Special.RelEntr.F32.Spec

@[expose] public section

namespace Mathri.Special.KlDiv.F32.P0.Gen

open Mathri.Special.RelEntr Mathri.Special.RelEntr.F32

/-- `mathri_kl_divf_p0` with FMA. -/
def certified : Certified32 true :=
  ⟨reFn true true "kl_divf" "" hot "mathri_kl_divf_p0", 0,
    "Mathri.Special.KlDiv.F32.P0.Gen.certified", reFn_spec _ _ _ _ hot_isLog _⟩

/-- `mathri_kl_divf_p0` without FMA. -/
def noFma : Certified32 true :=
  ⟨reFn true false "kl_divf" "_nofma" hotN "mathri_kl_divf_p0", 0,
    "Mathri.Special.KlDiv.F32.P0.Gen.noFma", reFn_spec _ _ _ _ hotN_isLog _⟩

end Mathri.Special.KlDiv.F32.P0.Gen
