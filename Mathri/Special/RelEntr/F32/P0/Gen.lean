/-
`mathri_rel_entrf_p0` (docs/rel_entr.md): the faithful binary32 `x·log(x/y)`, with FMA (`certified`) and without
(`noFma`), one rounding of a binary64 value around the binary64 `log` within `2^20` ulp. No axiom.
-/
module

public import Mathri.Special.RelEntr.F32.Spec

@[expose] public section

namespace Mathri.Special.RelEntr.F32.P0.Gen

open Mathri.Special.RelEntr Mathri.Special.RelEntr.F32

/-- `mathri_rel_entrf_p0` with FMA. -/
def certified : Certified32 false :=
  ⟨reFn false true "rel_entrf" "" hot "mathri_rel_entrf_p0", 0,
    "Mathri.Special.RelEntr.F32.P0.Gen.certified", reFn_spec _ _ _ _ hot_isLog _⟩

/-- `mathri_rel_entrf_p0` without FMA. -/
def noFma : Certified32 false :=
  ⟨reFn false false "rel_entrf" "_nofma" hotN "mathri_rel_entrf_p0", 0,
    "Mathri.Special.RelEntr.F32.P0.Gen.noFma", reFn_spec _ _ _ _ hotN_isLog _⟩

end Mathri.Special.RelEntr.F32.P0.Gen
