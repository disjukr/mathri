/-
`mathri_digammaf_p0` (docs/digamma.md): `ψ(x)` in binary32 within an ulp at every finite `x` but the poles, with no
axiom; `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Digamma.F32.P0.Spec
public import Mathri.Special.Digamma.F64.P0A.Gen

@[expose] public section

namespace Mathri.Special.Digamma.F32.P0.Gen

open Mathri.Special.Digamma.F64.P0A.Gen (tabs tabs_ok)

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := dgfFn true tabs "mathri_digammaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Digamma.F32.P0.Gen.p0"
  sound := dgfFn_spec true tabs_ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := dgfFn false tabs "mathri_digammaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Digamma.F32.P0.Gen.p0NoFma"
  sound := dgfFn_spec false tabs_ok _

end Mathri.Special.Digamma.F32.P0.Gen
