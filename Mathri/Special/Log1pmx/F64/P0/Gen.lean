/-
`mathri_log1pmx_p0` (docs/log1pmx.md): `log(1 + x) - x` in binary64 within one ulp, with no axiom: `p0` with FMA
and `p0NoFma` without.
-/
module

public import Mathri.Special.Log1pmx.F64.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.Log1pmx.F64.P0.Gen

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := lFn true Mathri.Log2.F64.Data.W "mathri_log1pmx_p0"
  p := 0
  theorem_ := "Mathri.Special.Log1pmx.F64.P0.Gen.p0"
  sound := lFn_spec true Mathri.Log2.F64.Inst.inst _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := lFn false Mathri.Log2.F64.Data.W "mathri_log1pmx_p0"
  p := 0
  theorem_ := "Mathri.Special.Log1pmx.F64.P0.Gen.p0NoFma"
  sound := lFn_spec false Mathri.Log2.F64.Inst.inst _

end Mathri.Special.Log1pmx.F64.P0.Gen
