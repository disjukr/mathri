/-
`mathri_ellint_1_p0` (docs/ellint64.md): the incomplete elliptic integral of the first kind in binary64 within one ulp, with no
axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Ellint1.F64.Fn
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.Ellint1.F64.P0.Gen

theorem sound (b : Bool) (name : String) : Spec64 (ell1Fn b Mathri.Log2.F64.Data.W name).run 0 := by
  rw [show (ell1Fn b Mathri.Log2.F64.Data.W name).run = ell1F b Mathri.Log2.F64.Data.W from
    funext fun k => funext fun x => ell1Fn_run b _ name k x]
  exact ell1F_spec b Mathri.Log2.F64.Inst.inst

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := ell1Fn true Mathri.Log2.F64.Data.W "mathri_ellint_1_p0"
  p := 0
  theorem_ := "Mathri.Special.Ellint1.F64.P0.Gen.p0"
  sound := sound true _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := ell1Fn false Mathri.Log2.F64.Data.W "mathri_ellint_1_p0"
  p := 0
  theorem_ := "Mathri.Special.Ellint1.F64.P0.Gen.p0NoFma"
  sound := sound false _

end Mathri.Special.Ellint1.F64.P0.Gen
