/-
`mathri_ellint_2_p0` (docs/ellint64.md): the incomplete elliptic integral of the second kind in binary64 within one ulp, with no
axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Ellint2.F64.Fn

@[expose] public section

namespace Mathri.Special.Ellint2.F64.P0.Gen

theorem sound (b : Bool) (name : String) : Spec64 (ell2Fn b name).run 0 := by
  rw [show (ell2Fn b name).run = ell2F b from funext fun k => funext fun x => ell2Fn_run b name k x]
  exact ell2F_spec b

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := ell2Fn true "mathri_ellint_2_p0"
  p := 0
  theorem_ := "Mathri.Special.Ellint2.F64.P0.Gen.p0"
  sound := sound true _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := ell2Fn false "mathri_ellint_2_p0"
  p := 0
  theorem_ := "Mathri.Special.Ellint2.F64.P0.Gen.p0NoFma"
  sound := sound false _

end Mathri.Special.Ellint2.F64.P0.Gen
