/-
`mathri_comp_ellint_3_p0` (docs/comp_ellint_3_64.md): the complete elliptic integral of the third kind in binary64 within one ulp, with
no axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.CompEllint3.F64.Fn
import Mathri.Special.CompEllint3.F64.Spec

@[expose] public section

namespace Mathri.Special.CompEllint3.F64.P0.Gen

theorem sound (b : Bool) (name : String) : Spec64 (pi3Fn b name).run 0 := by
  rw [show (pi3Fn b name).run = pi3F b from funext fun k => funext fun n => pi3Fn_run b name k n]
  exact pi3F_spec b

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := pi3Fn true "mathri_comp_ellint_3_p0"
  p := 0
  theorem_ := "Mathri.Special.CompEllint3.F64.P0.Gen.p0"
  sound := sound true _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := pi3Fn false "mathri_comp_ellint_3_p0"
  p := 0
  theorem_ := "Mathri.Special.CompEllint3.F64.P0.Gen.p0NoFma"
  sound := sound false _

end Mathri.Special.CompEllint3.F64.P0.Gen
