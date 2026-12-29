/-
`mathri_comp_ellint_3f_p0` (docs/comp_ellint_3.md): the complete elliptic integral of the third kind in binary32 within one ulp, with
no axiom. The program uses no FMA, so it is the same with and without.
-/
module

public import Mathri.Special.CompEllint3.F32.Spec

@[expose] public section

namespace Mathri.Special.CompEllint3.F32.P0.Gen

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := pi3Fn "mathri_comp_ellint_3f_p0"
  p := 0
  theorem_ := "Mathri.Special.CompEllint3.F32.P0.Gen.p0"
  sound := by
    refine Eq.mp (congrArg (Spec32 · 0) ?_) pi3F_spec
    funext k n
    exact (pi3Fn_run _ k n).symm

end Mathri.Special.CompEllint3.F32.P0.Gen
