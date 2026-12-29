/-
`mathri_lambertwm1_p0` (docs/lambertwm1.md): `W₋₁(x)` in binary64 within an ulp, with no axiom; `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Lambertwm1.F64.P0.Spec
public import Mathri.Special.Lambertw0.F64.Cert.T1
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.Lambertwm1.F64.P0.Gen

open Mathri.Special.Lambertw0.F64

/-- The tables: the rows of `lambertwm1`, those of `log2`, and the series of `lambertw0`. -/
def tabs : Tabs := ⟨Data.T1, Mathri.Log2.F64.Data.W, Data.qs⟩

theorem tabs_ok : TabsOK tabs where
  rows := Cert.T1.ok
  log := ⟨_, _, _, _, _, _, _, _, _, _, _, Mathri.Log2.F64.Inst.inst⟩

/-- Within one ulp. -/
def p0 : CertifiedLambertwm1 where
  fn := wm1Fn true tabs "mathri_lambertwm1_p0"
  p := 0
  theorem_ := "Mathri.Special.Lambertwm1.F64.P0.Gen.p0"
  sound := wm1Fn_spec true tabs_ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedLambertwm1 where
  fn := wm1Fn false tabs "mathri_lambertwm1_p0"
  p := 0
  theorem_ := "Mathri.Special.Lambertwm1.F64.P0.Gen.p0NoFma"
  sound := wm1Fn_spec false tabs_ok _

end Mathri.Special.Lambertwm1.F64.P0.Gen
