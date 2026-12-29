/-
`mathri_lambertw0_p0` (docs/lambertw0.md): `W₀(x)` in binary64 within an ulp, with no axiom; `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Lambertw0.F64.P0.Spec
public import Mathri.Special.Lambertw0.F64.Cert.T0
public import Mathri.Special.Lambertw0.F64.Cert.Series
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.Lambertw0.F64.P0.Gen

open Mathri.Special.Lambertw0.F64

/-- The tables: the rows of `lambertw0`, those of `log2`, and the series of `lambertw0`. -/
def tabs : Tabs := ⟨Data.T0, Mathri.Log2.F64.Data.W, Data.qs⟩

theorem tabs_ok : TabsOK tabs where
  rows := Cert.T0.ok
  ser := ⟨_, _, _, Cert.Series.ok⟩
  log := ⟨_, _, _, _, _, _, _, _, _, _, _, Mathri.Log2.F64.Inst.inst⟩

/-- Within one ulp. -/
def p0 : CertifiedLambertw0 where
  fn := w0Fn true tabs "mathri_lambertw0_p0"
  p := 0
  theorem_ := "Mathri.Special.Lambertw0.F64.P0.Gen.p0"
  sound := w0Fn_spec true tabs_ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedLambertw0 where
  fn := w0Fn false tabs "mathri_lambertw0_p0"
  p := 0
  theorem_ := "Mathri.Special.Lambertw0.F64.P0.Gen.p0NoFma"
  sound := w0Fn_spec false tabs_ok _

end Mathri.Special.Lambertw0.F64.P0.Gen
