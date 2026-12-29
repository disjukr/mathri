/-
`mathri_j0f_p0`, `mathri_j1f_p0`, `mathri_y0f_p0` and `mathri_y1f_p0` (docs/besselj.md): `J_n(x)` and `Y_n(x)` in binary32 within
one ulp, with no axiom.
-/
module

public import Mathri.Special.BesselJ.F32.Good

@[expose] public section

namespace Mathri.Special.BesselJ.F32.P0.Inst

/-- `j0f`, within one ulp. -/
def j0f_p0 : CertifiedJf 0 where
  fn := jFn true 0 Data.J0 "mathri_j0f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.j0f_p0"
  sound := j_spec true (by norm_num) good_j0 (by decide +kernel) (by decide +kernel) _

/-- `j0f` without FMA, within one ulp. -/
def j0f_p0NoFma : CertifiedJf 0 where
  fn := jFn false 0 Data.J0 "mathri_j0f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.j0f_p0NoFma"
  sound := j_spec false (by norm_num) good_j0 (by decide +kernel) (by decide +kernel) _

/-- `j1f`, within one ulp. -/
def j1f_p0 : CertifiedJf 1 where
  fn := jFn true 1 Data.J1 "mathri_j1f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.j1f_p0"
  sound := j_spec true (by norm_num) good_j1 (by decide +kernel) (by decide +kernel) _

/-- `j1f` without FMA, within one ulp. -/
def j1f_p0NoFma : CertifiedJf 1 where
  fn := jFn false 1 Data.J1 "mathri_j1f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.j1f_p0NoFma"
  sound := j_spec false (by norm_num) good_j1 (by decide +kernel) (by decide +kernel) _

/-- `y0f`, within one ulp. -/
def y0f_p0 : CertifiedYf 0 where
  fn := yFn true 0 Data.Y0 "mathri_y0f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.y0f_p0"
  sound := y_spec true (by norm_num) good_y0 _

/-- `y0f` without FMA, within one ulp. -/
def y0f_p0NoFma : CertifiedYf 0 where
  fn := yFn false 0 Data.Y0 "mathri_y0f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.y0f_p0NoFma"
  sound := y_spec false (by norm_num) good_y0 _

/-- `y1f`, within one ulp. -/
def y1f_p0 : CertifiedYf 1 where
  fn := yFn true 1 Data.Y1 "mathri_y1f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.y1f_p0"
  sound := y_spec true (by norm_num) good_y1 _

/-- `y1f` without FMA, within one ulp. -/
def y1f_p0NoFma : CertifiedYf 1 where
  fn := yFn false 1 Data.Y1 "mathri_y1f_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselJ.F32.P0.Inst.y1f_p0NoFma"
  sound := y_spec false (by norm_num) good_y1 _

end Mathri.Special.BesselJ.F32.P0.Inst
