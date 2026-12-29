/-
The faithful binary64 `asind`, `acosd` and `atand`, `mathri_{asin,acos,atan}d_p0`, with FMA and without, with no axiom.
-/
module

public import Mathri.Special.ArcDeg.F64.Shell
public import Mathri.Special.ArcDeg.F64.Spec
public import Mathri.Special.ArcDeg.F64.ShellSpec

@[expose] public section

namespace Mathri.Special.ArcDeg.F64.P0.Inst

def asind_p0 : CertifiedArcDeg64 where
  which := .sin
  fn := ⟨"mathri_asind_p0", asindIR true "asind_poly"⟩
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F64.P0.Inst.asind_p0"
  sound := (asindIR_run true "asind_poly" _).symm ▸ asindF_spec true

def asind_p0NoFma : CertifiedArcDeg64 where
  which := .sin
  fn := ⟨"mathri_asind_p0", asindIR false "asind_poly_nf"⟩
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F64.P0.Inst.asind_p0NoFma"
  sound := (asindIR_run false "asind_poly_nf" _).symm ▸ asindF_spec false

def acosd_p0 : CertifiedArcDeg64 where
  which := .cos
  fn := ⟨"mathri_acosd_p0", acosdIR true "asind_poly"⟩
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F64.P0.Inst.acosd_p0"
  sound := (acosdIR_run true "asind_poly" _).symm ▸ acosdF_spec true

def acosd_p0NoFma : CertifiedArcDeg64 where
  which := .cos
  fn := ⟨"mathri_acosd_p0", acosdIR false "asind_poly_nf"⟩
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F64.P0.Inst.acosd_p0NoFma"
  sound := (acosdIR_run false "asind_poly_nf" _).symm ▸ acosdF_spec false

def atand_p0 : CertifiedArcDeg64 where
  which := .tan
  fn := ⟨"mathri_atand_p0", atandIR true⟩
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F64.P0.Inst.atand_p0"
  sound := (atandIR_run true _).symm ▸ atandF_spec true

def atand_p0NoFma : CertifiedArcDeg64 where
  which := .tan
  fn := ⟨"mathri_atand_p0", atandIR false⟩
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F64.P0.Inst.atand_p0NoFma"
  sound := (atandIR_run false _).symm ▸ atandF_spec false

end Mathri.Special.ArcDeg.F64.P0.Inst
