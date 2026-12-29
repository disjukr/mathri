/-
`mathri_fresnel_s_p0` and `mathri_fresnel_c_p0` (docs/fresnel.md): the Fresnel integrals in binary64 within an ulp, with
no axiom, `s` and `c` with FMA, `sNoFma` and `cNoFma` without.
-/
module

public import Mathri.Special.Fresnel.F64.P0.Spec
public import Mathri.Special.Fresnel.F64.Data
public import Mathri.Special.Fresnel.F64.Cert

@[expose] public section

namespace Mathri.Special.Fresnel.F64.P0.Gen

/-- `S` within one ulp. -/
def s : CertifiedFresnel64 false where
  fn := frFn true false Data.TS "mathri_fresnel_s_p0"
  p := 0
  theorem_ := "Mathri.Special.Fresnel.F64.P0.Gen.s"
  sound := frFn_spec true false (tabs_of Cert.rows_ok).1 _

/-- `S` within one ulp, without FMA. -/
def sNoFma : CertifiedFresnel64 false where
  fn := frFn false false Data.TS "mathri_fresnel_s_p0"
  p := 0
  theorem_ := "Mathri.Special.Fresnel.F64.P0.Gen.sNoFma"
  sound := frFn_spec false false (tabs_of Cert.rows_ok).1 _

/-- `C` within one ulp. -/
def c : CertifiedFresnel64 true where
  fn := frFn true true Data.TC "mathri_fresnel_c_p0"
  p := 0
  theorem_ := "Mathri.Special.Fresnel.F64.P0.Gen.c"
  sound := frFn_spec true true (tabs_of Cert.rows_ok).2 _

/-- `C` within one ulp, without FMA. -/
def cNoFma : CertifiedFresnel64 true where
  fn := frFn false true Data.TC "mathri_fresnel_c_p0"
  p := 0
  theorem_ := "Mathri.Special.Fresnel.F64.P0.Gen.cNoFma"
  sound := frFn_spec false true (tabs_of Cert.rows_ok).2 _

end Mathri.Special.Fresnel.F64.P0.Gen
