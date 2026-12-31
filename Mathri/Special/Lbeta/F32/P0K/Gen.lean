/-
`mathri_lbetaf_p0k` (docs/lbeta.md): `log B(a, b)` in binary32 within `1 + κ` ulp, and within an ulp or `2^-51` (`p0_strong`), with no axiom: a program in binary64,
rounded; `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Lbeta.F32.P0K.Spec
public import Mathri.Special.Beta.F64.Cert
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Special.Lbeta.F32.P0K.Gen

open Mathri.Special.Lbeta

/-- Within `1 + κ` ulp. -/
def p0 : Certified32 where
  fn := lbfFn "lbeta_f64" (lb32Fn true Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T) "mathri_lbetaf_p0k"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F32.P0K.Gen.p0"
  sound := (lbfFn_spec _ (lb32Fn_near true Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok) _).spec

/-- The same without FMA. -/
def p0NoFma : Certified32 where
  fn := lbfFn "lbeta_f64_nf" (lb32Fn false Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T) "mathri_lbetaf_p0k"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F32.P0K.Gen.p0NoFma"
  sound := (lbfFn_spec _ (lb32Fn_near false Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok) _).spec

/-- Within one ulp or `2^-51`. -/
theorem p0_strong : Strong32 p0.fn.run 0 := lbfFn_spec _ (lb32Fn_near true Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok) _

theorem p0NoFma_strong : Strong32 p0NoFma.fn.run 0 := lbfFn_spec _ (lb32Fn_near false Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok) _

end Mathri.Special.Lbeta.F32.P0K.Gen
