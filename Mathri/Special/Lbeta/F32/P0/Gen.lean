/-
`mathri_lbetaf_p0` (docs/lbeta.md): `log B(a, b)` in binary32 within an ulp or `2^-51`, with no axiom: a program in binary64,
rounded; `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Lbeta.F32.P0.Spec
public import Mathri.Special.Beta.F64.Cert
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Special.Lbeta.F32.P0.Gen

open Mathri.Special.Lbeta

/-- Within one ulp or `2^-51`. -/
def p0 : Certified32 where
  fn := lbfFn "lbeta_f64" (lb32Fn true Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T) "mathri_lbetaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F32.P0.Gen.p0"
  sound := lbfFn_spec _ (lb32Fn_near true Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok) _

/-- The same without FMA. -/
def p0NoFma : Certified32 where
  fn := lbfFn "lbeta_f64_nf" (lb32Fn false Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T) "mathri_lbetaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F32.P0.Gen.p0NoFma"
  sound := lbfFn_spec _ (lb32Fn_near false Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok) _

end Mathri.Special.Lbeta.F32.P0.Gen
