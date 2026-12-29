/-
`mathri_lbeta_p0` (docs/lbeta.md): `log B(a, b)` in binary64 within an ulp or `2^-53`, with no axiom; `p0` with FMA and `p0NoFma`
without.
-/
module

public import Mathri.Special.Lbeta.F64.P0.Spec
public import Mathri.Special.Beta.F64.Cert
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Special.Lbeta.F64.P0.Gen

open Mathri.Special.Lbeta.F64

/-- Within one ulp or `2^-53`. -/
def p0 : Certified64 where
  fn := lbetaFn true Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T "mathri_lbeta_p0"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F64.P0.Gen.p0"
  sound := lbetaFn_spec true Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _

/-- The same without FMA. -/
def p0NoFma : Certified64 where
  fn := lbetaFn false Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T "mathri_lbeta_p0"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F64.P0.Gen.p0NoFma"
  sound := lbetaFn_spec false Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _

end Mathri.Special.Lbeta.F64.P0.Gen
