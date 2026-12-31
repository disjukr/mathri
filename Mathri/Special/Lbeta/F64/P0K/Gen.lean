/-
`mathri_lbeta_p0k` (docs/lbeta.md): `log B(a, b)` in binary64 within `1 + κ` ulp, and within an ulp or `2^-53` (`p0_strong`), with no axiom; `p0` with FMA and `p0NoFma`
without.
-/
module

public import Mathri.Special.Lbeta.F64.P0K.Spec
public import Mathri.Special.Beta.F64.Cert
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Special.Lbeta.F64.P0K.Gen

open Mathri.Special.Lbeta.F64

/-- Within `1 + κ` ulp. -/
def p0 : Certified64 where
  fn := lbetaFn true Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T "mathri_lbeta_p0k"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F64.P0K.Gen.p0"
  sound := (lbetaFn_spec true Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _).spec

/-- The same without FMA. -/
def p0NoFma : Certified64 where
  fn := lbetaFn false Beta.F64.Data.T Mathri.Pow.F64.CR.DdData.T "mathri_lbeta_p0k"
  p := 0
  theorem_ := "Mathri.Special.Lbeta.F64.P0K.Gen.p0NoFma"
  sound := (lbetaFn_spec false Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _).spec

/-- Within one ulp or `2^-53`. -/
theorem p0_strong : Strong64 p0.fn.run 0 := lbetaFn_spec true Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _

theorem p0NoFma_strong : Strong64 p0NoFma.fn.run 0 := lbetaFn_spec false Beta.F64.Cert.rows_ok Mathri.Pow.F64.CR.DdData.ok _

end Mathri.Special.Lbeta.F64.P0K.Gen
