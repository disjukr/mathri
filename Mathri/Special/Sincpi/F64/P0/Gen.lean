/-
`mathri_sincpi_p0`: the binary64 `sin(πx)/(πx)` within an ulp on every input, with no axiom: `certifiedFma`
with FMA, `certified` without. The binary32 programs that serve both kinds of targets call `certified`.
-/
module

public import Mathri.Special.Sincpi.F64.Fn

@[expose] public section

namespace Mathri.Special.Sincpi.F64.P0.Gen

open Mathri.F64

set_option linter.concreteInstances false

/-- The program of either build. -/
def gen [FmaChoice] (thm : String) : CertifiedSincpi64 where
  fn := pdFn "mathri_sincpi_p0"
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F64.P0.Gen." ++ thm
  sound := pdFn_spec _

/-- The FMA-free program. -/
def certified : CertifiedSincpi64 := @gen .no "certified"

/-- The program with FMA. -/
def certifiedFma : CertifiedSincpi64 := @gen .yes "certifiedFma"

end Mathri.Special.Sincpi.F64.P0.Gen
