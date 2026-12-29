/-
`mathri_dilog_p0` (docs/dilog.md): the real dilogarithm in binary64 within an ulp, with no axiom, `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Dilog.F64.P0.Spec
public import Mathri.Special.Dilog.F64.Data
public import Mathri.Log2.F64.Inst
import Mathri.Special.Dilog.F64.Cert
import Mathri.Special.Dilog.F64.Zero

@[expose] public section

namespace Mathri.Special.Dilog.F64.P0.Gen

theorem tabs_ok : TabsOK Data.T Mathri.Log2.F64.Data.W where
  rows := Cert.rows_ok
  zero b _ fx er l1 l2 hV := zero_cell b fx er l1 l2 hV
  log := ⟨_, _, _, _, _, _, _, _, _, _, _, Mathri.Log2.F64.Inst.inst⟩

/-- Within one ulp. -/
def p0 : CertifiedDilog where
  fn := dlFn true Data.T Mathri.Log2.F64.Data.W "mathri_dilog_p0"
  p := 0
  theorem_ := "Mathri.Special.Dilog.F64.P0.Gen.p0"
  sound := dlFn_spec true tabs_ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedDilog where
  fn := dlFn false Data.T Mathri.Log2.F64.Data.W "mathri_dilog_p0"
  p := 0
  theorem_ := "Mathri.Special.Dilog.F64.P0.Gen.p0NoFma"
  sound := dlFn_spec false tabs_ok _

end Mathri.Special.Dilog.F64.P0.Gen
