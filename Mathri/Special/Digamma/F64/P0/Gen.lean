/-
`mathri_digamma_p0` (docs/digamma.md): `ψ(x)` in binary64 with no axiom, `p0` with FMA and `p0NoFma` without: within an
ulp for `x > 0`, and within an ulp or `2^-53`, the larger, for `x < 0`.
-/
module

public import Mathri.Special.Digamma.F64.P0.Spec
public import Mathri.Special.Digamma.F64.Cert
public import Mathri.Special.Digamma.F64.Zero
public import Mathri.Log2.F64.Inst
public import Mathri.Sin.F64.TableData
public import Mathri.Pi.F64.RowsData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot

@[expose] public section

namespace Mathri.Special.Digamma.F64.P0.Gen

/-- The tables: the rows of `digamma`, and those of `sinpi`, `tanpi` and `log2`. -/
def tabs : Tabs := ⟨Data.T, Mathri.Sin.F64.TableData.T.ws, Mathri.Pi.F64.RowsData.W, Mathri.Log2.F64.Data.W⟩

theorem tabs_ok : TabsOK tabs where
  rows := Cert.rows_ok
  zero b _ fx h1 h2 hb := zero_cell b fx h1 h2 hb
  cot := ⟨_, _, rfl, Mathri.Sin.F64.TableData.T_ok, Mathri.Sin.d1TabCR_ok, Mathri.Tan.T_rot,
    Mathri.Pi.F64.RowsData.rows_ok⟩
  log := ⟨_, _, _, _, _, _, _, _, _, _, _, Mathri.Log2.F64.Inst.inst⟩

/-- Within one ulp for `x > 0`. -/
def p0 : Certified64 where
  fn := dgFn true tabs "mathri_digamma_p0"
  p := 0
  theorem_ := "Mathri.Special.Digamma.F64.P0.Gen.p0"
  sound := dgFn_spec true tabs_ok _

/-- Within one ulp for `x > 0`, without FMA. -/
def p0NoFma : Certified64 where
  fn := dgFn false tabs "mathri_digamma_p0"
  p := 0
  theorem_ := "Mathri.Special.Digamma.F64.P0.Gen.p0NoFma"
  sound := dgFn_spec false tabs_ok _

end Mathri.Special.Digamma.F64.P0.Gen
