/-
`mathri_cotpi_p0` (docs/cotpi.md): `cot(πx)` in binary64 within one ulp, with no axiom: `p0` with FMA and
`p0NoFma` without, on the rows and the kernels of the binary64 `tanpi`.
-/
module

public import Mathri.Special.Cotpi.F64.Fn
public import Mathri.Pi.F64.RowsData
import Mathri.Tan.F64.TableRot
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Special.Cotpi.F64.P0.Gen

open Mathri.Sin.F64.TableData Mathri.Pi.F64.RowsData

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := cFn true T.ws W "mathri_cotpi_p0" "cotpi_p0_slow"
  p := 0
  theorem_ := "Mathri.Special.Cotpi.F64.P0.Gen.p0"
  sound := cFn_spec true T_ok Mathri.Sin.d1TabCR_ok Mathri.Tan.T_rot rows_ok _ _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := cFn false T.ws W "mathri_cotpi_p0" "cotpi_p0_nf_slow"
  p := 0
  theorem_ := "Mathri.Special.Cotpi.F64.P0.Gen.p0NoFma"
  sound := cFn_spec false T_ok Mathri.Sin.d1TabCR_ok Mathri.Tan.T_rot rows_ok _ _

end Mathri.Special.Cotpi.F64.P0.Gen
