/-
`mathri_sincpif_p0`: the binary32 `sin(πx)/(πx)` within an ulp, from the body of the binary64
`mathri_sinpi_p0` (`spfFn`), with no axiom: that with FMA (`certified`), and the FMA-free one
(`noFma`).
-/
module

public import Mathri.Special.Sincpi.F32.Fn
public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.RowInst
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Special.Sincpi.F32.P0.Gen

open Mathri.Sin Mathri.Pi Mathri.NoFma Mathri.Sin.F64.TableData

/-- The program of the FMA ladder, on the body of `mathri_sinpi_p0`. -/
def certified : CertifiedSincpi32 where
  fn := spfFn "mathri_sincpif_p0" "sinpi_frame" (ppFn T.ws .sin "mathri_sinpi_p0")
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Gen.certified"
  sound := spfFn_spec (ppFn_spec Pi.F64.Inst.ker_ok Pi.F64.Inst.d1_ok .sin _) (by norm_num) _ _

/-- The program of the FMA-free ladder, and of the directed modes. -/
def noFma : CertifiedSincpi32 where
  fn := spfFn "mathri_sincpif_p0" "sinpi_nf_frame" (ppnSinFn T.ws "mathri_sinpi_p0")
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Gen.noFma"
  sound := spfFn_spec (ppnSinFn_spec (nfKer_ok T_ok) _) (by norm_num) _ _

end Mathri.Special.Sincpi.F32.P0.Gen
