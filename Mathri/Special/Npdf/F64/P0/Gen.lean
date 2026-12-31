/-
`mathri_npdf_p0` (`Mathri.Special.Npdf.p0_spec`): faithful, with no axiom, with FMA (`p0`) or without (`p0NoFma`).
-/
module

public import Mathri.Special.Npdf.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Npdf.F64.P0.Gen

open Mathri.Special.Npdf Mathri.Special.Ndtr Mathri.Special.Expx2

/-- `mathri_npdf_p0`. -/
def p0 : Certified64 where
  fn := ⟨"mathri_npdf_p0", shellCIR true wTinySq wHi64 wSub wC64 0#64 (expDDIR true)⟩
  p := 0
  theorem_ := "Mathri.Special.Npdf.F64.P0.Gen.p0"
  sound := p0_spec _ _

/-- `mathri_npdf_p0` without FMA. -/
def p0NoFma : Certified64 where
  fn := ⟨"mathri_npdf_p0", shellCIR false wTinySq wHi64 wSub wC64 0#64 (expDDIR false)⟩
  p := 0
  theorem_ := "Mathri.Special.Npdf.F64.P0.Gen.p0NoFma"
  sound := p0_spec _ _

end Mathri.Special.Npdf.F64.P0.Gen
