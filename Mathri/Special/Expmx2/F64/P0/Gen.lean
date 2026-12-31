/-
`mathri_expmx2_p0` (`Mathri.Special.Expmx2.p0_spec`): faithful, with no axiom, with FMA (`p0`) or without (`p0NoFma`).
-/
module

public import Mathri.Special.Expmx2.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Expmx2.F64.P0.Gen

open Mathri.Special.Expmx2 Mathri.Special.Ndtr Mathri.Special.Expx2

/-- `mathri_expmx2_p0`. -/
def p0 : Certified64 where
  fn := ⟨"mathri_expmx2_p0", shellCIR true wTinySq wHi64 wSub 0x3ff0000000000000 0#64 (nsqDDIR true)⟩
  p := 0
  theorem_ := "Mathri.Special.Expmx2.F64.P0.Gen.p0"
  sound := p0_spec _ _

/-- `mathri_expmx2_p0` without FMA. -/
def p0NoFma : Certified64 where
  fn := ⟨"mathri_expmx2_p0", shellCIR false wTinySq wHi64 wSub 0x3ff0000000000000 0#64 (nsqDDIR false)⟩
  p := 0
  theorem_ := "Mathri.Special.Expmx2.F64.P0.Gen.p0NoFma"
  sound := p0_spec _ _

end Mathri.Special.Expmx2.F64.P0.Gen
