/-
`mathri_expx2_p0` (`Mathri.Special.Expx2.p0_spec`): faithful, with no axiom, with FMA (`p0`) or without (`p0NoFma`).
-/
module

public import Mathri.Special.Expx2.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Expx2.F64.P0.Gen

open Mathri.Special.Expx2 Mathri.Special.Ndtr

/-- `mathri_expx2_p0`. -/
def p0 : Certified64 where
  fn := ⟨"mathri_expx2_p0", shellCIR true wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 (sqCIR true)⟩
  p := 0
  theorem_ := "Mathri.Special.Expx2.F64.P0.Gen.p0"
  sound := p0_spec _ _

/-- `mathri_expx2_p0` without FMA. -/
def p0NoFma : Certified64 where
  fn := ⟨"mathri_expx2_p0", shellCIR false wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 (sqCIR false)⟩
  p := 0
  theorem_ := "Mathri.Special.Expx2.F64.P0.Gen.p0NoFma"
  sound := p0_spec _ _

end Mathri.Special.Expx2.F64.P0.Gen
