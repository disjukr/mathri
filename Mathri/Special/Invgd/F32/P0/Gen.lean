/-
`mathri_invgdf_p0`: faithful, with no axiom, with FMA (`certified`) or without (`noFma`).
-/
module

public import Mathri.Special.Invgd.F32.P0.Spec

@[expose] public section

namespace Mathri.Special.Invgd.F32.P0.Gen

/-- `mathri_invgdf_p0`. -/
def certified : Certified32 where
  fn := ⟨"mathri_invgdf_p0", ir true⟩
  p := 0
  theorem_ := "Mathri.Special.Invgd.F32.P0.Gen.certified"
  sound := p0_spec _ _

/-- `mathri_invgdf_p0` without FMA. -/
def noFma : Certified32 where
  fn := ⟨"mathri_invgdf_p0", ir false⟩
  p := 0
  theorem_ := "Mathri.Special.Invgd.F32.P0.Gen.noFma"
  sound := p0_spec _ _

end Mathri.Special.Invgd.F32.P0.Gen
