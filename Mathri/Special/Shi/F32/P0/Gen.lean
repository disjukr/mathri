/-
`mathri_shif_p0` (docs/shif.md): the hyperbolic sine integral within an ulp in round-to-nearest, with no
axiom, with FMA (`p0`) or without (`p0NoFma`).
-/
module

public import Mathri.Special.Shi.F32.P0.Spec
public import Mathri.Special.Shi.Promise

@[expose] public section

namespace Mathri.Special.Shi.F32.P0.Gen

/-- `mathri_shif_p0`. -/
def p0 : CertifiedShif where
  fn := shellFn (valIR true) "mathri_shif_p0"
  p := 0
  theorem_ := "Mathri.Special.Shi.F32.P0.Gen.p0"
  sound := p0Fn_spec _ _

/-- `mathri_shif_p0` without FMA. -/
def p0NoFma : CertifiedShif where
  fn := shellFn (valIR false) "mathri_shif_p0"
  p := 0
  theorem_ := "Mathri.Special.Shi.F32.P0.Gen.p0NoFma"
  sound := p0Fn_spec _ _

end Mathri.Special.Shi.F32.P0.Gen
