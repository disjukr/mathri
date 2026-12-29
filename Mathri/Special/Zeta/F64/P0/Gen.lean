/-
`mathri_zeta_p0` (docs/zeta.md): the binary64 Hurwitz zeta function within one ulp
on its whole domain, with FMA, with no axiom (`Mathri.Special.Zeta.F64.P0.Spec`).
-/
module

public import Mathri.Special.Zeta.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Zeta.F64.P0.Gen

/-- The certified function. -/
def certified : CertifiedZeta where
  fn := F64.fn true "mathri_zeta_p0"
  p := 0
  theorem_ := "Mathri.Special.Zeta.F64.P0.Gen.certified"
  sound := F64.fn_spec _ _

end Mathri.Special.Zeta.F64.P0.Gen
