/-
`mathri_zetaf_p0_nofma` (docs/zeta.md): the binary32 Hurwitz zeta function within one ulp
on its whole domain, without FMA, with no axiom (`Mathri.Special.Zeta.F32.P0.Spec`).
-/
module

public import Mathri.Special.Zeta.F32.P0.Spec

@[expose] public section

namespace Mathri.Special.Zeta.F32.P0.NoFma.Gen

/-- The certified function. -/
def certified : CertifiedZetaf where
  fn := F32.fn false "mathri_zetaf_p0_nofma"
  p := 0
  theorem_ := "Mathri.Special.Zeta.F32.P0.NoFma.Gen.certified"
  sound := F32.fn_spec _ _

end Mathri.Special.Zeta.F32.P0.NoFma.Gen
