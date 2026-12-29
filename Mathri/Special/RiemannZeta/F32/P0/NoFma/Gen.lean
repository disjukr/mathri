/-
`mathri_riemann_zetaf_p0_nofma` (docs/riemann_zeta.md): the binary32 Riemann zeta function within one ulp
at every input, without FMA, with no axiom (`Mathri.Special.RiemannZeta.F32.P0.Spec`).
-/
module

public import Mathri.Special.RiemannZeta.F32.P0.Spec

@[expose] public section

namespace Mathri.Special.RiemannZeta.F32.P0.NoFma.Gen

/-- The certified function. -/
def certified : CertifiedRiemannZetaf where
  fn := F32.prog false "mathri_riemann_zetaf_p0_nofma"
  p := 0
  theorem_ := "Mathri.Special.RiemannZeta.F32.P0.NoFma.Gen.certified"
  sound := F32.fn_spec _ _

end Mathri.Special.RiemannZeta.F32.P0.NoFma.Gen
