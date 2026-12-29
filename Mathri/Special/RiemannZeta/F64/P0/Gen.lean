/-
`mathri_riemann_zeta_p0` (docs/riemann_zeta.md): the binary64 Riemann zeta function within one ulp
at every input, with FMA, with no axiom (`Mathri.Special.RiemannZeta.F64.P0.Spec`), on the kernel of
the binary64 `exp`.
-/
module

public import Mathri.Special.RiemannZeta.F64.P0.Spec
public import Mathri.Exp.F64.Inst
public import Mathri.Special.Sech.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64.P0.Gen

open Mathri.Exp

/-- The certified function. -/
def certified : CertifiedRiemannZeta where
  fn := F64.prog true (efKer64FIR Exp.F64.Inst.E) "mathri_riemann_zeta_p0"
  p := 0
  theorem_ := "Mathri.Special.RiemannZeta.F64.P0.Gen.certified"
  sound := F64.fn_spec true (efKer64FIR_Eval _) Sech.F64.P0.Inst.good _

end Mathri.Special.RiemannZeta.F64.P0.Gen
