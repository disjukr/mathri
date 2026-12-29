/-
`mathri_jvf_p0k` and `mathri_yvf_p0k` (docs/jv.md): `J_v(x)` and `Y_v(x)` in binary32 for every real order `v` with `|v| ≤ 2^24`, within `1 + κ` ulp,
`κ` the condition number, with FMA and without, with no axiom. `x`'s part of `κ` is enough (`…_strong`). A NaN for any other `v`.
-/
module

public import Mathri.Special.BesselJV.F32.Prog
public import Mathri.Special.BesselJV.F32.Spec

@[expose] public section

namespace Mathri.Special.BesselJV.F32.P0K.Inst

/-- `jvf`, within `1 + κ` ulp. -/
def jvf_p0k : CertifiedJvf where
  fn := jvFn {} true hiW midW "mathri_jvf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselJV.F32.P0K.Inst.jvf_p0k"
  sound := jvFn_spec _ true _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem jvf_p0k_strong : JvStrong32 jvf_p0k.fn.run 0 := jvFn_strong _ true _

/-- `jvf` without FMA, within `1 + κ` ulp. -/
def jvf_p0kNoFma : CertifiedJvf where
  fn := jvFn {} false hiW midW "mathri_jvf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselJV.F32.P0K.Inst.jvf_p0kNoFma"
  sound := jvFn_spec _ false _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem jvf_p0kNoFma_strong : JvStrong32 jvf_p0kNoFma.fn.run 0 := jvFn_strong _ false _

/-- `yvf`, within `1 + κ` ulp. -/
def yvf_p0k : CertifiedYvf where
  fn := yvFn {} true hiW midW "mathri_yvf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselJV.F32.P0K.Inst.yvf_p0k"
  sound := yvFn_spec _ true _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem yvf_p0k_strong : YvStrong32 yvf_p0k.fn.run 0 := yvFn_strong _ true _

/-- `yvf` without FMA, within `1 + κ` ulp. -/
def yvf_p0kNoFma : CertifiedYvf where
  fn := yvFn {} false hiW midW "mathri_yvf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselJV.F32.P0K.Inst.yvf_p0kNoFma"
  sound := yvFn_spec _ false _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem yvf_p0kNoFma_strong : YvStrong32 yvf_p0kNoFma.fn.run 0 := yvFn_strong _ false _

end Mathri.Special.BesselJV.F32.P0K.Inst
