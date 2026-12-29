/-
`mathri_jnf_p0k` and `mathri_ynf_p0k` (docs/jn.md): `J_n(x)` and `Y_n(x)` in binary32 for every `int n`, within `1 + κ` ulp, `κ` the
condition number in `x`, with FMA and without, with no axiom.
-/
module

public import Mathri.Special.BesselN.F32.Fn
public import Mathri.Special.BesselN.F32.Spec

@[expose] public section

namespace Mathri.Special.BesselN.F32.P0K.Inst

/-- `jnf`, within `1 + κ` ulp. -/
def jnf_p0k : CertifiedJnf where
  fn := jnFn true "mathri_jnf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F32.P0K.Inst.jnf_p0k"
  sound := jn_spec true _

/-- `jnf` without FMA, within `1 + κ` ulp. -/
def jnf_p0kNoFma : CertifiedJnf where
  fn := jnFn false "mathri_jnf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F32.P0K.Inst.jnf_p0kNoFma"
  sound := jn_spec false _

/-- `ynf`, within `1 + κ` ulp. -/
def ynf_p0k : CertifiedYnf where
  fn := ynFn true "mathri_ynf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F32.P0K.Inst.ynf_p0k"
  sound := yn_spec true _

/-- `ynf` without FMA, within `1 + κ` ulp. -/
def ynf_p0kNoFma : CertifiedYnf where
  fn := ynFn false "mathri_ynf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F32.P0K.Inst.ynf_p0kNoFma"
  sound := yn_spec false _

end Mathri.Special.BesselN.F32.P0K.Inst
