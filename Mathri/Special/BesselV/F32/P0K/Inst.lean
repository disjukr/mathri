/-
`mathri_ivf_p0k` and `mathri_kvf_p0k` (docs/iv.md): `I_v(x)` and `K_v(x)` in binary32 for every real order `v`, within `1 + κ` ulp, `κ` the
condition number, with FMA and without, with no axiom. `x`'s part of `κ` is enough (`…_strong`).
-/
module

public import Mathri.Special.BesselV.F32.Prog
public import Mathri.Special.BesselV.F32.Spec

@[expose] public section

namespace Mathri.Special.BesselV.F32.P0K.Inst

/-- `ivf`, within `1 + κ` ulp. -/
def ivf_p0k : CertifiedIvf where
  fn := ivFn true "mathri_ivf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselV.F32.P0K.Inst.ivf_p0k"
  sound := ivFn_spec true _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem ivf_p0k_strong : IvStrong32 ivf_p0k.fn.run 0 := ivFn_strong true _

/-- `ivf` without FMA, within `1 + κ` ulp. -/
def ivf_p0kNoFma : CertifiedIvf where
  fn := ivFn false "mathri_ivf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselV.F32.P0K.Inst.ivf_p0kNoFma"
  sound := ivFn_spec false _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem ivf_p0kNoFma_strong : IvStrong32 ivf_p0kNoFma.fn.run 0 := ivFn_strong false _

/-- `kvf`, within `1 + κ` ulp. -/
def kvf_p0k : CertifiedKvf where
  fn := kvFn true "mathri_kvf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselV.F32.P0K.Inst.kvf_p0k"
  sound := kvFn_spec true _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem kvf_p0k_strong : KvStrong32 kvf_p0k.fn.run 0 := kvFn_strong true _

/-- `kvf` without FMA, within `1 + κ` ulp. -/
def kvf_p0kNoFma : CertifiedKvf where
  fn := kvFn false "mathri_kvf_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselV.F32.P0K.Inst.kvf_p0kNoFma"
  sound := kvFn_spec false _

/-- Within `ulp f + 2^-24·|x·∂f/∂x|`: the order adds nothing. -/
theorem kvf_p0kNoFma_strong : KvStrong32 kvf_p0kNoFma.fn.run 0 := kvFn_strong false _

end Mathri.Special.BesselV.F32.P0K.Inst
