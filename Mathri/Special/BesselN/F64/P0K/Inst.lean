/-
`mathri_jn_p0k` and `mathri_yn_p0k` (docs/jn.md): `J_n(x)` and `Y_n(x)` in binary64 for every `int n`, within `1 + κ` ulp, `κ` the
condition number in `x`, with FMA and without, with no axiom.
-/
module

public import Mathri.Special.BesselN.F64.Fn
public import Mathri.Special.BesselN.F64.Spec
public import Mathri.Log2.F64.Data
import Mathri.Special.BesselN.F64.Wrap
import Mathri.Special.BesselN.F64.RegOk
import Mathri.Special.BesselN.F64.OscOk
import Mathri.Special.BesselN.F64.ExpOk

@[expose] public section

namespace Mathri.Special.BesselN.F64.P0K.Inst

private theorem parts (b y : Bool) : Parts b y :=
  ⟨reg_ok, osc_ok b y, fun hn n1 fm vm fx x0 xn h _ _ _ _ hm hx => expo_ok b y hn n1 fm vm fx x0 xn h hm hx⟩

theorem jn_ok (b : Bool) (name : String) : JnSpec64 (jnFn b Log2.F64.Data.W name).run 0 := jn_spec (parts b false) name
theorem yn_ok (b : Bool) (name : String) : YnSpec64 (ynFn b Log2.F64.Data.W name).run 0 := yn_spec (parts b true) name

/-- `jn`, within `1 + κ` ulp. -/
def jn_p0k : CertifiedJn where
  fn := jnFn true Log2.F64.Data.W "mathri_jn_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F64.P0K.Inst.jn_p0k"
  sound := jn_ok true _

/-- `jn` without FMA, within `1 + κ` ulp. -/
def jn_p0kNoFma : CertifiedJn where
  fn := jnFn false Log2.F64.Data.W "mathri_jn_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F64.P0K.Inst.jn_p0kNoFma"
  sound := jn_ok false _

/-- `yn`, within `1 + κ` ulp. -/
def yn_p0k : CertifiedYn where
  fn := ynFn true Log2.F64.Data.W "mathri_yn_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F64.P0K.Inst.yn_p0k"
  sound := yn_ok true _

/-- `yn` without FMA, within `1 + κ` ulp. -/
def yn_p0kNoFma : CertifiedYn where
  fn := ynFn false Log2.F64.Data.W "mathri_yn_p0k"
  p := 0
  theorem_ := "Mathri.Special.BesselN.F64.P0K.Inst.yn_p0kNoFma"
  sound := yn_ok false _

end Mathri.Special.BesselN.F64.P0K.Inst
