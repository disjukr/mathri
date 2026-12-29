/-
`mathri_powm1f_p0` (docs/powm1.md): `x^y - 1` in binary32 within one ulp, with no axiom, around the bodies of
`mathri_expm1_p9` and `mathri_log_p3` (`p0`) or of their FMA-free variants (`p0NoFma`).
-/
module

public import Mathri.Special.Powm1.F32.P0.Spec
public import Mathri.Expm1.F64.P9.Gen
public import Mathri.Log.F64.P3.Gen
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Powm1.F32.P0.Gen

theorem e17 {f : FloatLib.Floats.Binary64 → FloatLib.Floats.Binary64} (h : Mathri.Expm1.Expm1Spec64 f 9) :
    Mathri.Expm1.Expm1Spec64 f 17 :=
  ⟨fun x hx h1 => ⟨(h.1 x hx h1).1, (h.1 x hx h1).2.trans (mul_le_mul_of_nonneg_right (by norm_num)
    ((mul_nonneg (by positivity) (abs_nonneg _)).trans (F64.ulp_ge _)))⟩, h.2⟩

/-- Within one ulp. -/
def p0 : CertifiedPowm1f where
  fn := powm1Fn "" Mathri.Expm1.F64.P9.Gen.certified.fn Mathri.Log.F64.P3.Gen.p3.fn "mathri_powm1f_p0"
  p := 0
  theorem_ := "Mathri.Special.Powm1.F32.P0.Gen.p0"
  sound := powm1Fn_spec _ (e17 Mathri.Expm1.F64.P9.Gen.certified.sound) Mathri.Log.F64.P3.Gen.p3.sound _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedPowm1f where
  fn := powm1Fn "_nofma" Mathri.Expm1.F64.P9.Gen.noFma.fn Mathri.Log.F64.P3.Gen.p3NoFma.fn "mathri_powm1f_p0"
  p := 0
  theorem_ := "Mathri.Special.Powm1.F32.P0.Gen.p0NoFma"
  sound := powm1Fn_spec _ (e17 Mathri.Expm1.F64.P9.Gen.noFma.sound) Mathri.Log.F64.P3.Gen.p3NoFma.sound _

end Mathri.Special.Powm1.F32.P0.Gen
