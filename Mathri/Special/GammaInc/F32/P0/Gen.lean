/-
`mathri_gamma_pf_p0` and `mathri_gamma_qf_p0` (docs/gammainc.md): the binary32 `P(a, x)` and `Q(a, x)` within an ulp, from the bodies
of `mathri_exp_p0`, `mathri_expm1_p0` and `mathri_log_p0`, with FMA or without, with no axiom.
-/
module

public import Mathri.Special.GammaInc.F32.Bound
public import Mathri.Exp.F64.Inst
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.GammaInc.F32.P0.Gen

/-- The programs called, with FMA (`nf = false`) or without. -/
def ker : Bool → Ker
  | false => ⟨Exp.F64.Inst.p0.fn, Expm1.F64.P0.Gen.certified.fn, Log.F64.Inst.p0.fn⟩
  | true => ⟨Exp.F64.Inst.p0NoFma.fn, Expm1.F64.P0.Gen.noFma.fn, Log.F64.Inst.p0NoFma.fn⟩

theorem ker_ok : ∀ nf, KerOK (ker nf)
  | false => ⟨Exp.F64.Inst.p0.sound, Expm1.F64.P0.Gen.certified.sound, Log.F64.Inst.p0.sound⟩
  | true => ⟨Exp.F64.Inst.p0NoFma.sound, Expm1.F64.P0.Gen.noFma.sound, Log.F64.Inst.p0NoFma.sound⟩

/-- Their C names, and `kernel`. -/
def names (nf : Bool) (kernel : String) : Names :=
  let sfx := if nf then "_nf" else ""
  { ex := "exp" ++ sfx ++ "_frame"
    em := "expm1" ++ sfx ++ "_frame"
    lg := "log" ++ sfx ++ "_frame"
    ser := "gammaincf_series" ++ sfx
    cf := "gammaincf_fraction" ++ sfx
    g := "gammaincf_small_series" ++ sfx
    small := "gammaincf_small" ++ sfx
    s := "gammaincf_temme" ++ sfx
    ker := kernel ++ sfx }

/-- `mathri_gamma_pf_p0`. -/
def p : Certified32 false where
  fn := fn "mathri_gamma_pf_p0" "gamma_pf_ends" (names false "gamma_pf_kernel") (ker false) false
  p := 0
  theorem_ := "Mathri.Special.GammaInc.F32.P0.Gen.p"
  sound := fn_spec (ker_ok false) _ _ _ _

/-- `mathri_gamma_pf_p0` without FMA. -/
def pNoFma : Certified32 false where
  fn := fn "mathri_gamma_pf_p0" "gamma_pf_ends" (names true "gamma_pf_kernel") (ker true) false
  p := 0
  theorem_ := "Mathri.Special.GammaInc.F32.P0.Gen.pNoFma"
  sound := fn_spec (ker_ok true) _ _ _ _

/-- `mathri_gamma_qf_p0`. -/
def q : Certified32 true where
  fn := fn "mathri_gamma_qf_p0" "gamma_qf_ends" (names false "gamma_qf_kernel") (ker false) true
  p := 0
  theorem_ := "Mathri.Special.GammaInc.F32.P0.Gen.q"
  sound := fn_spec (ker_ok false) _ _ _ _

/-- `mathri_gamma_qf_p0` without FMA. -/
def qNoFma : Certified32 true where
  fn := fn "mathri_gamma_qf_p0" "gamma_qf_ends" (names true "gamma_qf_kernel") (ker true) true
  p := 0
  theorem_ := "Mathri.Special.GammaInc.F32.P0.Gen.qNoFma"
  sound := fn_spec (ker_ok true) _ _ _ _

end Mathri.Special.GammaInc.F32.P0.Gen
