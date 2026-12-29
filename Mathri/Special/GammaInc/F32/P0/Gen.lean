/-
`mathri_gamma_pf_p0` and `mathri_gamma_qf_p0` (docs/gammainc.md): the binary32 `P(a, x)` and `Q(a, x)` within an ulp, from the bodies
of the FMA-free `mathri_exp_p0`, `mathri_expm1_p0` and `mathri_log_p0`, with no axiom. They have no FMA, so that they serve both kinds
of targets.
-/
module

public import Mathri.Special.GammaInc.F32.Bound
public import Mathri.Exp.F64.Inst
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.GammaInc.F32.P0.Gen

/-- The programs called. -/
def ker : Ker := ⟨Exp.F64.Inst.p0NoFma.fn, Expm1.F64.P0.Gen.noFma.fn, Log.F64.Inst.p0NoFma.fn⟩

theorem ker_ok : KerOK ker := ⟨Exp.F64.Inst.p0NoFma.sound, Expm1.F64.P0.Gen.noFma.sound, Log.F64.Inst.p0NoFma.sound⟩

/-- Their C names, and `kernel`. -/
def names (kernel : String) : Names where
  ex := "exp_nf_frame"
  em := "expm1_nf_frame"
  lg := "log_nf_frame"
  ser := "gammaincf_series"
  cf := "gammaincf_fraction"
  g := "gammaincf_small_series"
  small := "gammaincf_small"
  s := "gammaincf_temme"
  ker := kernel

/-- `mathri_gamma_pf_p0`. -/
def p : Certified32 false where
  fn := fn "mathri_gamma_pf_p0" "gamma_pf_ends" (names "gamma_pf_kernel") ker false
  p := 0
  theorem_ := "Mathri.Special.GammaInc.F32.P0.Gen.p"
  sound := fn_spec ker_ok _ _ _ _

/-- `mathri_gamma_qf_p0`. -/
def q : Certified32 true where
  fn := fn "mathri_gamma_qf_p0" "gamma_qf_ends" (names "gamma_qf_kernel") ker true
  p := 0
  theorem_ := "Mathri.Special.GammaInc.F32.P0.Gen.q"
  sound := fn_spec ker_ok _ _ _ _

end Mathri.Special.GammaInc.F32.P0.Gen
