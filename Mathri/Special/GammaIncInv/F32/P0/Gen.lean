/-
`mathri_gamma_p_invf_p0` and `mathri_gamma_q_invf_p0` (docs/gamma_p_inv.md): the inverses of the binary32 `P(a, ·)` and `Q(a, ·)` within an
ulp, from the bodies of the FMA-free `mathri_exp_p0` and `mathri_log_p0`, with no axiom. They have no FMA, so that they serve both kinds of
targets.
-/
module

public import Mathri.Special.GammaIncInv.F32.Bound
public import Mathri.Exp.F64.Inst
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.GammaIncInv.F32.P0.Gen

/-- The programs called. -/
def ker : Ker := ⟨Exp.F64.Inst.p0NoFma.fn, Log.F64.Inst.p0NoFma.fn⟩

theorem ker_ok : KerOK ker :=
  ⟨Expm1.F64.P0.Gen.noFma.fn, Exp.F64.Inst.p0NoFma.sound, Expm1.F64.P0.Gen.noFma.sound, Log.F64.Inst.p0NoFma.sound⟩

/-- Their C names, and those of the parts, which the two functions share. -/
def names : Names where
  ex := "exp_nf_frame"
  lg := "log_nf_frame"
  rat := "gammaincinvf_ratio"
  big := "gammaincinvf_normal"
  small := "gammaincinvf_small"

/-- `mathri_gamma_p_invf_p0`. -/
def p : Certified32 false where
  fn := fn "mathri_gamma_p_invf_p0" "gamma_p_invf_ends" names ker false
  p := 0
  theorem_ := "Mathri.Special.GammaIncInv.F32.P0.Gen.p"
  sound := fn_spec ker_ok _ _ _ _

/-- `mathri_gamma_q_invf_p0`. -/
def q : Certified32 true where
  fn := fn "mathri_gamma_q_invf_p0" "gamma_q_invf_ends" names ker true
  p := 0
  theorem_ := "Mathri.Special.GammaIncInv.F32.P0.Gen.q"
  sound := fn_spec ker_ok _ _ _ _

end Mathri.Special.GammaIncInv.F32.P0.Gen
