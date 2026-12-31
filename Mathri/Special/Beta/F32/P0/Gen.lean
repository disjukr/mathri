/-
`mathri_betaf_p0`: the binary32 `B(a, b)` within an ulp, from the bodies of `mathri_tgamma_p0`,
`mathri_exp_p0`, `mathri_log_p0` and `mathri_log1p_p0`, with no axiom, with FMA (`certified`) or
without (`noFma`).
-/
module

public import Mathri.Special.Beta.F32.Bound
public import Mathri.Special.Tgamma.F64.P0.Wide
public import Mathri.Exp.F64.Inst
public import Mathri.Log.F64.Inst
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Beta.F32.P0.Gen

/-- With FMA. -/
def certified : CertifiedBeta32 where
  fn := btfFn "mathri_betaf_p0" ⟨"tgamma_frame", "exp_frame", "log_frame", "log1p_frame"⟩
    (Tgamma.F64.P0.GenFree.wide false).fn Exp.F64.Inst.p0.fn Log.F64.Inst.p0.fn
    Log1p.F64.P0.Inst.log1p_p0.fn
  p := 0
  theorem_ := "Mathri.Special.Beta.F32.P0.Gen.certified"
  sound := btfFn_spec (Tgamma.F64.P0.GenFree.wide false).sound Exp.F64.Inst.p0.sound
    Log.F64.Inst.p0.sound Log1p.F64.P0.Inst.log1p_p0.sound _ _

/-- Without FMA. -/
def noFma : CertifiedBeta32 where
  fn := btfFn "mathri_betaf_p0" ⟨"tgamma_nf_frame", "exp_nf_frame", "log_nf_frame", "log1p_nf_frame"⟩
    Tgamma.F64.P0.GenFree.p0Wide.fn Exp.F64.Inst.p0NoFma.fn Log.F64.Inst.p0NoFma.fn
    Log1p.F64.P0.Inst.log1p_p0NoFma.fn
  p := 0
  theorem_ := "Mathri.Special.Beta.F32.P0.Gen.noFma"
  sound := btfFn_spec Tgamma.F64.P0.GenFree.p0Wide.sound Exp.F64.Inst.p0NoFma.sound
    Log.F64.Inst.p0NoFma.sound Log1p.F64.P0.Inst.log1p_p0NoFma.sound _ _

end Mathri.Special.Beta.F32.P0.Gen
