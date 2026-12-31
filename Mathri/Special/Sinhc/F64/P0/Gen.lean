/-
`mathri_sinhc_p0`: the binary64 `sinh(x)/x` within an ulp, on the kernel of `exp`, with no axiom: `certifiedFma`
with FMA, `certified` without. The binary32 programs that serve both kinds of targets call `certified`.
-/
module

public import Mathri.Special.Sinhc.F64.P0.Fn
public import Mathri.Sinh.F64.Spec
public import Mathri.Exp.F64.Inst
import Mathri.F64.Dekker

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F64.P0.Gen

open Mathri.Sinh Mathri.Exp Mathri.F64

set_option linter.concreteInstances false

/-- The kernel of `exp` of either build keeps what the paths of `sinh` and `cosh` need. -/
theorem ker_good [FmaChoice] : ChKerGood (kerC Mathri.Exp.F64.Inst.E Mathri.Exp.F64.Inst.En) := by
  intro x hx hl hhi
  unfold kerC
  split_ifs
  · exact efKer64F_spec Mathri.Exp.F64.Inst.inst hx hl hhi
  · exact efnKer64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN hx hl hhi

/-- Dekker's square gives the square's exact error, and so does the fused one. -/
theorem sq_good [FmaChoice] : SqGood sqC := by
  unfold sqC
  split_ifs
  · exact fmaSq_good
  · intro t ft h1 h4
    obtain ⟨-, fd, -, vd⟩ := dk_spec ft (le_trans (by norm_num) h1) (le_trans h4 (by norm_num))
    exact ⟨fd, by rw [vd, sq]⟩

/-- The program of either build. -/
def gen [FmaChoice] (thm : String) : CertifiedSinhc64 where
  fn := shcFn Mathri.Exp.F64.Inst.E Mathri.Exp.F64.Inst.En "mathri_sinhc_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinhc.F64.P0.Gen." ++ thm
  sound := shcFn_spec ker_good sq_good _

/-- The FMA-free program. -/
def certified : CertifiedSinhc64 := @gen .no "certified"

/-- The program with FMA. -/
def certifiedFma : CertifiedSinhc64 := @gen .yes "certifiedFma"

end Mathri.Special.Sinhc.F64.P0.Gen
