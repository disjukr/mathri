/-
`mathri_xlogy_p0`: the binary64 `xlogy` within one ulp, with no axiom (`Mathri.F64.XLog.xl_spec`):
`x·log(y)` rounded
once, the logarithm a double-double. The products of the
logarithm and with it are fused in the build with FMA (`Mathri.F64.FmaChoice`).
-/
module

public import Mathri.Special.Xlogy.Spec
public import Mathri.Special.F64.XLogDdFn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Xlogy.F64.P0.Gen

open Mathri.Special.Xlogy Mathri.F64 Mathri.F64.XLog

set_option linter.concreteInstances false in
/-- The program, for both builds. -/
def gen [FmaChoice] (thm : String) : CertifiedXlogy where
  fn := krFn "xlogy" ("_dd" ++ nfSfx) 0 0x3ff0000000000000 (xlKerIR ("xlogy_dd" ++ nfSfx)) "mathri_xlogy_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlogy.F64.P0.Gen." ++ thm
  sound := krFn_spec _ _
    (by
      exact_mod_cast of_decodes (w := 0) (q := 0) (by decide +kernel))
    (by
      exact_mod_cast of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel))
    (by norm_num) (fun x y => xlKerIR_eval _ x y) (fun fx hx fy hy => xl_spec fx hx fy hy) _

/-- With FMA. -/
def certified : CertifiedXlogy := @gen .yes "certified"

/-- Without FMA. -/
def noFma : CertifiedXlogy := @gen .no "noFma"

end Mathri.Special.Xlogy.F64.P0.Gen
