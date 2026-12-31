/-
`mathri_silu_p3` (docs/silu.md): the binary64 `silu x = x/(1 + e^-x)` within `2^3` ulp, with no axiom
(`Mathri.Special.Silu.F64.siluD_spec`): with FMA (`p3`) or without (`p3NoFma`).
-/
module

public import Mathri.Special.Silu.F64.P3.Spec
public import Mathri.Special.Silu.Promise

@[expose] public section

namespace Mathri.Special.Silu.F64.P3.Gen

open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The program, with FMA (`fm`) or without. -/
def gen (fm : Bool) (thm : String) : CertifiedSilu where
  fn := ⟨"mathri_silu_p3", siluIR fm T512⟩
  p := 3
  theorem_ := "Mathri.Special.Silu.F64.P3.Gen." ++ thm
  sound := by
    rw [show (⟨"mathri_silu_p3", siluIR fm T512⟩ : Mathri.IR.Fn1D).run = siluD fm T512 .nearest from
      funext fun x => (Mathri.IR.Fn1D.runM_nearest _ x).symm.trans (siluIR_runM fm T512 _ .nearest x)]
    exact siluD_spec fm

/-- `mathri_silu_p3`, within `2^3` ulp. -/
def p3 : CertifiedSilu := gen true "p3"

/-- `mathri_silu_p3` without FMA. -/
def p3NoFma : CertifiedSilu := gen false "p3NoFma"

end Mathri.Special.Silu.F64.P3.Gen
