/-
`mathri_gelu_p5` (docs/gelu.md): the binary64 `gelu x = x·Φ(x)` within `2^5` ulp, with no axiom
(`Mathri.Special.Gelu.F64.geluD_spec`): with FMA (`p5`) or without (`p5NoFma`).
-/
module

public import Mathri.Special.Gelu.F64.P5.Spec
public import Mathri.Special.Gelu.Promise

@[expose] public section

namespace Mathri.Special.Gelu.F64.P5.Gen

open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The program, with FMA (`fm`) or without. -/
def gen (fm : Bool) (thm : String) : CertifiedGelu where
  fn := ⟨"mathri_gelu_p5", geluIR fm T512 F32.Data.words Mathri.Erfc.F64.Data.words⟩
  p := 5
  theorem_ := "Mathri.Special.Gelu.F64.P5.Gen." ++ thm
  sound := by
    rw [show (⟨"mathri_gelu_p5", geluIR fm T512 F32.Data.words Mathri.Erfc.F64.Data.words⟩ :
        Mathri.IR.Fn1D).run = geluD fm T512 F32.Data.words Mathri.Erfc.F64.Data.words .nearest from
      funext fun x => (Mathri.IR.Fn1D.runM_nearest _ x).symm.trans
        (geluIR_runM fm T512 _ _ _ .nearest x)]
    exact geluD_spec fm

/-- `mathri_gelu_p5`, within `2^5` ulp. -/
def p5 : CertifiedGelu := gen true "p5"

/-- `mathri_gelu_p5` without FMA. -/
def p5NoFma : CertifiedGelu := gen false "p5NoFma"

end Mathri.Special.Gelu.F64.P5.Gen
