/-
`mathri_erfi_p5` (docs/erfi.md): the binary64 `erfi x = 2/√π·∫₀ˣ e^(t²) dt` within `2^5` ulp, with no
axiom (`Mathri.Special.Erfi.F64.erfiD_spec`): with FMA (`p5`) or without (`p5NoFma`).
-/
module

public import Mathri.Special.Erfi.F64.P5.Spec
public import Mathri.Special.Erfi.Promise

@[expose] public section

namespace Mathri.Special.Erfi.F64.P5.Gen

open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The program, with FMA (`fm`) or without. -/
def gen (fm : Bool) (thm : String) : CertifiedErfi where
  fn := ⟨"mathri_erfi_p5", erfiIR fm T512 F32.Data.smallQ F64.Data.words⟩
  p := 5
  theorem_ := "Mathri.Special.Erfi.F64.P5.Gen." ++ thm
  sound := by
    rw [show (⟨"mathri_erfi_p5", erfiIR fm T512 F32.Data.smallQ F64.Data.words⟩ :
        Mathri.IR.Fn1D).run = erfiD fm T512 F32.Data.smallQ F64.Data.words .nearest from
      funext fun x => (Mathri.IR.Fn1D.runM_nearest _ x).symm.trans
        (erfiIR_runM fm T512 _ _ _ .nearest x)]
    exact erfiD_spec fm

/-- `mathri_erfi_p5`, within `2^5` ulp. -/
def p5 : CertifiedErfi := gen true "p5"

/-- `mathri_erfi_p5` without FMA. -/
def p5NoFma : CertifiedErfi := gen false "p5NoFma"

end Mathri.Special.Erfi.F64.P5.Gen
