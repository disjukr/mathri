/-
The double-double kernel of the binary64 `log2`, with FMA (`Mathri.Log2.ddLog2`) or without (`ddLog2N`), as
`Mathri.F64.FmaChoice` says; both keep the same bound (`ddLog2C_spec`).
-/
module

public import Mathri.F64.ProdE
public import Mathri.Log2.F64.Dd.Spec
public import Mathri.Log2.F64.Dd.NoFma.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option linter.concreteInstances false

variable [FmaChoice]

/-- `log2(ah + al) + 1024 - a` as a double-double. -/
noncomputable def ddLog2C (L : L64Words) (Q : DdWords) (ah al a : Binary64) : Binary64 × Binary64 :=
  if FmaChoice.fma then ddLog2 L Q ah al a else ddLog2N L Q ah al a

/-- The same, on `[ah, al, a]`. -/
def ddLog2CIR (L : L64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  if FmaChoice.fma then ddLog2IR L Q else ddLog2NIR L Q

theorem ddLog2CIR_eval (L : L64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (ah al a : Binary64) (ρ : Env Γ) :
    (ddLog2CIR L Q).evalP pool (.cons ah (.cons al (.cons a ρ))) =
      ((ddLog2C L Q ah al a).1, (ddLog2C L Q ah al a).2, ()) := by
  unfold ddLog2CIR ddLog2C
  split_ifs
  · exact ddLog2IR_eval L Q pool ah al a ρ
  · exact ddLog2NIR_eval L Q pool ah al a ρ

theorem ddLog2C_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ah al a : Binary64} (fah : Fin64 ah) (fal : Fin64 al)
    (hn : (2 : ℝ)⁻¹ ^ 1022 ≤ val ah) (hal : |val al| ≤ val ah / 2 ^ 53)
    (ha : a = d64 w1024 ∨ a = d64 w1076) :
    let y := Real.logb 2 (val ah + val al) + 1024 - val a
    Fin64 (ddLog2C L Q ah al a).1 ∧ Fin64 (ddLog2C L Q ah al a).2 ∧
      |val (ddLog2C L Q ah al a).2| ≤ |val (ddLog2C L Q ah al a).1| / 2 ^ 52 ∧
      |val (ddLog2C L Q ah al a).1 + val (ddLog2C L Q ah al a).2 - y| ≤
        |y| / 2 ^ 100 + 1 / 2 ^ 94 := by
  unfold ddLog2C
  split_ifs
  · exact ddLog2_spec hI htab hQ fah fal hn hal ha
  · exact ddLog2N_spec hI htab hQ fah fal hn hal ha

end Mathri.Log2
