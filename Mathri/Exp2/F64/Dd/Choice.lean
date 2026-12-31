/-
The double-double kernel of the binary64 `exp2`, with FMA (`Mathri.Exp2.ddExp2`) or without (`ddExp2N`), as
`Mathri.F64.FmaChoice` says; both keep the same bound (`ddExp2C_spec`).
-/
module

public import Mathri.F64.ProdE
public import Mathri.Exp2.F64.Dd.Spec
public import Mathri.Exp2.F64.Dd.NoFma
import Mathri.Exp2.F64.Dd.NoFma.Spec

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.IR FloatLib.Floats
open Mathri.Log2 (DdWords ddQOK)

set_option linter.concreteInstances false

variable [FmaChoice]

/-- `2^(Xh + Xl)` as `(Rh, Rl, sb)`. -/
noncomputable def ddExp2C (E : E64Words) (Q : DdWords) (Xh Xl : Binary64) :
    Binary64 × Binary64 × BitVec 64 :=
  if FmaChoice.fma then ddExp2 E Q Xh Xl else ddExp2N E Q Xh Xl

/-- The same, on `[Xh, Xl]`. -/
def ddExp2CIR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  if FmaChoice.fma then ddExp2IR E Q else ddExp2NIR E Q

theorem ddExp2CIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl : Binary64) (ρ : Env Γ) :
    (ddExp2CIR E Q).evalP pool (.cons Xh (.cons Xl ρ)) =
      ((ddExp2C E Q Xh Xl).1, (ddExp2C E Q Xh Xl).2.1, (ddExp2C E Q Xh Xl).2.2, ()) := by
  unfold ddExp2CIR ddExp2C
  split_ifs
  · exact ddExp2IR_eval E Q pool Xh Xl ρ
  · exact ddExp2NIR_eval E Q pool Xh Xl ρ

theorem ddExp2C_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {Q : DdWords} (hQ : ddQOK Q = true) {Xh Xl : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (hlo : -1021 < val Xh) (hhi : val Xh < 1022) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) :
    ∃ K : ℤ, (((ddExp2C E Q Xh Xl).2.2 >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52) ∧
      Fin64 (ddExp2C E Q Xh Xl).1 ∧ Fin64 (ddExp2C E Q Xh Xl).2.1 ∧
      1 / 2 ≤ val (ddExp2C E Q Xh Xl).1 ∧ val (ddExp2C E Q Xh Xl).1 ≤ 2 ∧
      |val (ddExp2C E Q Xh Xl).2.1| ≤ val (ddExp2C E Q Xh Xl).1 / 2 ^ 50 ∧
      |(val (ddExp2C E Q Xh Xl).1 + val (ddExp2C E Q Xh Xl).2.1) * 2 ^ K -
          (2 : ℝ) ^ (val Xh + val Xl)| ≤
        (2 : ℝ) ^ (val Xh + val Xl) * (127 / 128) / 2 ^ 93 := by
  unfold ddExp2C
  split_ifs
  · exact ddExp2_spec hE hQ fXh fXl hlo hhi hXl
  · exact ddExp2N_spec hE hQ fXh fXl hlo hhi hXl

end Mathri.Exp2
