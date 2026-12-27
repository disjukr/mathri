/-
A quotient without FMA in any rounding mode, rounded once, faithful in the directed modes:
`qmF m N e1 D e2 ≈ (N + e1)/(D + e2)`. With `qh` the high 26 bits of `N/D` and `dh` those of `D`, the
remainder `N - qh·dh` is exact, and `t = (N - qh·D + e1 - qh·e2)/D` is below `2^-22·qh`, so its own
rounding errors do not matter: `qh + t` is within `2^-60` of the quotient (`qm_pair`), and
`Mathri.F64.fixDD` rounds it faithfully (`qm_faithful`). The proofs are in `QuotMaskM.Spec`.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv
public import Mathri.F64.ModeDD
public import Mathri.F64.ModeOut
public import Mathri.F64.Split
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `qh`, the high part of `N/D`. -/
noncomputable def qmH (m : Mode) (N D : Binary64) : Binary64 :=
  hi (ExecFloat.Binary.mul N (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m) m) 27

/-- `t`, the rest of the quotient. -/
noncomputable def qmT (m : Mode) (N e1 D e2 : Binary64) : Binary64 :=
  let ri := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) D m
  let dh := hi D 27
  let qh := qmH m N D
  ExecFloat.Binary.mul (ExecFloat.Binary.sub (ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub N (ExecFloat.Binary.mul qh dh m) m)
      (ExecFloat.Binary.mul qh (ExecFloat.Binary.sub D dh m) m) m) e1 m)
    (ExecFloat.Binary.mul qh e2 m) m) ri m

/-- `(N + e1)/(D + e2)` in the mode `m`. -/
noncomputable def qmF (m : Mode) (N e1 D e2 : Binary64) : Binary64 :=
  fixDD m (qmH m N D) (qmT m N e1 D e2)

private theorem hiIR_evalM {Γ : List Ty} (a : Exp Γ .f64) (k : Nat) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) : (hiIR a k).evalM m pool ρ = hi (a.evalM m pool ρ) k := by
  simp only [hiIR, Exp.evalM]
  rfl

/-- `qmF`, on `[e2, D, e1, N]`. -/
def qmIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "(N + e1)/(D + e2) without FMA: qh the high bits of N/D, the remainder N - qh*dh exact, \
      and t the rest over D.") <|
    .let_ "ri" (.div64 (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "dh" (hiIR (v# 2) 27)
  (.let_ "qh" (hiIR (.mul64 (v# 5) (v# 1)) 27)
  (.let_ "t" (.mul64 (.sub64 (.add64 (.sub64 (.sub64 (v# 6) (.mul64 (v# 0) (v# 1)))
      (.mul64 (v# 0) (.sub64 (v# 4) (v# 1)))) (v# 5)) (.mul64 (v# 0) (v# 3))) (v# 2))
    fixDDIR)))

theorem qmIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (N e1 D e2 : Binary64) (ρ : Env Γ) :
    qmIR.evalM m pool (.cons e2 (.cons D (.cons e1 (.cons N ρ)))) = qmF m N e1 D e2 := by
  unfold qmF qmH qmT
  simp only [qmIR, Exp.evalM, Env.get, hiIR_evalM, fixDDIR_evalM]
  rfl

end Mathri.Special.F64
