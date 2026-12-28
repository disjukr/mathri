/-
The kernel of the binary64 `exp2` in the caller's rounding mode without FMA (`Mathri.Exp2.a2KerNf`):
the program of the FMA-free kernel of `mathri_exp2_cr` (`Mathri.Exp2.e64nKerIR`), every operation
rounding in the mode `m`. It is `Mathri.Exp2.a2Ker` with the table product of `Mathri.Exp.acnTT`:
`(th, fl, sb)` with `th + fl ≈ 2^x·2^-ie` (`Mathri.Exp2.a2KerNf_spec`).
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp2.F64.CR.AnyFn
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.NoFma
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.NoFma FloatLib.Floats
open Mathri.Exp (acnTT acnU acnP)

/-- The kernel in the mode `m`: `(th, fl, sb)`. -/
noncomputable def a2KerNf (m : Mode) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let sb := a2SB m x
  let t := acnTT m (tabF F64.Data.W.T0h (sb >>> 6)) (tabF F64.Data.W.T0l (sb >>> 6))
    (tabF F64.Data.W.T1h sb) (tabF F64.Data.W.T1l sb)
  (t.1, a2Fl m t.1 t.2 (a2Z m x) (a2P F64.Data.W m (a2Z m x)), sb)

/-- The kernel on `x` (variable 0), a call: `(th, fl, sb)`. -/
def a2KerNfIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64]) (params := ["x"]) "exp2_any_nf_kernel" .hot (e64nKerIR F64.Data.W)
    (.tcons (v# 0) .tnil)

theorem a2KerNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    a2KerNfIR.evalM m pool (.cons x ρ) =
      ((a2KerNf m x).1, (a2KerNf m x).2.1, (a2KerNf m x).2.2, ()) := by
  unfold a2KerNfIR e64nKerIR a2KerNf a2Fl a2P Mathri.Exp.acnTT Mathri.Exp.acnU Mathri.Exp.acnP a2SB
    a2Z a2Kd a2S tab4096NIR tabIR hiIR
  simp only [Exp.evalM, Env.pushT, Env.get]
  rfl

end Mathri.Exp2
