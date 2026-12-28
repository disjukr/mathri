/-
The kernel of the binary64 `exp` in the caller's rounding mode without FMA (`Mathri.Exp.acKerNf`): the
program of the FMA-free kernel of `mathri_exp_cr` (`Mathri.Exp.efnKer64IR`), every operation rounding in
the mode `m`. `(th, fl, sb)` with `th + fl ≈ e^x·2^-ie` (`Mathri.Exp.acKerNf_spec`):

    s  = x·INV + SH               SH = 1.5·2^52: s = SH + k, k within 1 of x·4096/log 2
    kd = s - SH                   k, exactly
    z  = (x - kd·L2H) - kd·L2L    x - k·log 2/4096 (L2H has 30 bits)
    th + tl = T0[k/64 mod 64]·T1[k mod 64]    the exact product of the high parts, plus the rest
    q  = z·(C2 + z·(C3 + z·C4))   ≈ (e^z - 1 - z)/z
    tz = th·z;  fl = (tz + tz·q) + tl         th + fl ≈ 2^(j/4096)·e^z
-/
module

public import Mathri.Exp.F64.NoFma
public import Mathri.Exp.F64.Inst
public import Mathri.F64.Split
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 Mathri.NoFma FloatLib.Floats
open Mathri.F64 (d64)

/-! ## The Lean model -/

/-- `s = x·INV + SH`. -/
noncomputable def acnS (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 F64.Inst.En.E.wInv) m) (d64 wSH52) m

/-- `kd = s - SH`. -/
noncomputable def acnKd (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (acnS m x) (d64 wSH52) m

/-- `zh = x - kd·L2H`. -/
noncomputable def acnZh (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.mul (acnKd m x) (d64 F64.Inst.En.wL2H) m) m

/-- `z = zh - kd·L2L`. -/
noncomputable def acnZ (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (acnZh m x) (ExecFloat.Binary.mul (acnKd m x) (d64 F64.Inst.En.wL2L) m) m

/-- The word of `s`. -/
noncomputable def acnSB (m : Mode) (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acnS m x))

/-- The exact product `hi(a, 27)·hi(b, 26)` in the mode `m`. -/
noncomputable def acnP (m : Mode) (a b : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (hi a 27) (hi b 26) m

/-- `u`: the rest of the product of the double-doubles `a + al` and `b + bl`. -/
noncomputable def acnU (m : Mode) (a al b bl : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (hi a 27) (ExecFloat.Binary.sub b (hi b 26) m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub a (hi a 27) m) b m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul a bl m) (ExecFloat.Binary.mul al b m) m) m

/-- The table product `(th, tl)` in the mode `m`. -/
noncomputable def acnTT (m : Mode) (a al b bl : Binary64) : Binary64 × Binary64 :=
  let p := acnP m a b
  let u := acnU m a al b bl
  let th := ExecFloat.Binary.add p u m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub p th m) u m)

/-- `q = z·(C2 + z·(C3 + z·C4))` in the mode `m`. -/
noncomputable def acnQ (m : Mode) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.mul z (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC2)
    (ExecFloat.Binary.mul z (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC3)
      (ExecFloat.Binary.mul z (d64 F64.Inst.En.E.wC4) m) m) m) m) m

/-- `fl = (tz + tz·q) + tl` for `tz = th·z`, in the mode `m`. -/
noncomputable def acnFl (m : Mode) (th tl z q : Binary64) : Binary64 :=
  let tz := ExecFloat.Binary.mul th z m
  ExecFloat.Binary.add (ExecFloat.Binary.add tz (ExecFloat.Binary.mul tz q m) m) tl m

/-- The kernel in the mode `m`: `(th, fl, sb)`. -/
noncomputable def acKerNf (m : Mode) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let sb := acnSB m x
  let t := acnTT m (tabF F64.Inst.En.E.W.T0h (sb >>> 6)) (tabF F64.Inst.En.E.W.T0l (sb >>> 6))
    (tabF F64.Inst.En.E.W.T1h sb) (tabF F64.Inst.En.E.W.T1l sb)
  (t.1, acnFl m t.1 t.2 (acnZ m x) (acnQ m (acnZ m x)), sb)

/-! ## The program -/

/-- The kernel on `x` (variable 0), a call: `(th, fl, sb)`. -/
def acKerNfIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64]) (params := ["x"]) "exp_any_nf_kernel" .hot (efnKer64IR F64.Inst.En)
    (.tcons (v# 0) .tnil)

theorem acKerNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    acKerNfIR.evalM m pool (.cons x ρ) =
      ((acKerNf m x).1, (acKerNf m x).2.1, (acKerNf m x).2.2, ()) := by
  unfold acKerNfIR efnKer64IR acKerNf acnFl acnQ acnTT acnU acnP acnSB acnZ acnZh acnKd acnS tab4096NIR tabIR
    hiIR
  simp only [Exp.evalM, Env.pushT, Env.get]
  rfl

end Mathri.Exp
