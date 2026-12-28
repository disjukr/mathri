/-
The kernel of the binary64 `exp10` in the caller's rounding mode without FMA
(`Mathri.Exp10.a10KerNf`): the program of the FMA-free kernel of `mathri_exp10_cr`
(`Mathri.Exp10.e10nKer64IR`), every operation rounding in the mode `m`. `(th, fl, sb)` with
`th + fl ≈ 10^x·2^-ie` (`Mathri.Exp10.a10KerNf_spec`):

    s  = x·INV + SH               SH = 1.5·2^52: s = SH + k, k within 1 of x·4096·log2 10
    kd = s - SH                   k, exactly
    z  = (x - kd·L2H) - kd·L2L    x - k·log10 2/4096 (L2H has 30 bits)
    th + tl = T0[k/64 mod 64]·T1[k mod 64]
    w  = z·(C1 + z·(C2 + z·(C3 + z·C4)))     ≈ 10^z - 1
    fl = th·w + (tl + tl·w)                  th + fl ≈ 2^(j/4096)·10^z
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp10.F64.Inst
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 Mathri.NoFma FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (acnTT acnU acnP wSH52)

/-- `s = x·INV + SH`. -/
noncomputable def a10nS (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 F64.Inst.En.E.wInv) m) (d64 wSH52) m

/-- `kd = s - SH`. -/
noncomputable def a10nKd (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (a10nS m x) (d64 wSH52) m

/-- `zh = x - kd·L2H`. -/
noncomputable def a10nZh (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.mul (a10nKd m x) (d64 F64.Inst.En.wL2H) m) m

/-- `z = zh - kd·L2L`. -/
noncomputable def a10nZ (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (a10nZh m x) (ExecFloat.Binary.mul (a10nKd m x) (d64 F64.Inst.En.wL2L) m) m

/-- The word of `s`. -/
noncomputable def a10nSB (m : Mode) (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a10nS m x))

/-- `w = z·(C1 + z·(C2 + z·(C3 + z·C4)))` in the mode `m`. -/
noncomputable def a10nW (m : Mode) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.mul z (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC1) (ExecFloat.Binary.mul z
    (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC2) (ExecFloat.Binary.mul z
      (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC3)
        (ExecFloat.Binary.mul z (d64 F64.Inst.En.E.wC4) m) m) m) m) m) m) m

/-- `fl = th·w + (tl + tl·w)` in the mode `m`. -/
noncomputable def a10nFl (m : Mode) (th tl w : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul th w m)
    (ExecFloat.Binary.add tl (ExecFloat.Binary.mul tl w m) m) m

/-- The kernel in the mode `m`: `(th, fl, sb)`. -/
noncomputable def a10KerNf (m : Mode) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let sb := a10nSB m x
  let t := acnTT m (tabF F64.Inst.En.E.W.T0h (sb >>> 6)) (tabF F64.Inst.En.E.W.T0l (sb >>> 6))
    (tabF F64.Inst.En.E.W.T1h sb) (tabF F64.Inst.En.E.W.T1l sb)
  (t.1, a10nFl m t.1 t.2 (a10nW m (a10nZ m x)), sb)

/-- The kernel on `x` (variable 0), a call: `(th, fl, sb)`. -/
def a10KerNfIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64]) (params := ["x"]) "exp10_any_nf_kernel" .hot (e10nKer64IR F64.Inst.En)
    (.tcons (v# 0) .tnil)

theorem a10KerNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : a10KerNfIR.evalM m pool (.cons x ρ) =
      ((a10KerNf m x).1, (a10KerNf m x).2.1, (a10KerNf m x).2.2, ()) := by
  unfold a10KerNfIR e10nKer64IR a10KerNf a10nFl a10nW Mathri.Exp.acnTT Mathri.Exp.acnU
    Mathri.Exp.acnP a10nSB a10nZ a10nZh a10nKd a10nS tab4096NIR tabIR hiIR
  simp only [Exp.evalM, Env.pushT, Env.get]
  rfl

end Mathri.Exp10
