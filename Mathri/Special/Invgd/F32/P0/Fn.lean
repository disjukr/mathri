/-
The kernel of the binary32 `invgd` (`mathri_invgdf_p0`) as MathriIR and its model, on `a = |x| < π/2`,
in binary64, on kernels with FMA (`fm`) or without:

    a ≤ 2^-12        a
    otherwise        t = |tan x|, by the reduction and the table of `mathri_tanf_p0`
                     arsinh t = log(1 + (t + t²/(1 + √(1 + t²)))), the kernel of `asinhf`
-/
module

public import Mathri.Special.Gd.F32.P0.Fn
public import Mathri.Tan.F32.P0.Fn
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Sin.F32.P0.AnyKerFma
import all Mathri.Tan.F32.P0.Fn
import all Mathri.Asinh.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Special.Invgd

open Mathri.IR Mathri.F64 Mathri.Special.Gd Mathri.Tan Mathri.Sin FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The kernels of the reduction of `tan`, with FMA (`fm`) or without. -/
def tanImpl (fm : Bool) : KerImpl := if fm then .fma else .plain

/-- `tan x`, signed, in `m`. -/
noncomputable def tanKM (fm : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  tfQGM m ((tanImpl fm).F m) Mathri.Sin.F32.CR.Gen.W (tfRedM m x).1 (tfRedM m x).2

/-- `tan x`, signed, in round-to-nearest. -/
noncomputable abbrev tanK (fm : Bool) (x : Binary32) : Binary64 := tanKM fm .nearest x

/-- `|t|`. -/
noncomputable def magK (t : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat

/-- `arsinh t` for `t ≥ 0`, every operation rounding in `m`. -/
noncomputable def ashKM (fm : Bool) (m : Mode) (t : Binary64) : Binary64 :=
  lpKM fm m (ExecFloat.Binary.add t (ExecFloat.Binary.div (ExecFloat.Binary.mul t t m)
    (ExecFloat.Binary.add (f64w Mathri.Special.Gd.wOne) (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.add (f64w Mathri.Special.Gd.wOne) (ExecFloat.Binary.mul t t m) m) m) m) m) m)

/-- `arsinh t` in round-to-nearest. -/
noncomputable abbrev ashK (fm : Bool) (t : Binary64) : Binary64 := ashKM fm .nearest t

/-- `arsinh(tan a)`, on `x`, every operation rounding in `m`. -/
noncomputable def igKM (fm : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800001#32).toNat then
    absKM m (wordOf x &&& 0x7fffffff#32)
  else ashKM fm m (magK (tanKM fm m x))

/-- `arsinh(tan a)` in round-to-nearest. -/
noncomputable abbrev igK (fm : Bool) (x : Binary32) : Binary64 := igKM fm .nearest x

/-- `ashK`, on the binary64 on top of the context. -/
def ashIR (fm : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (v# 0))
  (.let_ "" (.add64 (v# 1) (.div64 (v# 0) (.add64 (.f64 Mathri.Special.Gd.wOne)
    (.sqrt64 (.add64 (.f64 Mathri.Special.Gd.wOne) (v# 0))))))
    (lpCIR fm))

/-- `igK`, on `[ax, ux, x]`. -/
def igKIR (fm : Bool) : Exp [.u32, .u32, .f32] .f64 :=
  .ite (.ult (v# 0) (.word 0x39800001#32)) (.ext (.ofBits (v# 0)))
    (.let_ "" (tfFastIRG (tanImpl fm) Mathri.Sin.F32.CR.Gen.W)
      (.let_ "" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (ashIR fm)))

private theorem ashIR_evalM (fm : Bool) (m : Mode) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (ashIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = ashKM fm m t := by
  unfold ashIR ashKM
  simp only [Exp.evalM, Env.get, lpCIR_evalM]

theorem igKIR_evalM (fm : Bool) (m : Mode) (x : Binary32) :
    (igKIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf x) (.cons x .nil))) = igKM fm m x := by
  unfold igKIR igKM
  simp only [Exp.evalM, Env.get, tfFastIRG_evalM, ashIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Special.Invgd
