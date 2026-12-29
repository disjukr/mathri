/-
The logarithm and the exponential of the binary32 `iv` and `kv`, in binary64, with FMA or without.

* `lnV`: `x = 2^k·z`, `z` from 0.7 to 1.41; with `C` the middle of the interval of `z` (64 of them), `R = 1/C` and `w = (z - C)·R`,
  `log x = k·log 2 - log R + w + w²·q(w)`. `z - C` is exact and `R` is chosen so that `-log R` is almost a binary64.
* `exS`, `exR`: `e^v = s·e^r`, `s = 2^(k/32)`, `|r| ≤ log(2)/64`; `exQ` is `(e^r - 1)/r`, and `exV` is `e^v = s + s·r·q`.

The errors are in `Mathri.Special.BesselV.F32.{LnSpec,ExSpec}`.
-/
module

public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselV.F32.Data
public import Mathri.Log.F64.PnRed

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Special.BesselN.F32
open Mathri.Tgamma (wMagic)
open Mathri.Log (wAdd9 lnKf)

/-! ## The model -/

/-- `(log(1 + w) - w)/w²`. -/
def lnW : List ℕ :=
  [0xbfe0000000000000, 0x3fd5555555555555, 0xbfd0000000000000, 0x3fc999999999999a, 0xbfc5555555555555, 0x3fc2492492492492]

/-- The number of the interval. -/
def lnI (x : Binary64) : BitVec 32 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 46).setWidth 32 &&& 63#32

/-- `z`. -/
def lnZ (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  ExecFloat.Binary.ofNatBits ((ix - (((ix + wAdd9) >>> 52) <<< 52)) + 0x4000000000000000#64).toNat

/-- `log x`. -/
def lnV (fma : Bool) (x : Binary64) : Binary64 :=
  let i := lnI x
  let w := (lnZ x - rwF Data.LC i 0) * rwF Data.LT (i <<< 1) 0
  let k := lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)
  let l := maM .nearest fma (w * w) (poF fma 3 lnW w) (k * f64w 0x3d2ef35793c76730)
  k * f64w 0x3fe62e42fefa3800 + (rwF Data.LT (i <<< 1) 1 + w + l)

/-- `k` in the low bits, `k` the integer nearest to `v·32/log 2`. -/
def exM (v : Binary64) : Binary64 := mgF (v * f64w 0x40471547652b82fe)

/-- `2^(k/32)`. -/
def exS (v : Binary64) : Binary64 :=
  let b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (exM v))
  ExecFloat.Binary.ofNatBits (Data.ET.getD ((b.setWidth 32 &&& 31#32).toNat % Data.ET.length) 0 + ((b >>> 5) <<< 52)).toNat

/-- `v - k·log(2)/32`. -/
def exR (v : Binary64) : Binary64 :=
  let k := exM v - f64w wMagic
  v - k * f64w 0x3f962e42fefa0000 - k * f64w 0x3d2cf79abc9e3b3a

/-- `(e^r - 1)/r`. -/
def exW : List ℕ := [0x3ff0000000000000, 0x3fe0000000000000, 0x3fc5555555555555, 0x3fa5555555555555, 0x3f81111111111111]
def exQ (fma : Bool) (r : Binary64) : Binary64 := poF fma 3 exW r

/-- `e^v`. -/
def exV (fma : Bool) (v : Binary64) : Binary64 :=
  let s := exS v
  let r := exR v
  maM .nearest fma (s * r) (exQ fma r) s

/-! ## The programs -/

/-- `lnV`, on `[x, …]`; `nT` and `nC` are the names of the tables. -/
def lnVIR (nT nC : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x = 2^k*z, z near 1; i = the interval of z, C its middle, R = 1/C, w = (z - C)*R") <|
  .let_ "ix" (.bits64 (v# 0)) <|
  .let_ "u" (.iadd (v# 0) (.word wAdd9)) <|
  .let_ "kk" (.shr (v# 0) 52) <|
  .let_ "i" (.and (.trunc (.shr (v# 1) 46)) (.word 63#32)) <|
  .let_ "j" (.shl (v# 0) 1) <|
  -- [j, i, kk, u, ix, x, …]
  .let_ "z" (.ofBits64 (.iadd (.isub (v# 4) (.shl (v# 2) 52)) (.word 0x4000000000000000#64))) <|
  .let_ "w" (.mul64 (.sub64 (v# 0) (rwIR nC Data.LC (v# 2) 0)) (rwIR nT Data.LT (v# 1) 0)) <|
  .let_ "k" (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64))) (.f64 0x4330000000000400)) <|
  -- [k, w, z, j, i, kk, u, ix, x, …]
  .note (.rem "log(x) = k*log(2) - log(R) + w + w^2*q, log(2) in two parts, the first with 42 bits") <|
  .let_ "q" (.let_ "h" (v# 1) (poIR fma 3 lnW)) <|
  .let_ "l" (maIR fma (.mul64 (v# 2) (v# 2)) (v# 0) (.mul64 (v# 1) (.f64 0x3d2ef35793c76730))) <|
  .add64 (.mul64 (v# 2) (.f64 0x3fe62e42fefa3800)) (.add64 (.add64 (rwIR nT Data.LT (v# 5) 1) (v# 3)) (v# 0))

theorem lnVIR_eval (nT nC : String) (fma : Bool) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (lnVIR nT nC fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = lnV fma x := by
  simp only [lnVIR, rwIR, Exp.evalM, Env.get, maIR_evalM, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

/-- `exM`, `exS` and `exR`, on `[v, …]`; `exSIR` and `exRIR` on `[m, v, …]`. -/
def exMIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 := mgIR (.mul64 (v# 0) (.f64 0x40471547652b82fe))
def exSIR (nE : String) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "b" (.bits64 (v# 0)) <|
  .ofBits64 (.iadd (.table nE Data.ET (.and (.trunc (v# 0)) (.word 31#32))) (.shl (.shr (v# 0) 5) 52))
def exRIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "k" (.sub64 (v# 0) (.f64 wMagic)) <|
  .sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 0x3f962e42fefa0000))) (.mul64 (v# 0) (.f64 0x3d2cf79abc9e3b3a))

theorem exMIR_eval {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (exMIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = exM v := by
  simp only [exMIR, mgIR, Exp.evalM, Env.get]; rfl
theorem exSIR_eval (nE : String) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (exSIR nE (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (exM v) (.cons v ρ)) = exS v := by
  simp only [exSIR, Exp.evalM, Env.get]; rfl
theorem exRIR_eval {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (exRIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (exM v) (.cons v ρ)) = exR v := by
  simp only [exRIR, Exp.evalM, Env.get]; rfl

/-- `exV`, on `[v, …]`. -/
def exVIR (nE : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "e^v = s*e^r, s = 2^(k/32), k in the low bits of m; q = (e^r - 1)/r") <|
  .let_ "m" exMIR <|
  .let_ "s" (exSIR nE) <|
  .let_ "r" (.let_ "m1" (v# 1) (.let_ "v1" (v# 3) (.let_ "m2" (v# 1) exRIR))) <|
  .let_ "q" (poIR fma 3 exW) <|
  maIR fma (.mul64 (v# 2) (v# 1)) (v# 0) (v# 2)

theorem exVIR_eval (nE : String) (fma : Bool) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (exVIR nE fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = exV fma v := by
  simp only [exVIR, Exp.evalM, Env.get, maIR_evalM, exMIR_eval, exSIR_eval, exRIR_eval, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

end Mathri.Special.BesselV.F32
