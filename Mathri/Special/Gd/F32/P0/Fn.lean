/-
The kernels of the binary32 `gd` and `logcosh` (`mathri_gdf_p0`, `mathri_logcoshf_p0`) as MathriIR and
their models, on `a = |x|`, in binary64, on kernels with FMA (`fm`) or without. `s ≈ sinh a` is the kernel of `sinhf`
(`Mathri.Sinh.sinhKerM`), which is relatively accurate for every `a > 0`.

    gd a = atan(sinh a):
        a ≤ 2^-12        a
        a < 32           s ≤ 1: atan s;  s > 1: π/2 - atan(1/s)         the core of `atanf`
        otherwise        π/2

    log(cosh a) = log(1 + sinh² a)/2,  u = s·s:
        a < 32           u < 2^-13: u·(1/2 - u/4);  otherwise log(1 + u)/2, the kernel of `asinhf`
        otherwise        a - log 2
-/
module

public import Mathri.Special.Gd.F32.P0.Shell
public import Mathri.Sinh.F32.AnyMode.Fn
public import Mathri.Sinh.F32.Inst
public import Mathri.Atan.F32.AnyMode.Fn
public import Mathri.Atan.F32.Data
public import Mathri.Asinh.F32.AnyMode.Fn
public import Mathri.Log2.F64.Data
public import Mathri.Sinh.F32.P0.Fn
public import Mathri.Atan.F32.P0.Core
public import Mathri.Asinh.F32.P0.Fn
public import Mathri.Asinh.F32.P0.Lp
public import Mathri.Exp.F32.Inst
import all Mathri.Sinh.F32.AnyMode.Fn
import all Mathri.Atan.F32.AnyMode.Fn
import all Mathri.Asinh.F32.AnyMode.Fn
import all Mathri.Sinh.F32.P0.Fn
import all Mathri.Asinh.F32.P0.Fn

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `1`, `π/2`, `1/2`, `1/4` and `log 2` as binary64 words. -/
def wOne : Nat := 0x3ff0000000000000
def wPI2 : Nat := 0x3ff921fb54442d18
def wHalf : Nat := 0x3fe0000000000000
def wQuart : Nat := 0x3fd0000000000000
def wLn2 : Nat := 0x3fe62e42fefa39ef

/-- `sinh a` on the word of `a`, in `m`, with FMA (`fm`) or without. -/
noncomputable def shKM (fm : Bool) (m : Mode) (ax : BitVec 32) : Binary64 :=
  if fm then
    Mathri.Sinh.sinhKerGM m (Mathri.Exp.efKerFmaM m Mathri.Sinh.F32.Inst.S.E)
      (Mathri.Sinh.shPolyFmaM m Mathri.Sinh.F32.Inst.S) ax
  else Mathri.Sinh.sinhKerM m Mathri.Sinh.F32.Inst.S ax

/-- `sinh a` on the word of `a`. -/
noncomputable abbrev shK (fm : Bool) (ax : BitVec 32) : Binary64 := shKM fm .nearest ax

/-- `atan q` for `q ∈ [0, 1]`, in `m`. -/
noncomputable def atKMf (fm : Bool) (m : Mode) (q : Binary64) : Binary64 :=
  if fm then Mathri.Atan.atKFmaM m Mathri.Atan.F32.Data.W q
  else Mathri.Atan.atKM m Mathri.Atan.F32.Data.W q

/-- `atan q` in round-to-nearest. -/
noncomputable abbrev atK (fm : Bool) (q : Binary64) : Binary64 := atKMf fm .nearest q

/-- `log(1 + u)` in `m`. -/
noncomputable def lpKM (fm : Bool) (m : Mode) (u : Binary64) : Binary64 :=
  if fm then
    Mathri.Asinh.lpGM m (Mathri.Asinh.l64fKerM m Mathri.Log2.F64.Data.W) u
  else Mathri.Asinh.lpM m Mathri.Log2.F64.Data.W u

/-- `log(1 + u)`. -/
noncomputable abbrev lpK (fm : Bool) (u : Binary64) : Binary64 := lpKM fm .nearest u

/-- `|x|` in binary64. -/
noncomputable def absK (ax : BitVec 32) : Binary64 :=
  extM .nearest (ExecFloat.Binary.ofNatBits ax.toNat)

/-- `|x|` in binary64, in `m`. -/
noncomputable def absKM (m : Mode) (ax : BitVec 32) : Binary64 :=
  extM m (ExecFloat.Binary.ofNatBits ax.toNat)

/-- `gd a` on the word of `a`, every operation rounding in `m`. -/
noncomputable def gdKM (fm : Bool) (m : Mode) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x39800001#32).toNat then absKM m ax
  else if ax.toNat < (0x42000000#32).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (shKM fm m ax))).toNat <
        (0x3ff0000000000001#64).toNat then atKMf fm m (shKM fm m ax)
    else sub64M m (f64w wPI2) (atKMf fm m (div64M m (f64w wOne) (shKM fm m ax)))
  else f64w wPI2

/-- `gd a` in round-to-nearest. -/
noncomputable abbrev gdK (fm : Bool) (ax : BitVec 32) : Binary64 := gdKM fm .nearest ax

/-- `log(cosh a)` on the word of `a`, every operation rounding in `m`. -/
noncomputable def lcKM (fm : Bool) (m : Mode) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x42000000#32).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mul64M m ((shKM fm m ax)) ((shKM fm m ax))))).toNat <
        (0x3f20000000000000#64).toNat then
      mul64M m (mul64M m ((shKM fm m ax)) ((shKM fm m ax))) (sub64M m (f64w wHalf)
        (mul64M m (mul64M m ((shKM fm m ax)) ((shKM fm m ax))) (f64w wQuart)))
    else mul64M m (lpKM fm m (mul64M m ((shKM fm m ax)) ((shKM fm m ax)))) (f64w wHalf)
  else sub64M m (absKM m ax) (f64w wLn2)

/-- `log(cosh a)` in round-to-nearest. -/
noncomputable abbrev lcK (fm : Bool) (ax : BitVec 32) : Binary64 := lcKM fm .nearest ax

/-! ## The programs -/

/-- `shKM`, on `[ax, …]`. -/
def shKIR (fm : Bool) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  if fm then
    Mathri.Sinh.sinhKerGIR (Mathri.Sinh.shExpFmaIR Mathri.Sinh.F32.Inst.S.E)
      (Mathri.Sinh.shPolyFmaIR Mathri.Sinh.F32.Inst.S)
  else Mathri.Sinh.sinhKerIR Mathri.Sinh.F32.Inst.S

/-- `atK`, on `[q, …]`. -/
def atKCIR (fm : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if fm then Mathri.Atan.atKFmaIR Mathri.Atan.F32.Data.W
  else Mathri.Atan.atKIR Mathri.Atan.F32.Data.W

/-- `lpKM`, on `[u, …]`. -/
def lpCIR (fm : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if fm then Mathri.Asinh.lpGIR (Mathri.Asinh.l64fKerIR Mathri.Log2.F64.Data.W)
  else Mathri.Asinh.lpIR Mathri.Log2.F64.Data.W

theorem shKIR_evalM (fm : Bool) (m : Mode) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (shKIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = shKM fm m ax := by
  cases fm
  · exact Mathri.Sinh.sinhKerIR_evalM ..
  · exact Mathri.Sinh.sinhKerGIR_evalM m _ (Mathri.Sinh.shExpFmaIR_evalM m _ _)
      (Mathri.Sinh.shPolyFmaIR_evalM m _ _) ax ρ

theorem atKCIR_evalM (fm : Bool) (m : Mode) {Γ : List Ty} (q : Binary64) (ρ : Env Γ) :
    (atKCIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = atKMf fm m q := by
  cases fm
  · exact Mathri.Atan.atKIR_evalM ..
  · exact Mathri.Atan.atKFmaIR_evalM ..

theorem lpCIR_evalM (fm : Bool) (m : Mode) {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (lpCIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons u ρ) = lpKM fm m u := by
  cases fm
  · exact Mathri.Asinh.lpIR_evalM ..
  · exact Mathri.Asinh.lpGIR_evalM m _ (Mathri.Asinh.l64fKerIR_evalM m _ _) u ρ

/-- `gdK`, on `[ax, …]`. -/
def gdKIR (fm : Bool) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word 0x39800001#32)) (.ext (.ofBits (v# 0)))
  (.ite (.ult (v# 0) (.word 0x42000000#32))
    (.let_ "" (shKIR fm)
      (.ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
        (atKCIR fm)
        (.sub64 (.f64 wPI2)
          (.let_ "" (.div64 (.f64 wOne) (v# 0)) (atKCIR fm)))))
    (.f64 wPI2))

/-- `lcK`, on `[ax, …]`. -/
def lcKIR (fm : Bool) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word 0x42000000#32))
    (.let_ "" (shKIR fm)
      (.let_ "" (.mul64 (v# 0) (v# 0))
        (.ite (.ult (.bits64 (v# 0)) (.word 0x3f20000000000000#64))
          (.mul64 (v# 0) (.sub64 (.f64 wHalf) (.mul64 (v# 0) (.f64 wQuart))))
          (.mul64 (lpCIR fm) (.f64 wHalf)))))
    (.sub64 (.ext (.ofBits (v# 0))) (.f64 wLn2))

theorem gdKIR_evalM (fm : Bool) (m : Mode) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (gdKIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = gdKM fm m ax := by
  unfold gdKIR gdKM
  simp only [Exp.evalM, Env.get, shKIR_evalM, atKCIR_evalM,
    decide_eq_true_eq]
  rfl

theorem lcKIR_evalM (fm : Bool) (m : Mode) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (lcKIR fm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = lcKM fm m ax := by
  unfold lcKIR lcKM
  simp only [Exp.evalM, Env.get, shKIR_evalM, lpCIR_evalM,
    decide_eq_true_eq]
  rfl

end Mathri.Special.Gd
