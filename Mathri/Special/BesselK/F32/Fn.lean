/-
The binary32 `k0`, `k1`, `k2` and `k0e`, `k1e` (`e^x·K_n(x)`) as MathriIR programs and their Lean model, for `x > 0`
in binary64:

    x < 1/2:         K_n from two polynomials in `x²` and `log x` (`Mathri.Special.BesselK.F32.smV`)
    1/2 ≤ x < 32:    `e^x·K_n(x)` from a row of 7 coefficients in `x - c`, found by the top bits of `x`
    x ≥ 32:          `e^x·K_n(x)` from a polynomial of degree 5 in `1/x`, over `√x`

The first is multiplied by `e^x` for the scaled functions, the other two by `e^(-x)` for the plain ones, which give `+0`
from `x = 128` on. One rounding to binary32 ends.
-/
module

public import Mathri.Special.BesselK.F32.Small
public import Mathri.Special.BesselK.F32.Data
public import Mathri.Special.BesselI.F32.Row
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.BesselK.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The table, the words of the far polynomial and those of the two near `0`, for `n`. -/
def tb : ℕ → List (BitVec 64)
  | 0 => Data.T0
  | 1 => Data.T1
  | _ => Data.T2

def fw : ℕ → List ℕ
  | 0 => Data.F0
  | 1 => Data.F1
  | _ => Data.F2

def aw : ℕ → List ℕ
  | 0 => Data.A0
  | 1 => Data.A1
  | _ => Data.A2

def bw : ℕ → List ℕ
  | 0 => Data.B0
  | 1 => Data.B1
  | _ => Data.B2

def nmK : ℕ → String
  | 0 => "k0f_rows"
  | 1 => "k1f_rows"
  | _ => "k2f_rows"

/-- `e^x·K_n(x)` for `x ≥ 1/2`; `ux` is the binary32 word of `x`. -/
def ker (fma : Bool) (n : ℕ) (a : Binary64) (ux : BitVec 32) : Binary64 :=
  if ux.toNat < (0x42000000#32).toNat then rowV fma (tb n) (rowIx 8176 a) a
  else farP fma (fw n) (d64 wOne / a) / ExecFloat.Binary.sqrt a

/-- `ker` in the mode `m`. -/
def kerM (m : Mode) (fma : Bool) (n : ℕ) (a : Binary64) (ux : BitVec 32) : Binary64 :=
  if ux.toNat < (0x42000000#32).toNat then rowVM m fma (tb n) (rowIx 8176 a) a
  else div64M m (farPM m fma (fw n) (div64M m (d64 wOne) a)) (sqrt64M m a)

theorem kerM_nearest (fma : Bool) (n : ℕ) (a : Binary64) (ux : BitVec 32) : kerM .nearest fma n a ux = ker fma n a ux := by
  unfold kerM ker
  simp only [rowVM_nearest, farPM_nearest]
  rfl

/-- `ker`, on `[a, ux, …]`. -/
def kerIR (fma : Bool) (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 0x42000000#32))
    (.note (.rem "x < 32: a polynomial about the centre of the row that the top bits of x give") <|
     .let_ "xr" (v# 0) (.let_ "r" (rowIxIR 8176 (v# 0)) (rowIR (nmK n) fma (tb n))))
    (.note (.rem "x >= 32: a polynomial in t = 1/x, over sqrt(x)") <|
     .div64 (.let_ "t" (.div64 (.f64 wOne) (v# 0)) (farPIR fma (fw n))) (.sqrt64 (v# 0)))

theorem kerIR_evalM (m : Mode) (fma : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (kerIR fma n).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = kerM m fma n a ux := by
  unfold kerIR kerM
  simp only [Exp.evalM, Env.get, rowIxIR_evalM, rowIR_evalM, farPIR_evalM, decide_eq_true_eq]

theorem kerIR_eval (fma : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (kerIR fma n).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = ker fma n a ux :=
  (kerIR_evalM _ _ _ _ _ _).trans (kerM_nearest _ _ _ _)

/-- The value on finite `x > 0`, `sc` for the scaled function. -/
noncomputable def valF (fma sc : Bool) (n : ℕ) (a : Binary64) (ux : BitVec 32) : Binary64 :=
  if ux.toNat < (0x3f000000#32).toNat then
    let v := smV fma n Data.wG (aw n) (bw n) a
    if sc then v * Mathri.Exp.expE T512 .nearest a else v
  else if sc then ker fma n a ux
  else if ux.toNat < (0x43000000#32).toNat then ker fma n a ux * Mathri.Exp.expE T512 .nearest (-a)
  else d64 0

/-- `valF`, on `[a, ux, …]`. -/
def valIR (fma sc : Bool) (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 0x3f000000#32))
    (.let_ "v" (smIR fma n Data.wG (aw n) (bw n)) <|
      if sc then .mul64 (v# 0) (.let_ "ae" (v# 1) (Mathri.Exp.expEIR T512)) else v# 0)
    (if sc then kerIR fma n
     else .ite (.ult (v# 1) (.word 0x43000000#32))
      (.let_ "v" (kerIR fma n) (.mul64 (v# 0) (.let_ "ae" (.neg64 (v# 1)) (Mathri.Exp.expEIR T512))))
      (.f64 0))

theorem valIR_eval (fma sc : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (valIR fma sc n).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valF fma sc n a ux := by
  unfold valIR valF
  cases sc <;> simp only [Exp.evalM, Env.get, smIR_eval, kerIR_eval, Mathri.Exp.expEIR_evalM, decide_eq_true_eq,
    Bool.false_eq_true, ite_true, ite_false] <;> rfl

/-- `±0`, `x < 0`, `±∞` and NaN: the result's word. -/
def coldK (ux : BitVec 32) : BitVec 32 :=
  if ux &&& 0x7fffffff#32 = 0#32 then 0x7f800000#32 else if ux = 0x7f800000#32 then 0#32 else 0x7fc00000#32

/-- The model. -/
noncomputable def kF (fma sc : Bool) (n : ℕ) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then rndF (valF fma sc n (extF x) ux)
  else ExecFloat.Binary.ofNatBits (coldK ux).toNat

/-- The program. -/
def kFn (fma sc : Bool) (n : ℕ) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.rnd (.let_ "ux" (v# 0) (.let_ "a" (.ext (v# 2)) (valIR fma sc n))))
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))⟩

theorem kFn_run (fma sc : Bool) (n : ℕ) (name : String) (x : Binary32) : (kFn fma sc n name).run x = kF fma sc n x := by
  rw [← Fn1.runM_nearest]
  unfold kFn Fn1.runM kF coldK
  simp only [Exp.evalM, Env.get, valIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.BesselK.F32
