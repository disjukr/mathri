/-
The binary32 `i0e`, `i1e` (`e^(-|x|)·I_n(x)`) and `i2` as MathriIR programs and their Lean model. With `a = |x|` in
binary64:

    a < 31:    a row of 7 coefficients in `a - c`, found by the top bits of `1 + a`
    a ≥ 31:    a polynomial of degree 5 in `1/a`, over `√a`

which gives `e^(-a)·I_n(a)` over 1, `a` or 1 (`n = 0, 1, 2`); then `i1e` multiplies by `x`, which brings the sign, and
`i2` by `e^a` (`Mathri.Exp.expE`), and one rounding to binary32 ends.
-/
module

public import Mathri.Special.BesselI.F32.Row
public import Mathri.Special.BesselI.F32.Far
public import Mathri.Special.BesselIn.F32.Data
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.BesselIn.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The table and the words of the polynomial for `n`. -/
def tb : ℕ → List (BitVec 64)
  | 0 => Data.T0
  | 1 => Data.T1
  | _ => Data.T2

def fw : ℕ → List ℕ
  | 0 => Data.F0
  | 1 => Data.F1
  | _ => Data.F2

def nmI : ℕ → String
  | 0 => "i0ef_rows"
  | 1 => "i1ef_rows"
  | _ => "i2f_rows"

/-- `e^(-a)·I_n(a)`, for `n = 1` over `a`; `ax` is the binary32 word of `a`. -/
def ker (fma : Bool) (n : ℕ) (a : Binary64) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x41f80000#32).toNat then
    let y := rowV fma (tb n) (rowIx 8184 (d64 wOne + a)) a
    if n = 2 then a * a * y else y
  else
    let t := d64 wOne / a
    let y := farP fma (fw n) t / ExecFloat.Binary.sqrt a
    if n = 1 then t * y else y

/-- `ker` in the mode `m`. -/
def kerM (m : Mode) (fma : Bool) (n : ℕ) (a : Binary64) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x41f80000#32).toNat then
    let y := rowVM m fma (tb n) (rowIx 8184 (add64M m (d64 wOne) a)) a
    if n = 2 then mul64M m (mul64M m a a) y else y
  else
    let t := div64M m (d64 wOne) a
    let y := div64M m (farPM m fma (fw n) t) (sqrt64M m a)
    if n = 1 then mul64M m t y else y

theorem kerM_nearest (fma : Bool) (n : ℕ) (a : Binary64) (ax : BitVec 32) : kerM .nearest fma n a ax = ker fma n a ax := by
  unfold kerM ker
  simp only [rowVM_nearest, farPM_nearest]
  rfl

/-- `ker`, on `[a, ax, …]`. -/
def kerIR (fma : Bool) (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 0x41f80000#32))
    (.note (.rem "|x| < 31: a polynomial about the centre of the row that the top bits of 1 + |x| give") <|
     .let_ "y" (.let_ "xr" (v# 0) (.let_ "r" (rowIxIR 8184 (.add64 (.f64 wOne) (v# 0))) (rowIR (nmI n) fma (tb n)))) <|
      if n = 2 then .mul64 (.mul64 (v# 1) (v# 1)) (v# 0) else v# 0)
    (.note (.rem "|x| >= 31: a polynomial in t = 1/|x|, over sqrt(|x|)") <|
     .let_ "t" (.div64 (.f64 wOne) (v# 0)) <|
     .let_ "y" (.div64 (farPIR fma (fw n)) (.sqrt64 (v# 1))) <|
      if n = 1 then .mul64 (v# 1) (v# 0) else v# 0)

theorem kerIR_evalM (m : Mode) (fma : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ax : BitVec 32) (ρ : Env Γ) :
    (kerIR fma n).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) = kerM m fma n a ax := by
  unfold kerIR kerM
  simp only [Exp.evalM, Env.get, rowIxIR_evalM, rowIR_evalM, farPIR_evalM, decide_eq_true_eq]
  split_ifs <;> simp only [Exp.evalM, Env.get]

theorem kerIR_eval (fma : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ax : BitVec 32) (ρ : Env Γ) :
    (kerIR fma n).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) = ker fma n a ax :=
  (kerIR_evalM _ _ _ _ _ _).trans (kerM_nearest _ _ _ _)

/-- The first word of `|x|` that `coldI` takes. -/
def cut (n : ℕ) : BitVec 32 := if n = 2 then 0x42c00000#32 else 0x7f800000#32

/-- The large inputs, `±∞` and NaN: the result's word. -/
def coldI (n : ℕ) (ux ax : BitVec 32) : BitVec 32 :=
  if (0x7f800000#32).toNat < ax.toNat then 0x7fc00000#32
  else if n = 2 then 0x7f800000#32 else if n = 1 then ux - ax else 0#32

/-- The model. -/
noncomputable def iF (fma : Bool) (n : ℕ) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (cut n).toNat then
    let a := extF (ExecFloat.Binary.ofNatBits ax.toNat)
    rndF (if n = 0 then ker fma 0 a ax else if n = 1 then extF x * ker fma 1 a ax
      else ker fma 2 a ax * Mathri.Exp.expE T512 .nearest a)
  else ExecFloat.Binary.ofNatBits (coldI n ux ax).toNat

/-- The program. -/
def iFn (fma : Bool) (n : ℕ) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  -- [ax, ux, x]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.expect (.ult (v# 0) (.word (cut n))) true)
    (.let_ "a" (.ext (.ofBits (v# 0))) <|
      if n = 0 then .rnd (kerIR fma 0)
      else if n = 1 then .rnd (.mul64 (.ext (v# 3)) (kerIR fma 1))
      else .rnd (.let_ "v" (kerIR fma 2) (.mul64 (v# 0) (.let_ "ae" (v# 1) (Mathri.Exp.expEIR T512)))))
    (.ofBits (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.word 0x7fc00000#32)
      (if n = 2 then .word 0x7f800000#32 else if n = 1 then .isub (v# 1) (v# 0) else .word 0#32)))⟩

theorem iFn_run (fma : Bool) (n : ℕ) (name : String) (x : Binary32) : (iFn fma n name).run x = iF fma n x := by
  rw [← Fn1.runM_nearest]
  unfold iFn Fn1.runM iF coldI
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> simp only [Exp.evalM, Env.get, kerIR_eval, Mathri.Exp.expEIR_evalM] <;> rfl

end Mathri.Special.BesselIn.F32
