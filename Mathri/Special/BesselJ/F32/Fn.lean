/-
The binary32 `j0`, `j1`, `y0` and `y1` as MathriIR programs and their Lean model, in binary64 for `a = |x|`:

    Y, x < 1/2:    two polynomials in `x²` and `log x` (`Mathri.Special.BesselJ.F32.smY`)
    a < 49/2:      a row of the table: `f + z·h(z)`, `z = a - c`, with `c` next to the zero that the row may have
    from there on: `±sin r` times an amplitude, `r` being the distance of `x + φ(x)` from the zeros, reduced modulo π in
                   64-bit integers (`Mathri.Special.BesselJ.F32.farV`)

One rounding to binary32 ends. `J_1` takes the sign of `x`.
-/
module

public import Mathri.Special.BesselJ.F32.FarIR
public import Mathri.Special.BesselJ.F32.Ix
public import Mathri.Special.BesselJ.F32.Row
public import Mathri.Special.BesselJ.F32.Near
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- What a function has of its own: the name and the table of the rows, the constants of the far path and, for `Y`, the
coefficients below `1/2`. -/
structure Dt where
  nm : String
  T : List (BitVec 64)
  W : FarW
  A : List ℕ
  B : List ℕ

/-- The tables of `1/π`. -/
def hiT : List (BitVec 64) := Mathri.Sin.phHI Mathri.Real.piLo 129
def midT : List (BitVec 64) := Mathri.Sin.phMID Mathri.Real.piLo 129

/-! ## `J` -/

/-- `J_n(a)`; `ux` is the word of `x`. -/
def valJ (fma : Bool) (D : Dt) (ux : BitVec 32) (a : Binary64) : Binary64 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x41c40000#32).toNat then rowV fma D.T (ixJ a) a else farV fma hiT midT D.W ux a

/-- `valJ`, on `[a, ux, …]`. -/
def valJIR (fma : Bool) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x41c40000#32))
    (.note (.rem "|x| < 24.5: a polynomial about the centre of the row, a zero of the function if it has one") <|
     .let_ "xr" (v# 0) (.let_ "r" ixJIR (rowIR D.nm fma D.T)))
    (farIR fma hiT midT D.W)

theorem valJIR_eval (fma : Bool) (D : Dt) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (valJIR fma D).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valJ fma D ux a := by
  unfold valJIR valJ
  simp only [Exp.evalM, Env.get, ixJIR_eval, rowIR_eval, farIR_eval, decide_eq_true_eq]

/-- `v` with the sign of `x`. -/
def sgV (ux : BitVec 32) (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) ^^^ (ux.setWidth 64 <<< 32 &&& 0x8000000000000000#64)).toNat

/-- The model of `J_n`. -/
def jF (fma : Bool) (n : ℕ) (D : Dt) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    let v := valJ fma D ux (extF (ExecFloat.Binary.abs x))
    rndF (if n = 0 then v else sgV ux v)
  else ExecFloat.Binary.ofNatBits
    (if ux &&& 0x7fffffff#32 = 0x7f800000#32 then (if n = 0 then 0#32 else ux &&& 0x80000000#32) else 0x7fc00000#32).toNat

/-- The program. -/
def jFn (fma : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.let_ "a" (.ext (.abs (v# 1))) <|
     .let_ "v" (valJIR fma D) <|
     .rnd (if n = 0 then v# 0 else .ofBits64 (.xor (.bits64 (v# 0)) (.and (.shl (.zext (v# 2)) 32) (.word 0x8000000000000000#64)))))
    (.note (.rem "+-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (if n = 0 then .word 0#32 else .and (v# 0) (.word 0x80000000#32)) (.word 0x7fc00000#32)))⟩

theorem jFn_run (fma : Bool) (n : ℕ) (D : Dt) (name : String) (x : Binary32) : (jFn fma n D name).run x = jF fma n D x := by
  rw [← Fn1.runM_nearest]
  unfold jFn Fn1.runM jF sgV
  by_cases hn : n = 0
  · simp only [Exp.evalM, Env.get, valJIR_eval, decide_eq_true_eq, hn, ite_true]
    split_ifs <;> rfl
  · simp only [Exp.evalM, Env.get, valJIR_eval, decide_eq_true_eq, hn, ite_false]
    split_ifs <;> rfl

/-! ## `Y` -/

/-- `Y_n(a)`, `a > 0`. -/
def valY (fma : Bool) (n : ℕ) (D : Dt) (ux : BitVec 32) (a : Binary64) : Binary64 :=
  if ux.toNat < (0x3f000000#32).toNat then smY fma n D.A D.B a
  else if ux.toNat < (0x41c40000#32).toNat then rowV fma D.T (ixY ux a) a else farV fma hiT midT D.W ux a

/-- `valY`, on `[a, ux, …]`. -/
def valYIR (fma : Bool) (n : ℕ) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 0x3f000000#32))
    (.note (.rem "x < 1/2: two polynomials in x^2 and log(x)") <| smYIR fma n D.A D.B)
    (.ite (.ult (v# 1) (.word 0x41c40000#32))
      (.note (.rem "x < 24.5: a polynomial about the centre of the row, a zero of the function if it has one") <|
       .let_ "xr" (v# 0) (.let_ "r" (.let_ "ur" (v# 2) (.let_ "ar" (v# 1) ixYIR)) (rowIR D.nm fma D.T)))
      (farIR fma hiT midT D.W))

theorem valYIR_eval (fma : Bool) (n : ℕ) (D : Dt) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (valYIR fma n D).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valY fma n D ux a := by
  unfold valYIR valY
  simp only [Exp.evalM, Env.get, ixYIR_eval, rowIR_eval, farIR_eval, smYIR_eval, decide_eq_true_eq]

/-- `±0`, `x < 0`, `±∞` and NaN: the result's word. -/
def coldY (ux : BitVec 32) : BitVec 32 :=
  if ux &&& 0x7fffffff#32 = 0#32 then 0xff800000#32 else if ux = 0x7f800000#32 then 0#32 else 0x7fc00000#32

/-- The model of `Y_n`. -/
def yF (fma : Bool) (n : ℕ) (D : Dt) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then rndF (valY fma n D ux (extF x)) else ExecFloat.Binary.ofNatBits (coldY ux).toNat

/-- The program. -/
def yFn (fma : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.rnd (.let_ "a" (.ext (v# 1)) (valYIR fma n D)))
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))⟩

theorem yFn_run (fma : Bool) (n : ℕ) (D : Dt) (name : String) (x : Binary32) : (yFn fma n D name).run x = yF fma n D x := by
  rw [← Fn1.runM_nearest]
  unfold yFn Fn1.runM yF coldY
  simp only [Exp.evalM, Env.get, valYIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.BesselJ.F32
