/-
The binary32 `jincpi` as a MathriIR program and its Lean model, in binary64, with the rows and the constants of `j1f`
(`Mathri.Special.BesselJ.F32`): with `a = |x|`, no less than `2^-30`, and `q = (2/π)/a`,

    a < 31/4:            J_1(πa) by a row, whose `z = πa - c` comes from two parts of `π`
    from there on:       J_1(πa) by the amplitude and the phase in `16/(πa) = 8q`; the reduction of `πa` modulo `π` is that of
                         `a` modulo 1, a shift

and `q` times it, rounded once to binary32.
-/
module

public import Mathri.Special.BesselJ.F32.Fn

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats

/-- `π` in two parts, the first of 27 bits; `2/π`, `2^31` and `8`. -/
def wP1 : ℕ := 0x400921fb54000000
def wP2 : ℕ := 0x3e210b4611a62633
def wQ : ℕ := 0x3fe45f306dc9c883
def w31 : ℕ := 0x41e0000000000000
def w8 : ℕ := 0x4020000000000000

/-- `J_1(πa)` below `31/4`. -/
def rowJ (fma : Bool) (D : Dt) (a : Binary64) : Binary64 :=
  let p := a * (ExecFloat.Binary.ofNatBits wP1 : Binary64)
  let t := a * (ExecFloat.Binary.ofNatBits wP2 : Binary64)
  let r := ixJ (p + t)
  rowZV fma D.T r (p - rwF D.T r 0 + t)

/-- `2^63·(b + 1/4)` modulo `2^64`. -/
def gV (b : Binary64) : BitVec 64 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (b + (ExecFloat.Binary.ofNatBits w31 : Binary64)))) <<< 42 + 0x2000000000000000#64

/-- `a` without its multiple of 2, or all of it: 0 from `2^24` on, where `a` is an even integer. -/
def aE (ua : BitVec 32) : Binary64 :=
  extF (ExecFloat.Binary.ofNatBits (if ua.toNat < (0x4b800000#32).toNat then ua else 0#32).toNat)

/-- `J_1(πa)` from `31/4` on; `y = 16/(πa)`. -/
def farJ (fma : Bool) (D : Dt) (ua : BitVec 32) (y : Binary64) : Binary64 :=
  let G := gV (aE ua)
  ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (farW fma D.W G y))) ^^^
    (G &&& 0x8000000000000000#64)).toNat

/-- `|x|`, no less than `2^-30`. -/
def aM (ua : BitVec 32) : Binary64 :=
  extF (ExecFloat.Binary.ofNatBits (if ua.toNat < (0x30800000#32).toNat then 0x30800000#32 else ua).toNat)

/-- The value before the rounding. -/
def valJ (fma : Bool) (D : Dt) (ua : BitVec 32) : Binary64 :=
  let a := aM ua
  let q := (ExecFloat.Binary.ofNatBits wQ : Binary64) / a
  (if ua.toNat < (0x40f80000#32).toNat then rowJ fma D a else farJ fma D ua ((ExecFloat.Binary.ofNatBits w8 : Binary64) * q)) * q

/-- The model. -/
def jF (fma : Bool) (D : Dt) (x : Binary32) : Binary32 :=
  let ua := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if ua.toNat < (0x7f800000#32).toNat then rndF (valJ fma D ua)
  else ExecFloat.Binary.ofNatBits (if ua = 0x7f800000#32 then 0#32 else 0x7fc00000#32).toNat

/-- `rowJ`, on `[q, a, …]`. -/
def rowJIR (fma : Bool) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "p" (.mul64 (v# 1) (.f64 wP1)) <|
  .let_ "t" (.mul64 (v# 2) (.f64 wP2)) <|
  .let_ "r" (.let_ "s" (.add64 (v# 1) (v# 0)) ixJIR) <|
  .let_ "z" (.add64 (.sub64 (v# 2) (rwIR D.nm D.T (v# 0) 0)) (v# 1)) (rowZIR D.nm fma D.T)

theorem rowJIR_eval (fma : Bool) (D : Dt) {Γ : List Ty} (q a : Binary64) (ρ : Env Γ) :
    (rowJIR fma D).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons q (.cons a ρ)) = rowJ fma D a := by
  simp only [rowJIR, Exp.evalM, Env.get, ixJIR_eval, rowZIR_eval]; rfl

/-- `farJ`, on `[q, a, ua, …]`. -/
def farJIR (fma : Bool) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "G = 2^63*(|x| + 1/4) mod 2^64: its top bit is the sign, the others the distance from the zeros") <|
  .let_ "ub" (.ite (.ult (v# 2) (.word 0x4b800000#32)) (v# 2) (.word 0#32)) <|
  .let_ "G" (.iadd (.shl (.bits64 (.add64 (.ext (.ofBits (v# 0))) (.f64 w31))) 42) (.word 0x2000000000000000#64)) <|
  .let_ "y" (.mul64 (.f64 w8) (v# 2)) (farGIR fma D.W)

theorem farJIR_eval (fma : Bool) (D : Dt) {Γ : List Ty} (q a : Binary64) (ua : BitVec 32) (ρ : Env Γ) :
    (farJIR fma D).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons q (.cons a (.cons ua ρ))) =
      farJ fma D ua ((ExecFloat.Binary.ofNatBits w8 : Binary64) * q) := by
  simp only [farJIR, Exp.evalM, Env.get, farGIR_eval, decide_eq_true_eq]; rfl

/-- The program. -/
def jFn (fma : Bool) (D : Dt) (name : String) : Fn1 := ⟨name,
  -- [ua, x]
  .let_ "ua" (.and (.bits (v# 0)) (.word 0x7fffffff#32)) <|
  .ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (.let_ "um" (.ite (.ult (v# 0) (.word 0x30800000#32)) (.word 0x30800000#32) (v# 0)) <|
     .let_ "v" (.let_ "ur" (v# 1) <| .let_ "a" (.ext (.ofBits (v# 1))) <|
       .let_ "q" (.div64 (.f64 wQ) (v# 0)) <|
       .mul64 (.ite (.ult (v# 2) (.word 0x40f80000#32))
         (.note (.rem "|x| < 7.75: a polynomial about the centre of the row, a zero of the function if it has one") (rowJIR fma D))
         (farJIR fma D)) (v# 0)) <|
     .rnd (v# 0))
    (.note (.rem "+-inf and NaN") <|
     .ofBits (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32)))⟩

theorem jFn_run (fma : Bool) (D : Dt) (name : String) (x : Binary32) : (jFn fma D name).run x = jF fma D x := by
  rw [← Fn1.runM_nearest]
  unfold jFn Fn1.runM jF valJ aM
  simp only [Exp.evalM, Env.get, rowJIR_eval, farJIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.Jincpi.F32
