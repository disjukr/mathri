/-
The binary32 `jv` and `yv` for all arguments: the special values (`coldJ`, `coldY`) and the programs `jvFn`, `yvFn`. Beyond
`|v| = 2^24` the result is a NaN.
-/
module

public import Mathri.Special.BesselJV.F32.Prog
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option maxRecDepth 4000

/-- One condition for both arguments: `w` is the word of `|x|` less 1, `av` that of `|v|`. -/
def HotJ (w av : BitVec 32) : Prop := (if w.toNat < (0x7f7fffff#32).toNat then av else 0x7fffffff#32).toNat < (0x4b800001#32).toNat
instance (w av : BitVec 32) : Decidable (HotJ w av) := inferInstanceAs (Decidable (_ < _))

/-- Whether `a` is an integer; the parity of the nearest one in the top bit is `odF a`. -/
def IntF (a : Binary64) : Prop := bt (frF a) <<< 1 = 0#64
instance (a : Binary64) : Decidable (IntF a) := inferInstanceAs (Decidable (_ = _))
def odF (y : Binary64) : BitVec 32 := ixW y <<< 31

/-- `J_v(x)` where `v` or `x` is not finite, `|v| > 2^24`, or `x` a zero: the word of the result. -/
def coldJ (ux uv : BitVec 32) (a : Binary64) : BitVec 32 :=
  let ax := ux &&& 0x7fffffff#32
  let av := uv &&& 0x7fffffff#32
  if (0x4b800000#32).toNat < av.toNat then 0x7fc00000#32
  else if (0x7f800000#32).toNat < ax.toNat then 0x7fc00000#32
  else if IntF a then (if ax ||| av = 0#32 then 0x3f800000#32 else (ux ^^^ uv) &&& odF a)
  else if ax = 0#32 then
    (if uv.toNat < (0x80000000#32).toNat then 0#32 else 0x7f800000#32 ^^^ odF (a - f64w 0x3fe0000000000000))
  else if ux.toNat < (0x80000000#32).toNat then 0#32 else 0x7fc00000#32

/-- `Y_v(x)` where `v` or `x` is not finite, `|v| > 2^24`, or `x ≤ 0`: the word of the result. -/
def coldY (ux uv : BitVec 32) (a : Binary64) : BitVec 32 :=
  let ax := ux &&& 0x7fffffff#32
  let av := uv &&& 0x7fffffff#32
  if (0x4b800000#32).toNat < av.toNat then 0x7fc00000#32
  else if (0x7f800000#32).toNat < ax.toNat then 0x7fc00000#32
  else if ax = 0#32 then
    (if uv.toNat < (0x80000000#32).toNat then 0xff800000#32
      else if IntF (a - f64w 0x3fe0000000000000) then odF (a - f64w 0x3fe0000000000000) else 0xff800000#32 ^^^ odF a)
  else if ux.toNat < (0x80000000#32).toNat then 0#32 else 0x7fc00000#32

/-- The model of `J_v(x)`. -/
noncomputable def jvF (fma : Bool) (HI MID : List (BitVec 64)) (v x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let uv := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  let a := extF (ExecFloat.Binary.abs v)
  if HotJ ((ux &&& 0x7fffffff#32) - 1#32) (uv &&& 0x7fffffff#32) then
    let f := jyV fma HI MID false uv ux (extF v) a (extF (ExecFloat.Binary.abs x))
    if ux.toNat < (0x80000000#32).toNat then rndF f
    else if IntF a then rndF (flF (mgF a) f) else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else ExecFloat.Binary.ofNatBits (coldJ ux uv a).toNat

/-- The model of `Y_v(x)`. -/
noncomputable def yvF (fma : Bool) (HI MID : List (BitVec 64)) (v x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let uv := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  let a := extF (ExecFloat.Binary.abs v)
  if HotJ (ux - 1#32) (uv &&& 0x7fffffff#32) then rndF (jyV fma HI MID true uv ux (extF v) a (extF x))
  else ExecFloat.Binary.ofNatBits (coldY ux uv a).toNat

def hotJIR {Γ : List Ty} (w av : Exp Γ .u32) : Exp Γ .bool :=
  .expect (.ult (.ite (.ult w (.word 0x7f7fffff#32)) av (.word 0x7fffffff#32)) (.word 0x4b800001#32)) true

/-- `IntF` and `odF`, on `[a, …]`. -/
def intIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .eq (.shl (.bits64 (.sub64 (v# 0) (.sub64 (mgIR (v# 0)) (.f64 wMagic)))) 1) (.word 0#64)
def oddIR {Γ : List Ty} : Exp (.f64 :: Γ) .u32 := .shl (.trunc (.bits64 (mgIR (v# 0)))) 31

/-- `coldJ`, on `[a, uv, ux, …]`. -/
def coldJIR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: Γ) .u32 :=
  .note (.rem "x = +-0, an infinite argument, a NaN, or |v| > 2^24: out of the domain") <|
  .let_ "ax" (.and (v# 2) (.word 0x7fffffff#32)) <|
  .let_ "av" (.and (v# 2) (.word 0x7fffffff#32)) <|
  -- [av, ax, a, uv, ux, …]
  .ite (.ult (.word 0x4b800000#32) (v# 0)) (.word 0x7fc00000#32) <|
  .ite (.ult (.word 0x7f800000#32) (v# 1)) (.word 0x7fc00000#32) <|
  .ite (.let_ "a1" (v# 2) intIR)
    (.ite (.eq (.or (v# 1) (v# 0)) (.word 0#32)) (.word 0x3f800000#32) (.and (.xor (v# 4) (v# 3)) (.let_ "a1" (v# 2) oddIR))) <|
  .ite (.eq (v# 1) (.word 0#32))
    (.ite (.ult (v# 3) (.word 0x80000000#32)) (.word 0#32)
      (.xor (.word 0x7f800000#32) (.let_ "ah" (.sub64 (v# 2) (.f64 0x3fe0000000000000)) oddIR))) <|
  .ite (.ult (v# 4) (.word 0x80000000#32)) (.word 0#32) (.word 0x7fc00000#32)

/-- `coldY`, on `[a, uv, ux, …]`. -/
def coldYIR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: Γ) .u32 :=
  .note (.rem "x <= 0, an infinite argument, a NaN, or |v| > 2^24: out of the domain") <|
  .let_ "ax" (.and (v# 2) (.word 0x7fffffff#32)) <|
  .let_ "av" (.and (v# 2) (.word 0x7fffffff#32)) <|
  .ite (.ult (.word 0x4b800000#32) (v# 0)) (.word 0x7fc00000#32) <|
  .ite (.ult (.word 0x7f800000#32) (v# 1)) (.word 0x7fc00000#32) <|
  .ite (.eq (v# 1) (.word 0#32))
    (.ite (.ult (v# 3) (.word 0x80000000#32)) (.word 0xff800000#32) <|
      .let_ "ah" (.sub64 (v# 2) (.f64 0x3fe0000000000000)) <|
      .ite intIR oddIR (.xor (.word 0xff800000#32) (.let_ "a1" (v# 3) oddIR))) <|
  .ite (.ult (v# 4) (.word 0x80000000#32)) (.word 0#32) (.word 0x7fc00000#32)

theorem coldJIR_eval {Γ : List Ty} (ux uv : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    (coldJIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons uv (.cons ux ρ))) = coldJ ux uv a := by
  unfold coldJIR coldJ intIR oddIR
  simp only [Exp.evalM, Env.get, mgIR, decide_eq_true_eq]
  rfl

theorem coldYIR_eval {Γ : List Ty} (ux uv : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    (coldYIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons uv (.cons ux ρ))) = coldY ux uv a := by
  unfold coldYIR coldY intIR oddIR
  simp only [Exp.evalM, Env.get, mgIR, decide_eq_true_eq]
  rfl

/-- The program of `J_v(x)`. -/
def jvFn (n : Nms) (fma : Bool) (HI MID : List (BitVec 64)) (name : String) : Fn2 := ⟨name,
  -- [x, v]
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "uv" (.bits (v# 2)) <|
  .let_ "a" (.ext (.abs (v# 3))) <|
  -- [a, uv, ux, x, v]
  .ite (hotJIR (.isub (.and (v# 2) (.word 0x7fffffff#32)) (.word 1#32)) (.and (v# 1) (.word 0x7fffffff#32)))
    (.let_ "f" (.let_ "ux1" (v# 2) (.let_ "uv1" (v# 2) (.let_ "vd" (.ext (v# 6)) (.let_ "a1" (v# 3) (.let_ "xd" (.ext (.abs (v# 7))) (jyIR n fma HI MID false)))))) <|
     .ite (.expect (.ult (v# 3) (.word 0x80000000#32)) true) (.rnd (v# 0)) <|
     .note (.rem "x < 0: NaN if v is not an integer, otherwise the sign of an odd one") <|
     .ite (.let_ "a1" (v# 1) intIR) (.rnd (.ofBits64 (.xor (.bits64 (v# 0)) (.shl (.bits64 (mgIR (v# 1))) 63)))) (.ofBits (.word 0x7fc00000#32)))
    (.ofBits coldJIR)⟩

theorem jvFn_run (n : Nms) (fma : Bool) (HI MID : List (BitVec 64)) (name : String) (v x : Binary32) :
    (jvFn n fma HI MID name).run v x = jvF fma HI MID v x := by
  rw [Fn2.run, Exp.eval, ← Exp.evalM_nearest]
  unfold jvFn jvF hotJIR intIR
  simp only [Exp.evalM, Env.get, mgIR, jyIR_eval, coldJIR_eval, decide_eq_true_eq]
  rfl

/-- The program of `Y_v(x)`. -/
def yvFn (n : Nms) (fma : Bool) (HI MID : List (BitVec 64)) (name : String) : Fn2 := ⟨name,
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "uv" (.bits (v# 2)) <|
  .let_ "a" (.ext (.abs (v# 3))) <|
  .ite (hotJIR (.isub (v# 2) (.word 1#32)) (.and (v# 1) (.word 0x7fffffff#32)))
    (.rnd (.let_ "ux1" (v# 2) (.let_ "uv1" (v# 2) (.let_ "vd" (.ext (v# 6)) (.let_ "a1" (v# 3) (.let_ "xd" (.ext (v# 7)) (jyIR n fma HI MID true)))))))
    (.ofBits coldYIR)⟩

theorem yvFn_run (n : Nms) (fma : Bool) (HI MID : List (BitVec 64)) (name : String) (v x : Binary32) :
    (yvFn n fma HI MID name).run v x = yvF fma HI MID v x := by
  rw [Fn2.run, Exp.eval, ← Exp.evalM_nearest]
  unfold yvFn yvF hotJIR
  simp only [Exp.evalM, Env.get, jyIR_eval, coldYIR_eval, decide_eq_true_eq]
  rfl

end Mathri.Special.BesselJV.F32
