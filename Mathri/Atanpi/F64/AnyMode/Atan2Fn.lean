/-
**The binary64 `atan2pi` in every rounding mode.** Where `|y/x|` is huge, or tiny with `x < 0`,
`atan2pi` is within `2^-60` of `±1/2` or `±1`, and the sum of that and `±2^-1074` rounds as it
does; elsewhere the double-double of `atan2` (`Mathri.Atan2.F64.AnyMode.aoHL`) is multiplied by
`1/π` (`ivMul`). Zeros, infinities, NaNs and the inputs `aoBad` marks give NaN, undecided.
* `a2F` is faithful where it is not NaN: the directed modes of every `_pN` (`Mathri.TryMode`);
* `a2CR` is rounded in the mode where it is not NaN: those of `_cr` (`Mathri.TryDir`).
-/
module

public import Mathri.Atan2.F64.AnyMode.Fn
public import Mathri.Atanpi.F64.AnyMode.Mul

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `61·2^52`: words that far apart are a factor `2^60` apart. -/
def wA2Gap : BitVec 64 := 0x03d0000000000000#64

/-- Whether `atan2pi y x` is next to `±1/2` or `±1`. -/
noncomputable def a2FarC (y x : Binary64) : Bool :=
  (aoSw y x || aoNeg x) && decide (wA2Gap.toNat < (aoWd y x - aoWn y x).toNat)

/-- `±1/2` or `±1`, moved by `±2^-1074`. -/
noncomputable def a2Far (m : Mode) (y x : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (.ofNatBits ((if aoSw y x = true then 0x3fe0000000000000#64 else 0x3ff0000000000000#64) ^^^
      (bits64 y &&& 0x8000000000000000#64)).toNat)
    (.ofNatBits ((if aoSw y x = true then
        (if aoNeg x = true then 1#64 else 0x8000000000000001#64)
      else 0x8000000000000001#64) ^^^ (bits64 y &&& 0x8000000000000000#64)).toNat) m

/-- The function with the ending `e` of the double-double. -/
noncomputable def a2G (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (y x : Binary64) :
    Binary64 :=
  if aoOk x = true then
    if aoOk y = true then
      if a2FarC y x = true then a2Far m y x
      else if (aoBad m y x).toNat < (1#64).toNat then
        e m (ivMul m (aoHL m y x).1 (aoHL m y x).2).1 (ivMul m (aoHL m y x).1 (aoHL m y x).2).2
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The faithful function, or NaN. -/
noncomputable def a2F : Mode → Binary64 → Binary64 → Binary64 := a2G fixDD

/-- The rounded function, or NaN. -/
noncomputable def a2CR : Mode → Binary64 → Binary64 → Binary64 :=
  a2G fun m => zivDD m (ExecFloat.Binary.ofNatBits wIvE)

/-! ## The programs -/

/-- `a2Far`, on `[gap, wd, wn, neg, sw, wy, wx, x, y]`. -/
def a2FarIR : Exp [.bool, .u64, .u64, .bool, .bool, .u64, .u64, .f64, .f64] .f64 :=
  .note (.rem "atan2pi is +-1/2 or +-1 moved by less than 2^-60: the sum rounds as it does.") <|
    .add64 (.ofBits64 (.xor (.ite (v# 4) (.word 0x3fe0000000000000#64)
          (.word 0x3ff0000000000000#64))
        (.and (.bits64 (v# 8)) (.word 0x8000000000000000#64))))
      (.ofBits64 (.xor (.ite (v# 4) (.ite (v# 3) (.word 1#64) (.word 0x8000000000000001#64))
          (.word 0x8000000000000001#64))
        (.and (.bits64 (v# 8)) (.word 0x8000000000000000#64))))

theorem a2FarIR_evalM (m : Mode) (pool : Nat → Binary32) (y x : Binary64) (g : Bool)
    (a b c d : BitVec 64) :
    a2FarIR.evalM m pool (.cons g (.cons a (.cons b (.cons (aoNeg x) (.cons (aoSw y x)
      (.cons c (.cons d (.cons x (.cons y .nil))))))))) = a2Far m y x := by
  simp only [a2FarIR, Exp.evalM, Env.get, a2Far, bits64]

/-- The arm of the kernel, on `[x, y]`, with the ending `e`. -/
def a2MainIR (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64, .f64] .f64 :=
  aoCall (v# 1) (v# 0)
    (.let_ "r" (.unpack (ts := [.f64, .f64]) (names := ["p", "s"]) ivMulIR e)
      (.ite (.expect (.ult (v# 3) (.word 1#64)) true) (v# 0)
        (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The choice of the arm, on `[x, y]`. -/
def a2SelIR (name : String) (main : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .let_ "wx" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "sw" (.ult (v# 1) (v# 0))
  (.let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 3)))
  (.let_ "wn" (.ite (v# 1) (v# 3) (v# 2))
  (.let_ "wd" (.ite (v# 2) (v# 3) (v# 4))
    (.let_ "gap" (.ult (.word 0x03d0000000000000#64) (.isub (v# 0) (v# 1)))
    (.ite (.expect (.ite (v# 4) (v# 0) (.ite (v# 3) (v# 0) (.bconst false))) false)
      a2FarIR
      (.call (ps := [.f64, .f64]) (params := ["y", "x"]) name .hot main
        (.tcons (v# 8) (.tcons (v# 7) .tnil))))))))))

/-- The program around `main`, on `[x, y]`. -/
def a2IR (name : String) (main : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "In the caller's rounding mode; NaN, undecided, for a zero, an infinity or a NaN.") <|
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x7fefffffffffffff#64)) true)
    (.ite (.expect (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
        (.word 0x7fefffffffffffff#64)) true)
      (a2SelIR name main)
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))

private theorem a2Sel_evalM (name : String) (main : Exp [.f64, .f64] .f64) (m : Mode)
    (pool : Nat → Binary32)
    (y x r : Binary64) (h : main.evalM m pool (.cons x (.cons y .nil)) = r) :
    (a2SelIR name main).evalM m pool (.cons x (.cons y .nil)) =
      if a2FarC y x = true then a2Far m y x else r := by
  unfold a2SelIR
  have e : ∀ a b : Bool, (if a = true then b else if aoNeg x = true then b else false) =
      ((a || aoNeg x) && b) := by
    intro a b; cases a <;> cases b <;> cases aoNeg x <;> rfl
  have sw : decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat <
      (bits64 y &&& 0x7fffffffffffffff#64).toNat) = aoSw y x := rfl
  have neg : decide ((0x7fffffffffffffff#64).toNat < (bits64 x).toNat) = aoNeg x := rfl
  have far := a2FarIR_evalM m pool y x
  simp only [bits64] at far sw neg
  simp only [Exp.evalM, Env.get]
  simp only [sw, neg, e]
  have c : ∀ b : Bool, (b && decide (wA2Gap.toNat <
      ((if b = true then absW y else absW x) - (if b = true then absW x else absW y)).toNat)) =
      (b && decide (wA2Gap.toNat <
      ((if b = true then absW y else absW x) - (if b = true then absW x else absW y)).toNat)) :=
    fun _ => rfl
  unfold a2FarC aoWd aoWn wA2Gap absW bits64 at *
  by_cases hf : (((aoSw y x || aoNeg x) && decide ((0x03d0000000000000#64).toNat <
      ((if aoSw y x = true then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&&
          0x7fffffffffffffff#64 else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
          0x7fffffffffffffff#64) -
        (if aoSw y x = true then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
          0x7fffffffffffffff#64 else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&&
          0x7fffffffffffffff#64)).toNat)) = true)
  · rw [ite_eq_left hf, ite_eq_left hf]
    exact far ..
  · rw [ite_eq_right hf, ite_eq_right hf]
    exact h

theorem a2IR_evalM (name : String) (main : Exp [.f64, .f64] .f64)
    (e : Mode → Binary64 → Binary64 → Binary64)
    (m : Mode) (pool : Nat → Binary32) (y x : Binary64)
    (h : main.evalM m pool (.cons x (.cons y .nil)) =
      if (aoBad m y x).toNat < (1#64).toNat then
        e m (ivMul m (aoHL m y x).1 (aoHL m y x).2).1 (ivMul m (aoHL m y x).1 (aoHL m y x).2).2
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) :
    (a2IR name main).evalM m pool (.cons x (.cons y .nil)) = a2G e m y x := by
  unfold a2IR a2G aoOk absW
  simp only [Exp.evalM, Env.get, a2Sel_evalM name main m pool y x _ h, decide_eq_true_eq]

theorem a2MainIR_evalM (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64)
    (f : Mode → Binary64 → Binary64 → Binary64)
    (he : ∀ (Γ : List Ty) (m : Mode) (pool : Nat → Binary32) (s p : Binary64) (ρ : Env Γ),
      (e (Γ := Γ)).evalM m pool (.cons s (.cons p ρ)) = f m p s)
    (m : Mode) (pool : Nat → Binary32) (y x : Binary64) :
    (a2MainIR e).evalM m pool (.cons x (.cons y .nil)) =
      if (aoBad m y x).toNat < (1#64).toNat then
        f m (ivMul m (aoHL m y x).1 (aoHL m y x).2).1 (ivMul m (aoHL m y x).1 (aoHL m y x).2).2
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold a2MainIR
  rw [aoCall_evalM]
  simp only [Exp.evalM, Env.get, ivMulIR_evalM, Env.pushT, List.reverseAux, he, decide_eq_true_eq]

/-- The faithful program. -/
def a2Fn : Fn2D := ⟨"mathri_atan2pi_p0_any", a2IR "atan2pi_main" (a2MainIR fixDDIR)⟩

theorem a2Fn_runM (m : Mode) (y x : Binary64) : a2Fn.runM m y x = a2F m y x :=
  a2IR_evalM _ _ fixDD m _ y x (a2MainIR_evalM _ fixDD
    (fun _ m pool s p ρ => by simp only [fixDDIR_evalM]) m _ y x)

/-- The rounded program. -/
def a2CRFn : Fn2D := ⟨"mathri_atan2pi_cr_any", a2IR "atan2pi_cr_main" (a2MainIR (zivDDIR wIvE))⟩

theorem a2CRFn_runM (m : Mode) (y x : Binary64) : a2CRFn.runM m y x = a2CR m y x :=
  a2IR_evalM _ _ (fun m => zivDD m (ExecFloat.Binary.ofNatBits wIvE)) m _ y x (a2MainIR_evalM _
    (fun m => zivDD m (ExecFloat.Binary.ofNatBits wIvE))
    (fun _ m pool s p ρ => by simp only [zivDDIR_evalM]) m _ y x)

end Mathri.Atanpi.F64.AnyMode
