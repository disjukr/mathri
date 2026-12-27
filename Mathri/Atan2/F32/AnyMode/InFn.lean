/-
The ends of `atan2f` (and, with `pi`, of `atan2pif`) in any rounding mode, or NaN ends: on finite
`y ≠ 0`, `x ≠ 0`, the angle `t ± e` of `Mathri.Atan2.F32.AnyMode.CrFn` and the binary32 cell of
`[t - d, t + d]`, `d = 2^-45 t + e`, read on the words (`Mathri.F32.cwIR`). `atan2pif` is `[v, v]`
at `|y| = |x|`, and next to `1/2` and `1` takes the cell of the side of the value. NaN leaves the
rest to the program of round-to-nearest.

`inFn_runM` is what the program computes, `InSpec` its result.
-/
module

public import Mathri.Atan2.F32.AnyMode.CrFn
public import Mathri.F32.CellWords
public import Mathri.IR.ModeIn
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan2.F32.AnyMode.Ziv
import Mathri.F32.EndsX
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf nan32 Ends32 endsW cwIR cwM EnclX)
open Mathri.Real (atan2R)
open Mathri.Atan (wOne)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- NaN ends. -/
def nanEndsIR {Γ : List Ty} : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word 0x7fc00000#32)) (.tcons (.ofBits (.word 0x7fc00000#32)) .tnil)

/-- The cell of `[t - d, t + d]` with the sign `s`, on `[t, e, s, rep, …]`; with `pi`, next to
`1/2` and `1` the cell of `rep`. -/
def cellIR (pi : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "\nt is within 2^-47 t + e/2 of the angle: with d = 2^-45 t + e the ends are those") <|
  .note (.rem "of the binary32 cell of [t - d, t + d], if it is in one.") <|
  .let_ "d" (.add64 (.mul64 (v# 0) (.f64 wE45)) (v# 1))
  -- [d, t, e, s, rep]
  (.let_ "lo" (.sub64 (v# 1) (v# 0))
  (.let_ "hi" (.add64 (v# 2) (v# 1))
  -- [hi, lo, d, t, e, s, rep]
  (match pi with
  | false =>
    .let_ "s" (.lt64 (v# 5) (.f64 0))
      (.let_ "hb" (.bits64 (v# 1)) (.let_ "lb" (.bits64 (v# 3)) cwIR))
  | true =>
    .note (.rem "Next to 1/2 or 1, atan2pi is strictly on the side of rep, in its cell.") <|
    .let_ "near" (.lt64 (.mul64 (.sub64 (v# 3) (v# 6)) (.sub64 (v# 3) (v# 6))) (.f64 wT60))
    -- [near, hi, lo, d, t, e, s, rep]
      (.let_ "s" (.lt64 (v# 6) (.f64 0))
      (.let_ "hb" (.bits64 (.ite (v# 1) (v# 8) (v# 2)))
      (.let_ "lb" (.bits64 (.ite (v# 2) (v# 9) (v# 4))) cwIR))))))

/-- `±1/4`, `±3/4` at `|y| = |x|` when `pi`, on `[ay, ax, uy, ux, …]`; else `k`. -/
def diagInIR {Γ : List Ty} (pi : Bool)
    (k : Exp (.u32 :: .u32 :: .u32 :: .u32 :: Γ) (.tup [.f32, .f32])) :
    Exp (.u32 :: .u32 :: .u32 :: .u32 :: Γ) (.tup [.f32, .f32]) :=
  match pi with
  | false => k
  | true =>
    .note (.rem "|y| = |x|: atan2pi is +-1/4 or +-3/4, exact") <|
    .ite (.eq (v# 1) (v# 0))
      (.let_ "w" (.or (.ite (.ult (v# 3) (.word 0x80000000#32)) (.word 0x3e800000#32)
          (.word 0x3f400000#32)) (.and (v# 2) (.word 0x80000000#32)))
        (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil)))
      k

/-- The shell on `[x, y]`, as `shellIR`, for ends. -/
def inIR (nf pi : Bool) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Only finite nonzero x and y; NaN leaves the rest to the round-to-nearest
      program.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "uy" (.bits (v# 2))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
      (diagInIR pi
        (.note (.rem "\nq0 = a/b in binary64, a <= b the magnitudes |x|, |y|. inv: |y| > |x|.") <|
        .let_ "a" (.ext (.ofBits (.ite (.ult (v# 1) (v# 0)) (v# 1) (v# 0))))
        (.let_ "b" (.ext (.ofBits (.ite (.ult (v# 2) (v# 1)) (v# 1) (v# 2))))
        (.let_ "inv" (.ult (v# 3) (v# 2))
        (.let_ "q0" (.div64 (v# 2) (v# 1))
        (.let_ "xpos" (.ult (v# 7) (.word 0x80000000#32))
        (.let_ "sy" (.ite (.ult (v# 7) (.word 0x80000000#32)) (.f64 wOne) (.f64 wM1'))
        (angIR nf pi (cellIR pi)))))))))
      nanEndsIR)
    nanEndsIR))))

/-- The program. -/
def inFn (nf pi : Bool) (name : String) : Fn2I := ⟨name, inIR nf pi⟩

/-! ## The values -/

/-- The bound `t ∓ d` that the cell takes. -/
def bndM (m : Mode) (pi : Bool) (t r x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (if pi = true ∧ mul64M m (sub64M m t r) (sub64M m t r) < f64w wT60 then r else x))

/-- The value of `cellIR`. -/
def cellM (m : Mode) (pi : Bool) (t e s r : Binary64) : Ends32 :=
  cwM (bndM m pi t r (sub64M m t (dM m t e))) (bndM m pi t r (add64M m t (dM m t e)))
    (decide (s < f64w 0))

/-- The word of `±1/4`, `±3/4`. -/
def diagW (ux uy : BitVec 32) : BitVec 32 :=
  (if ux.toNat < (0x80000000#32).toNat then 0x3e800000#32 else 0x3f400000#32) |||
    (uy &&& 0x80000000#32)

/-- The model of the program. -/
def inM (nf : Bool) (m : Mode) (pi : Bool) (y x : Binary32) : Ends32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if domW ax ay then
    if pi = true ∧ ax = ay then endsW (diagW ux uy) (diagW ux uy)
    else cellM m pi (angM nf m pi ux ax ay) (errM m ux ax ay) (sgnM uy)
      (repM (decide (ux.toNat < (0x80000000#32).toNat)) (decide (ax.toNat < ay.toNat)))
  else endsW 0x7fc00000#32 0x7fc00000#32

private theorem cellIR_evalM (pi : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (t e s r : Binary64) (ρ : Env Γ) :
    (cellIR pi).evalM m pool (.cons t (.cons e (.cons s (.cons r ρ)))) = cellM m pi t e s r := by
  cases pi
  · simp only [cellIR, Exp.evalM, Env.get, Mathri.F32.cwIR_evalM]
    unfold cellM bndM dM f64w
    simp only [Bool.false_eq_true, false_and, ite_false]
  · simp only [cellIR, Exp.evalM, Env.get, Mathri.F32.cwIR_evalM]
    unfold cellM bndM dM f64w
    simp only [true_and, decide_eq_true_eq]

theorem inFn_runM (nf pi : Bool) (m : Mode) (name : String) (y x : Binary32) :
    (inFn nf pi name).runM m y x = ((inM nf m pi y x).1, (inM nf m pi y x).2.1) := by
  have key : (inIR nf pi).evalM m (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
      (.cons x (.cons y .nil)) = inM nf m pi y x := by
    cases pi
    · simp only [inIR, diagInIR, nanEndsIR, Exp.evalM, Env.get,
        angIR_evalM nf false m _ (cellIR false) (cellM m false)
          (fun t e s r ρ => cellIR_evalM false m _ t e s r ρ), decide_eq_true_eq]
      unfold inM domW angM errM qM Mathri.Atan.ofWM sgnM repM
      simp only [decide_eq_true_eq, Bool.false_eq_true, false_and, ite_false]
      rw [ite_and]
      rfl
    · simp only [inIR, diagInIR, nanEndsIR, Exp.evalM, Env.get,
        angIR_evalM nf true m _ (cellIR true) (cellM m true)
          (fun t e s r ρ => cellIR_evalM true m _ t e s r ρ), decide_eq_true_eq]
      unfold inM domW angM errM qM Mathri.Atan.ofWM diagW sgnM repM
      simp only [decide_eq_true_eq, true_and]
      rw [ite_and]
      rfl
  unfold inFn Fn2I.runM
  dsimp only
  rw [key]

end Mathri.Atan2.Any
