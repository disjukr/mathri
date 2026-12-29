/-
Programs of any kind (`Mathri.Kind`) that outside round-to-nearest first try a program of the caller's mode:
the C entry `MATHRI_RM_TRY(T, f, (x, y), g, (x, y))` runs `g` in a directed mode, with no change of mode, and
returns its result unless it is NaN, undecided; then it runs `f` in round-to-nearest (`f__rn`), or, for a
correctly rounded `f`, its interval version. `g` tells itself which arguments it covers:

* `TryMode`: a program within `2^p` ulp keeps its promise in every mode of C;
* `TryDir`: for a correctly rounded one, `g` returns NaN or the exact value rounded in the mode.

They do for two arguments, and for binary32, what `Mathri.AltMode64` and `Mathri.AltDir64` do for a
binary64 program of one argument.
-/
module

public import Mathri.Promise
public import Mathri.Promise.Alt64
public import Mathri.IR.Mode64
public import Mathri.F64.Directed
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri

open FloatLib.Floats

namespace IR

/-- Run a binary64 function of two arguments in the rounding mode `m`. -/
def Fn2D.runM (f : Fn2D) (m : Mode) (x y : Binary64) : Binary64 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

/-- Run a function of a binary32 and an integer in the rounding mode `m`. -/
def Fn2N.runM (f : Fn2N) (m : Mode) (x : Binary32) (n : BitVec 64) : Binary32 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

/-- Run a function of a binary64 and an integer in the rounding mode `m`. -/
def Fn2ND.runM (f : Fn2ND) (m : Mode) (x : Binary64) (n : BitVec 64) : Binary64 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

theorem Fn2D.runM_nearest (f : Fn2D) (x y : Binary64) : f.runM .nearest x y = f.run x y :=
  Exp.evalM_nearest _ _ _

theorem Fn2N.runM_nearest (f : Fn2N) (x : Binary32) (n : BitVec 64) : f.runM .nearest x n = f.run x n :=
  Exp.evalM_nearest _ _ _

theorem Fn2ND.runM_nearest (f : Fn2ND) (x : Binary64) (n : BitVec 64) :
    f.runM .nearest x n = f.run x n :=
  Exp.evalM_nearest _ _ _

end IR

namespace Kind

/-- The arguments of a program, together. -/
def Dom : {Fn : Type} → Kind Fn → Type
  | _, .f32 => Binary32
  | _, .f64 => Binary64
  | _, .f32x2 => Binary32 × Binary32
  | _, .f64x2 => Binary64 × Binary64
  | _, .f32n => Binary32 × BitVec 64
  | _, .f64n => Binary64 × BitVec 64
  | _, .f32x3 => Binary32 × Binary32 × Binary32
  | _, .f64x3 => Binary64 × Binary64 × Binary64

/-- Its result. -/
def Out : {Fn : Type} → Kind Fn → Type
  | _, .f32 | _, .f32x2 | _, .f32n | _, .f32x3 => Binary32
  | _, .f64 | _, .f64x2 | _, .f64n | _, .f64x3 => Binary64

/-- The program in round-to-nearest. -/
def runD : {Fn : Type} → (k : Kind Fn) → Fn → k.Dom → k.Out
  | _, .f32, f, x => f.run x
  | _, .f64, f, x => f.run x
  | _, .f32x2, f, d => f.run d.1 d.2
  | _, .f64x2, f, d => f.run d.1 d.2
  | _, .f32n, f, d => f.run d.1 d.2
  | _, .f64n, f, d => f.run d.1 d.2
  | _, .f32x3, f, d => f.run d.1 d.2.1 d.2.2
  | _, .f64x3, f, d => f.run d.1 d.2.1 d.2.2

/-- The program in the mode `m`. -/
def runMD : {Fn : Type} → (k : Kind Fn) → Fn → IR.Mode → k.Dom → k.Out
  | _, .f32, f, m, x => f.runM m x
  | _, .f64, f, m, x => f.runM m x
  | _, .f32x2, f, m, d => f.runM m d.1 d.2
  | _, .f64x2, f, m, d => f.runM m d.1 d.2
  | _, .f32n, f, m, d => f.runM m d.1 d.2
  | _, .f64n, f, m, d => f.runM m d.1 d.2
  | _, .f32x3, f, m, d => f.runM m d.1 d.2.1 d.2.2
  | _, .f64x3, f, m, d => f.runM m d.1 d.2.1 d.2.2

/-- Whether the program's run fails (`IR.Exp.failsP`). -/
def failsD : {Fn : Type} → (k : Kind Fn) → Fn → k.Dom → Bool
  | _, .f32, f, x => f.fails x
  | _, .f64, f, x => f.fails x
  | _, .f32x2, f, d => f.fails d.1 d.2
  | _, .f64x2, f, d => f.fails d.1 d.2
  | _, .f32n, f, d => f.fails d.1 d.2
  | _, .f64n, f, d => f.fails d.1 d.2
  | _, .f32x3, f, d => f.fails d.1 d.2.1 d.2.2
  | _, .f64x3, f, d => f.fails d.1 d.2.1 d.2.2

/-- Whether a result is NaN: the C's `y != y`. -/
def isNaN : {Fn : Type} → (k : Kind Fn) → k.Out → Bool
  | _, .f32, y | _, .f32x2, y | _, .f32n, y | _, .f32x3, y => ExecFloat.Binary.isNaN (show Binary32 from y)
  | _, .f64, y | _, .f64x2, y | _, .f64n, y | _, .f64x3, y => ExecFloat.Binary.isNaN (show Binary64 from y)

/-- The real arguments of a function: `ℝ`, `ℝ × ℝ`, `ℝ × ℤ` or `ℝ × ℝ × ℝ`. -/
def Arg : {Fn : Type} → Kind Fn → Type
  | _, .f32 | _, .f64 => ℝ
  | _, .f32x2 | _, .f64x2 => ℝ × ℝ
  | _, .f32n | _, .f64n => ℝ × ℤ
  | _, .f32x3 | _, .f64x3 => ℝ × ℝ × ℝ

/-- The exact values of the arguments. -/
noncomputable def arg : {Fn : Type} → (k : Kind Fn) → k.Dom → k.Arg
  | _, .f32, x => F32.val x
  | _, .f64, x => F64.val x
  | _, .f32x2, d => (F32.val d.1, F32.val d.2)
  | _, .f64x2, d => (F64.val d.1, F64.val d.2)
  | _, .f32n, d => (F32.val d.1, d.2.toInt)
  | _, .f64n, d => (F64.val d.1, d.2.toInt)
  | _, .f32x3, d => (F32.val d.1, F32.val d.2.1, F32.val d.2.2)
  | _, .f64x3, d => (F64.val d.1, F64.val d.2.1, F64.val d.2.2)

/-- Whether the arguments are finite. -/
def FinD : {Fn : Type} → (k : Kind Fn) → k.Dom → Prop
  | _, .f32, x => F32.Fin32 x
  | _, .f64, x => F64.Fin64 x
  | _, .f32x2, d => F32.Fin32 d.1 ∧ F32.Fin32 d.2
  | _, .f64x2, d => F64.Fin64 d.1 ∧ F64.Fin64 d.2
  | _, .f32n, d => F32.Fin32 d.1
  | _, .f64n, d => F64.Fin64 d.1
  | _, .f32x3, d => F32.Fin32 d.1 ∧ F32.Fin32 d.2.1 ∧ F32.Fin32 d.2.2
  | _, .f64x3, d => F64.Fin64 d.1 ∧ F64.Fin64 d.2.1 ∧ F64.Fin64 d.2.2

/-- The result `y` is `v` rounded in the mode `m`. -/
def IsRoundD : {Fn : Type} → (k : Kind Fn) → IR.Mode → ℝ → k.Out → Prop
  | _, .f32, m, v, y | _, .f32x2, m, v, y | _, .f32n, m, v, y | _, .f32x3, m, v, y => F32.IsRound m v y
  | _, .f64, m, v, y | _, .f64x2, m, v, y | _, .f64n, m, v, y | _, .f64x3, m, v, y => F64.IsRound m v y

/-- What `f` does behind `MATHRI_RM_TRY(T, f, args, g, args)` in the mode `m`. -/
def runTry {Fn : Type} (k : Kind Fn) (f g : Fn) (m : IR.Mode) (d : k.Dom) : k.Out :=
  if m ≠ .nearest ∧ k.isNaN (k.runMD g m d) = false then k.runMD g m d else k.runD f d

end Kind

/-- A program that keeps its promise in every rounding mode of C by trying `alt` in the caller's mode
outside round-to-nearest, and running itself in round-to-nearest where `alt` returns NaN. On those
arguments `alt` must raise no flag but inexact. A run fails only where `impl` does: `alt` has no `fail`
node. -/
structure TryMode where
  {Fn : Type}
  F : Family Fn
  /-- The promise, of the results and the runs that fail. -/
  onRun : (F.progs.Dom → F.progs.Out) → (F.progs.Dom → Bool) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun (F.progs.runD f) (F.progs.failsD f) a
  impl : Impl F
  /-- The program of the caller's mode: printed hidden and guard-free, `MATHRI_IMPL_ALT`. -/
  alt : Fn
  anyMode : ∀ m : IR.Mode, m.InC → onRun (F.progs.runTry impl.fn alt m) (F.progs.failsD impl.fn) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- A program of the caller's mode for the directed roundings of `F` on `dom`: NaN, or `F` rounded in the
mode. Where it returns NaN it must raise no flag but inexact. -/
structure TryDir where
  {Fn : Type}
  k : Kind Fn
  /-- The family of `Mathri.Dir64Of2`, … whose cold path takes the arguments `alt` leaves. -/
  func : String
  F : Erased (k.Arg → ℝ)
  dom : k.Arg → Prop
  /-- Printed hidden and guard-free, `mathri_<func>_cr_any`. -/
  alt : Fn
  anyMode : ∀ m : IR.Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ d : k.Dom,
    k.isNaN (k.runMD alt m d) = true ∨
      (k.FinD d ∧ dom (k.arg d) ∧ k.IsRoundD m (F.out (k.arg d)) (k.runMD alt m d))
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

end Mathri
