/-
`Mathri.TryIn` for a family that can fail (`InFamily.mayFail`: `pow_in`, `compoundn_in`), whose promise
says where a run does not fail: the C runs `g`, which never fails, and returns its ends unless the lower one
is NaN, undecided; then it runs `f` in round-to-nearest, with its failures.
-/
module

public import Mathri.Promise.TryIn
public import Mathri.IR.IntervalN

@[expose] public section

namespace Mathri

open FloatLib.Floats

namespace InKind

/-- Whether a run fails, as a function of the arguments. -/
def FailTy : {Fn : Type} → InKind Fn → Type
  | _, .f32 => Binary32 → Bool
  | _, .f32x2 => Binary32 → Binary32 → Bool
  | _, .f64x2 => Binary64 → Binary64 → Bool
  | _, .f64 => Binary64 → Bool
  | _, .f32n => Binary32 → BitVec 64 → Bool
  | _, .f64n => Binary64 → BitVec 64 → Bool
  | _, .f32x3 => Binary32 → Binary32 → Binary32 → Bool

/-- Whether a run of a program fails. -/
def failsOf : {Fn : Type} → (k : InKind Fn) → Fn → k.FailTy
  | _, .f32, f => f.fails
  | _, .f32x2, f => f.fails
  | _, .f64x2, f => f.fails
  | _, .f64, f => f.fails
  | _, .f32n, f => fun x n => f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))
  | _, .f64n, f => f.fails
  | _, .f32x3, f => f.fails

/-- Where a run of `InKind.orElse g f` fails: where `g` is undecided and `f` fails. -/
def failElse : {Fn : Type} → (k : InKind Fn) → k.RunTy → k.FailTy → k.FailTy
  | _, .f32, g, f => fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else false
  | _, .f64, g, f => fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else false
  | _, .f32x2, g, f => fun x y => if ExecFloat.Binary.isNaN (g x y).1 then f x y else false
  | _, .f64x2, g, f => fun x y => if ExecFloat.Binary.isNaN (g x y).1 then f x y else false
  | _, .f32n, g, f => fun x n => if ExecFloat.Binary.isNaN (g x n).1 then f x n else false
  | _, .f64n, g, f => fun x n => if ExecFloat.Binary.isNaN (g x n).1 then f x n else false
  | _, .f32x3, g, f => fun x y z => if ExecFloat.Binary.isNaN (g x y z).1 then f x y z else false

end InKind

/-- As `Mathri.TryIn`, for a family whose promise speaks of failures. -/
structure TryInF where
  {Fn : Type}
  F : InFamily Fn
  onRun : F.progs.RunTy → F.progs.FailTy → Prop
  promise_iff : ∀ f, F.promise f ↔ onRun (F.progs.runM .nearest f) (F.progs.failsOf f)
  /-- Its name is the public one, `mathri_<func>_in`; it is printed hidden and guard-free as
  `mathri_<func>_in_any`. It does not fail. -/
  fn : Fn
  /-- Whatever interval version takes the arguments that `fn` leaves, the two together keep the promise. -/
  anyMode : ∀ (m : IR.Mode) (f : F.progs.RunTy) (fl : F.progs.FailTy), onRun f fl →
    onRun (F.progs.orElse (F.progs.runM m fn) f) (F.progs.failElse (F.progs.runM m fn) fl)
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

end Mathri
