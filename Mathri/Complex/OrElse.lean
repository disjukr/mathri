/-
`orElse g f`: a partial program `g`, whose NaN in either part says that it does not decide, with
`f` for those arguments. The directed modes of a complex function run a program in the caller's mode
this way, with round-to-nearest's program behind it.
-/
module

public import Mathri.Complex.Basic

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats

/-- `g x y`, and `f x y` where a part of `g x y` is NaN. -/
def orElse (g f : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) :
    Binary64 × Binary64 :=
  if ExecFloat.Binary.isNaN (g x y).1 || ExecFloat.Binary.isNaN (g x y).2 then f x y else g x y

/-- Either `f`'s value, or `g`'s, with no NaN in it. -/
theorem orElse_cases (g f : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) :
    orElse g f x y = f x y ∨ orElse g f x y = g x y ∧
      ¬ ExecFloat.Binary.isNaN (g x y).1 = true ∧ ¬ ExecFloat.Binary.isNaN (g x y).2 = true := by
  unfold orElse
  cases h1 : ExecFloat.Binary.isNaN (g x y).1 <;> cases h2 : ExecFloat.Binary.isNaN (g x y).2 <;>
    simp

end Mathri.Complex
