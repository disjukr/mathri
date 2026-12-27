/-
The real functions the complex programs of the directed modes call, as one structure: for each, a
program that is faithful when every operation rounds in a directed mode. The C calls them by their public
names `mathri_<func>_p0`, which keep this promise in every rounding mode on every target, so that a
theorem given for any `RealsM` holds of what runs. Some programs of round-to-nearest call the same
names; there the model runs the programs of that mode (`sinN`, …).
-/
module

public import Mathri.Promise.Alt64
public import Mathri.F64.Result
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Mathri.IR

/-- The rounding modes of C other than round-to-nearest. -/
def Mode.Dir (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

theorem Mode.Dir.inC {m : Mode} (h : m.Dir) : m.InC := .inr h

theorem Mode.Dir.ne {m : Mode} (h : m.Dir) : m ≠ .nearest := by
  rcases h with rfl | rfl | rfl <;> decide

end Mathri.IR

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp)

/-- `w` is finite and within an ulp of `v`. -/
def Faith (w : Binary64) (v : ℝ) : Prop := Fin64 w ∧ |val w - v| ≤ ulp v

/-- `f` is faithful to `F` in the directed modes where `P` holds. -/
def FaithM (f : Fn1D) (F : ℝ → ℝ) (P : ℝ → Prop) : Prop :=
  ∀ m : Mode, m.Dir → ∀ x : Binary64, Fin64 x → P (val x) → Faith (f.runM m x) (F (val x))

/-- `f` is faithful to `F` in round-to-nearest where `P` holds. -/
def FaithN (f : Fn1D) (F : ℝ → ℝ) (P : ℝ → Prop) : Prop :=
  ∀ x : Binary64, Fin64 x → P (val x) → Faith (f.runM .nearest x) (F (val x))

structure RealsM where
  sin : Fn1D
  cos : Fn1D
  sinh : Fn1D
  cosh : Fn1D
  exp : Fn1D
  sin_ok : FaithM sin Real.sin fun _ => True
  cos_ok : FaithM cos Real.cos fun _ => True
  sinh_ok : FaithM sinh Real.sinh fun t => |Real.sinh t| < 2 ^ 1024
  cosh_ok : FaithM cosh Real.cosh fun t => Real.cosh t < 2 ^ 1024
  exp_ok : FaithM exp Real.exp fun t => t < 1024 * Real.log 2
  /-- The programs the public names run in round-to-nearest. -/
  sinN : Fn1D
  cosN : Fn1D
  sinhN : Fn1D
  sinN_ok : FaithN sinN Real.sin fun _ => True
  cosN_ok : FaithN cosN Real.cos fun _ => True
  sinhN_ok : FaithN sinhN Real.sinh fun t => |Real.sinh t| < 2 ^ 1024

end Mathri.Complex
