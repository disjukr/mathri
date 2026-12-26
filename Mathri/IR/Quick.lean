/-
A second fast path for the inputs whose result is trivial.

A program tests first whether its fast path takes `x`. Over all magnitudes most `x` are outside of it, and
most of those have a result that one operation gives: `e^x` is `1 + x`, an overflow or an underflow. The slow
path tells them apart by branches that no predictor learns. `Exp.quick q` puts `q` in front of the slow path:
where `q.cond` holds, `q.val`, which chooses its operands by selects. The fast path stays as it was.

`Exp.quick_evalM`: the new program returns what the old one does, or `q.val` where `q.cond` holds. A promise
that both keep is thus kept, whatever the program and its accuracy.
-/
module

public import Mathri.IR.Mode64
public import Mathri.IR.Rename
import Mathri.IR.RenameMode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- The trivial results of a function with the parameters `Δ`: on the inputs where `cond` holds, `val`. -/
structure Quick (Δ : List Ty) (t : Ty) where
  cond : Exp Δ .bool
  val : Exp Δ t

/-- `e` with `q` in front of the slow path, which is the second arm of the first choice of `e`; `r` finds the
parameters among the bindings around `e`. -/
def Exp.quick {Δ : List Ty} : {Γ : List Ty} → {t : Ty} → Quick Δ t → Ren Δ Γ → Exp Γ t → Exp Γ t
  | _, _, q, r, .let_ nm e b => .let_ nm e (b.quick q fun v => .succ (r v))
  | _, _, q, r, .note n e => .note n (e.quick q r)
  | _, _, q, r, .ite c a b => .ite c a (.ite (q.cond.rename r) (q.val.rename r) b)
  | _, _, _, _, e => e

/-- **`e.quick q` returns what `e` does, or `q.val` where `q.cond` holds**, in every rounding mode. -/
theorem Exp.quick_evalM (m : Mode) (pool : Nat → Binary32) {Δ : List Ty} {t : Ty} (q : Quick Δ t)
    (ρ : Env Δ) {Γ : List Ty} (e : Exp Γ t) :
    ∀ (r : Ren Δ Γ) (σ : Env Γ), Ren.Agree r ρ σ →
      (e.quick q r).evalM m pool σ = e.evalM m pool σ ∨
        q.cond.evalM m pool ρ = true ∧ (e.quick q r).evalM m pool σ = q.val.evalM m pool ρ := by
  induction e with
  | let_ nm e b _ ihb =>
    intro r σ h
    simp only [Exp.quick, Exp.evalM]
    exact ihb q _ _ fun v => h v
  | note n e ih =>
    intro r σ h
    simp only [Exp.quick, Exp.evalM]
    exact ih q r σ h
  | ite c a b _ _ _ =>
    intro r σ h
    simp only [Exp.quick, Exp.evalM, Exp.rename_evalM m pool _ r ρ σ h]
    split
    · exact .inl rfl
    · split
      · exact .inr ⟨‹_›, rfl⟩
      · exact .inl rfl
  | _ => intro r σ h; exact .inl rfl

/-- `e.quick q` with `c'` for the first test: for a fast path that takes the small `x` as well, whose own test
would tell small from large, which no predictor learns. `c'` leaves the small ones to `q`. -/
def Exp.quickAt {Δ : List Ty} (c' : Exp Δ .bool) : {Γ : List Ty} → {t : Ty} → Quick Δ t → Ren Δ Γ →
    Exp Γ t → Exp Γ t
  | _, _, q, r, .let_ nm e b => .let_ nm e (quickAt c' q (fun v => .succ (r v)) b)
  | _, _, q, r, .note n e => .note n (quickAt c' q r e)
  | _, _, q, r, .ite _ a b => .ite (.expect (c'.rename r) true) a (.ite (q.cond.rename r) (q.val.rename r) b)
  | _, _, _, _, e => e

/-- What the first test of a program, the one that `Exp.quickAt` replaces, gives. -/
def Exp.testM (m : Mode) (pool : Nat → Binary32) : {Γ : List Ty} → {t : Ty} → Exp Γ t → Env Γ → Option Bool
  | _, _, .let_ _ e b, ρ => b.testM m pool (.cons (e.evalM m pool ρ) ρ)
  | _, _, .note _ e, ρ => e.testM m pool ρ
  | _, _, .ite c _ _, ρ => some (c.evalM m pool ρ)
  | _, _, _, _ => none

/-- **`Exp.quickAt c' q` of `e` returns what `e` does, or `q.val` where `q.cond` holds**, if `c'` holds only
where the first test of `e` does (`v`), and `q` takes the inputs that `c'` keeps from the fast path. -/
theorem Exp.quickAt_evalM (m : Mode) (pool : Nat → Binary32) {Δ : List Ty} {t : Ty} (c' : Exp Δ .bool)
    (q : Quick Δ t) (ρ : Env Δ) {v : Bool} (h1 : c'.evalM m pool ρ = true → v = true)
    (h2 : c'.evalM m pool ρ = false → v = true → q.cond.evalM m pool ρ = true) {Γ : List Ty} (e : Exp Γ t) :
    ∀ (r : Ren Δ Γ) (σ : Env Γ), Ren.Agree r ρ σ → e.testM m pool σ = some v →
      (Exp.quickAt c' q r e).evalM m pool σ = e.evalM m pool σ ∨
        q.cond.evalM m pool ρ = true ∧ (Exp.quickAt c' q r e).evalM m pool σ = q.val.evalM m pool ρ := by
  induction e with
  | let_ nm e b _ ihb =>
    intro r σ h ht
    simp only [Exp.quickAt, Exp.evalM]
    exact ihb q h2 _ _ (fun v => h v) ht
  | note n e ih =>
    intro r σ h ht
    simp only [Exp.quickAt, Exp.evalM]
    exact ih q h2 r σ h ht
  | ite c a b _ _ _ =>
    intro r σ h ht
    have hc : c.evalM m pool σ = v := Option.some.inj ht
    simp only [Exp.quickAt, Exp.evalM, Exp.rename_evalM m pool _ r ρ σ h]
    rw [hc]
    cases hlv : c'.evalM m pool ρ <;> cases v <;> cases hqv : q.cond.evalM m pool ρ <;> simp_all
  | _ => intro r σ h ht; exact .inl rfl

/-! ## Functions of one argument -/

/-- A function of one binary32 with `q` in front of its slow path. -/
def Fn1.quick (f : Fn1) (q : Quick [.f32] .f32) (name : String := f.name) : Fn1 := ⟨name, f.body.quick q id⟩

/-- `Fn1.quick` with `Exp.quickAt`. -/
def Fn1.quickAt (f : Fn1) (c' : Exp [.f32] .bool) (q : Quick [.f32] .f32) (name : String := f.name) : Fn1 :=
  ⟨name, Exp.quickAt c' q id f.body⟩

/-- `g` returns what `f` does, or `q.val` where `q.cond` holds, in every mode: what the promise of `g` follows
from (`Fn1.quick_or`, `Fn1.quickAt_or`). -/
def Fn1.QuickOr (f g : Fn1) (q : Quick [.f32] .f32) : Prop :=
  ∀ (m : Mode) (x : Binary32), g.runM m x = f.runM m x ∨
    q.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ∧
      g.runM m x = q.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

theorem Fn1.quick_or (f : Fn1) (q : Quick [.f32] .f32) (name : String) : f.QuickOr (f.quick q name) q :=
  fun m _ => Exp.quick_evalM m _ q _ f.body id _ fun _ => rfl

/-- `c` is the first test of `f`, by `rfl` (`fun _ _ _ => rfl`). -/
theorem Fn1.quickAt_or (f : Fn1) {c c' : Exp [.f32] .bool} {q : Quick [.f32] .f32} (name : String)
    (ht : ∀ m pool (x : Binary32), f.body.testM m pool (.cons x .nil) = some (c.evalM m pool (.cons x .nil)))
    (h1 : ∀ m pool (x : Binary32), c'.evalM m pool (.cons x .nil) = true → c.evalM m pool (.cons x .nil) = true)
    (h2 : ∀ m pool (x : Binary32), c'.evalM m pool (.cons x .nil) = false → c.evalM m pool (.cons x .nil) = true →
      q.cond.evalM m pool (.cons x .nil) = true) :
    f.QuickOr (f.quickAt c' q name) q :=
  fun m _ => Exp.quickAt_evalM m _ c' q _ (h1 m _ _) (h2 m _ _) f.body id _ (fun _ => rfl) (ht m _ _)

/-- A function of one binary64 with `q` in front of its slow path. -/
def Fn1D.quick (f : Fn1D) (q : Quick [.f64] .f64) (name : String := f.name) : Fn1D := ⟨name, f.body.quick q id⟩

/-- `Fn1D.quick` with `Exp.quickAt`. -/
def Fn1D.quickAt (f : Fn1D) (c' : Exp [.f64] .bool) (q : Quick [.f64] .f64) (name : String := f.name) : Fn1D :=
  ⟨name, Exp.quickAt c' q id f.body⟩

/-- As `Fn1.QuickOr`. -/
def Fn1D.QuickOr (f g : Fn1D) (q : Quick [.f64] .f64) : Prop :=
  ∀ (m : Mode) (x : Binary64), g.runM m x = f.runM m x ∨
    q.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ∧
      g.runM m x = q.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

theorem Fn1D.quick_or (f : Fn1D) (q : Quick [.f64] .f64) (name : String) : f.QuickOr (f.quick q name) q :=
  fun m _ => Exp.quick_evalM m _ q _ f.body id _ fun _ => rfl

/-- `c` is the first test of `f`, by `rfl` (`fun _ _ _ => rfl`). -/
theorem Fn1D.quickAt_or (f : Fn1D) {c c' : Exp [.f64] .bool} {q : Quick [.f64] .f64} (name : String)
    (ht : ∀ m pool (x : Binary64), f.body.testM m pool (.cons x .nil) = some (c.evalM m pool (.cons x .nil)))
    (h1 : ∀ m pool (x : Binary64), c'.evalM m pool (.cons x .nil) = true → c.evalM m pool (.cons x .nil) = true)
    (h2 : ∀ m pool (x : Binary64), c'.evalM m pool (.cons x .nil) = false → c.evalM m pool (.cons x .nil) = true →
      q.cond.evalM m pool (.cons x .nil) = true) :
    f.QuickOr (f.quickAt c' q name) q :=
  fun m _ => Exp.quickAt_evalM m _ c' q _ (h1 m _ _) (h2 m _ _) f.body id _ (fun _ => rfl) (ht m _ _)

/-! ## Functions of two arguments (`y` is variable 0, `x` variable 1) -/

/-- As `Fn1.quick`. -/
def Fn2.quick (f : Fn2) (q : Quick [.f32, .f32] .f32) (name : String := f.name) : Fn2 := ⟨name, f.body.quick q id⟩

/-- As `Fn1.QuickOr`. -/
def Fn2.QuickOr (f g : Fn2) (q : Quick [.f32, .f32] .f32) : Prop :=
  ∀ (m : Mode) (x y : Binary32), g.runM m x y = f.runM m x y ∨
    q.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true ∧
      g.runM m x y = q.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

theorem Fn2.quick_or (f : Fn2) (q : Quick [.f32, .f32] .f32) (name : String) : f.QuickOr (f.quick q name) q :=
  fun m _ _ => Exp.quick_evalM m _ q _ f.body id _ fun _ => rfl

/-- As `Fn1.quick`. -/
def Fn2D.quick (f : Fn2D) (q : Quick [.f64, .f64] .f64) (name : String := f.name) : Fn2D := ⟨name, f.body.quick q id⟩

/-- As `Fn1.QuickOr`, in round-to-nearest, where the programs of this kind run. -/
def Fn2D.QuickOr (f g : Fn2D) (q : Quick [.f64, .f64] .f64) : Prop :=
  ∀ x y : Binary64, g.run x y = f.run x y ∨
    q.cond.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true ∧
      g.run x y = q.val.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

theorem Fn2D.quick_or (f : Fn2D) (q : Quick [.f64, .f64] .f64) (name : String) : f.QuickOr (f.quick q name) q := by
  intro x y
  have h := Exp.quick_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) q (.cons y (.cons x .nil)) f.body id
    _ fun _ => rfl
  rw [Exp.evalM_nearest, Exp.evalM_nearest] at h
  exact h

end Mathri.IR
