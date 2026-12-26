/-
The programs of `hypot` with the trivial results (`Mathri.Hypot.F64.hypotQuick`) in front of their slow paths.
Scalar code runs them before everything (`top`). The SPMD programs of `p0` and `cr`, which call the slow programs
lane by lane, have them where the fast path is not taken: in the other arm of the first test
(`Mathri.IR.Exp.quick`), and in the FMA-free programs, which test ranges one after the other, in front of every
call of the slow program (`quickCalls`). `p45` and `p49` have no slow path and keep their programs.
-/
module

public import Mathri.Hypot.F64.Quick
public import Mathri.Hypot.F64.P0.Gen
public import Mathri.Hypot.F64.P1.Gen
public import Mathri.Hypot.F64.CR.Gen
import Mathri.IR.RenameMode

@[expose] public section

namespace Mathri.Hypot.F64.QuickInst

open Mathri.IR FloatLib.Floats

/-- `e` with `q` in front of every call in a tail position; `r` finds the parameters. -/
def quickCalls {Δ : List Ty} : {Γ : List Ty} → {t : Ty} → Quick Δ t → Ren Δ Γ → Exp Γ t → Exp Γ t
  | _, _, q, r, .let_ nm e b => .let_ nm e (quickCalls q (fun v => .succ (r v)) b)
  | _, _, q, r, .note n e => .note n (quickCalls q r e)
  | _, _, q, r, .ite c a b => .ite c (quickCalls q r a) (quickCalls q r b)
  | _, _, q, r, .call nm h body args ps => .ite (q.cond.rename r) (q.val.rename r) (.call nm h body args ps)
  | _, _, _, _, e => e

/-- **`quickCalls q e` returns what `e` does, or `q.val` where `q.cond` holds.** -/
theorem quickCalls_evalM (m : Mode) (pool : Nat → Binary32) {Δ : List Ty} {t : Ty} (q : Quick Δ t)
    (ρ : Env Δ) {Γ : List Ty} (e : Exp Γ t) :
    ∀ (r : Ren Δ Γ) (σ : Env Γ), Ren.Agree r ρ σ →
      (quickCalls q r e).evalM m pool σ = e.evalM m pool σ ∨
        q.cond.evalM m pool ρ = true ∧ (quickCalls q r e).evalM m pool σ = q.val.evalM m pool ρ := by
  induction e with
  | let_ nm e b _ ihb =>
    intro r σ h
    simp only [quickCalls, Exp.evalM]
    exact ihb q _ _ fun v => h v
  | note n e ih =>
    intro r σ h
    simp only [quickCalls, Exp.evalM]
    exact ih q r σ h
  | ite c a b _ iha ihb =>
    intro r σ h
    simp only [quickCalls, Exp.evalM]
    split
    · exact iha q r σ h
    · exact ihb q r σ h
  | call nm hint body args ps _ _ =>
    intro r σ h
    simp only [quickCalls, Exp.evalM, Exp.rename_evalM m pool _ r ρ σ h]
    split
    · exact .inr ⟨‹_›, rfl⟩
    · exact .inl rfl
  | _ => intro r σ h; exact .inl rfl

/-- `e` with `s` added to the name of every function called in a tail position. A function that two programs call
gets a file of its own, and its callers save their vector registers around the call; under another name each
program has its copy. -/
def renameCalls (s : String) : {Γ : List Ty} → {t : Ty} → Exp Γ t → Exp Γ t
  | _, _, .let_ nm e b => .let_ nm e (renameCalls s b)
  | _, _, .note n e => .note n (renameCalls s e)
  | _, _, .ite c a b => .ite c (renameCalls s a) (renameCalls s b)
  | _, _, .call nm h body args ps => .call (nm ++ s) h body args ps
  | _, _, e => e

theorem renameCalls_evalM (s : String) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ σ : Env Γ, (renameCalls s e).evalM m pool σ = e.evalM m pool σ := by
  induction e with
  | let_ nm e b _ ihb => intro σ; simp only [renameCalls, Exp.evalM, ihb]
  | note n e ih => intro σ; simp only [renameCalls, Exp.evalM, ih]
  | ite c a b _ iha ihb => intro σ; simp only [renameCalls, Exp.evalM, iha, ihb]
  | _ => intro σ; rfl

/-- `f` with the trivial results in front of every call of a slow program. -/
def calls (f : Fn2D) : Fn2D := ⟨f.name, quickCalls hypotQuick id f.body⟩

/-- `f` with the trivial results before everything: a program for scalar code only, hence its name. -/
def top (f : Fn2D) : Fn2D := ⟨f.name ++ "_scalar", .ite hypotQuick.cond hypotQuick.val f.body⟩

theorem calls_or (f : Fn2D) : f.QuickOr (calls f) hypotQuick := by
  intro x y
  have h := quickCalls_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) hypotQuick
    (.cons y (.cons x .nil)) f.body id _ fun _ => rfl
  rw [Exp.evalM_nearest, Exp.evalM_nearest] at h
  exact h

private theorem ite_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (c : Exp Γ .bool)
    (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ := by
  simp only [Exp.evalM]

/-- For any `q`: with `hypotQuick` in the statement, the check of the last step would evaluate it. -/
private theorem ite_or (q : Quick [.f64, .f64] .f64) (f : Fn2D) :
    f.QuickOr ⟨f.name ++ "_scalar", .ite q.cond q.val f.body⟩ q := by
  intro x y
  have h : ∀ (m : Mode) (pool : Nat → Binary32) (ρ : Env [.f64, .f64]),
      (Exp.ite q.cond q.val f.body).evalM m pool ρ = f.body.evalM m pool ρ ∨
        q.cond.evalM m pool ρ = true ∧ (Exp.ite q.cond q.val f.body).evalM m pool ρ = q.val.evalM m pool ρ := by
    intro m pool ρ
    rw [ite_evalM]
    split
    · exact .inr ⟨‹_›, rfl⟩
    · exact .inl rfl
  have h := h .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
  rw [Exp.evalM_nearest, Exp.evalM_nearest] at h
  exact h

theorem top_or (f : Fn2D) : f.QuickOr (top f) hypotQuick := ite_or hypotQuick f

/-- `top f` with its own copy of the function that `f` calls. -/
def topOwn (f : Fn2D) : Fn2D := top ⟨f.name, renameCalls "_scalar" f.body⟩

theorem topOwn_or (f : Fn2D) : f.QuickOr (topOwn f) hypotQuick := by
  have e : ∀ x y, Fn2D.run ⟨f.name, renameCalls "_scalar" f.body⟩ x y = f.run x y := by
    intro x y
    have h := renameCalls_evalM "_scalar" .nearest (fun w => ExecFloat.Binary.ofNatBits w) f.body
      (.cons y (.cons x .nil))
    rw [Exp.evalM_nearest, Exp.evalM_nearest] at h
    exact h
  intro x y
  rw [← e x y]
  exact top_or ⟨f.name, renameCalls "_scalar" f.body⟩ x y

/-- `c` as the program `g`, correctly rounded as it is. -/
def ofCR (c : CertifiedHypotCR) (g : Fn2D) (hq : c.fn.QuickOr g hypotQuick) (thm : String) : CertifiedHypotCR :=
  ⟨g, thm, hypotQuick_sound hq (a := .cr) trivial c.sound⟩

/-- `c` as the program `g`, at the accuracy of `c`. -/
def ofPN (c : CertifiedHypot) (g : Fn2D) (hq : c.fn.QuickOr g hypotQuick) (hp : 0 ≤ c.p) (thm : String) :
    CertifiedHypot :=
  ⟨g, c.p, thm, hypotQuick_sound hq (a := .p c.p) hp c.sound⟩

/-! The scalar programs, with the test in front of everything: over all magnitudes the first test of the original
is unpredictable. -/

def cr : CertifiedHypotCR := ofCR CR.Gen.certified _ (top_or _) "Mathri.Hypot.F64.QuickInst.cr"
def crNoFma : CertifiedHypotCR := ofCR CR.Gen.crNoFma _ (top_or _) "Mathri.Hypot.F64.QuickInst.crNoFma"
def p0 : CertifiedHypot := ofPN P0.Gen.certified _ (top_or _) (by decide) "Mathri.Hypot.F64.QuickInst.p0"
def p0NoFma : CertifiedHypot := ofPN P0.Gen.p0NoFma _ (top_or _) (by decide) "Mathri.Hypot.F64.QuickInst.p0NoFma"
def p1 : CertifiedHypot := ofPN P1.Gen.certified _ (topOwn_or _) (by decide) "Mathri.Hypot.F64.QuickInst.p1"

/-! The SPMD programs, with the test behind the first one, where typical inputs do not pay for it. That of `p1`
gains nothing and stays as it is. -/

def crV : CertifiedHypotCR := ofCR CR.Gen.certified _ (Fn2D.quick_or _ _ CR.Gen.certified.fn.name)
  "Mathri.Hypot.F64.QuickInst.crV"
def crVNoFma : CertifiedHypotCR := ofCR CR.Gen.crNoFma _ (calls_or _) "Mathri.Hypot.F64.QuickInst.crVNoFma"
def p0V : CertifiedHypot := ofPN P0.Gen.certified _ (Fn2D.quick_or _ _ P0.Gen.certified.fn.name) (by decide)
  "Mathri.Hypot.F64.QuickInst.p0V"
def p0VNoFma : CertifiedHypot := ofPN P0.Gen.p0NoFma _ (calls_or _) (by decide) "Mathri.Hypot.F64.QuickInst.p0VNoFma"

end Mathri.Hypot.F64.QuickInst
