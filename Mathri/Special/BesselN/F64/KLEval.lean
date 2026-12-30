/-
A kernel as a program computes what it computes as data (`kcomp_eval`), if every operand is a value computed before (`kok`).
-/
module

public import Mathri.Special.BesselN.F64.KL

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (Ctx word)
open Mathri.Special.BesselJ.F64 (rw32 lvX let_ev unp_ev tP)

/-- The operand is one of the first `n` values. -/
def Va.ok (n : ℕ) : Va → Bool
  | .v l | .n l => decide (l < n)
  | .c _ => true

def KOp.ok (n : ℕ) : KOp → Bool
  | .add _ x y | .sub _ x y | .mul _ x y | .div _ x y | .two _ _ x y | .fast _ _ x y | .prod _ _ x y | .dek _ _ x y => x.ok n && y.ok n
  | .fma _ x y z => x.ok n && y.ok n && z.ok n
  | .sqrt _ x => x.ok n
  | .sel _ x y p q => x.ok n && y.ok n && p.ok n && q.ok n

def kok : List KOp → ℕ → Bool
  | [], _ => true
  | o :: os, n => o.ok n && kok os (SL.bump o.outs n)

section
variable {Γ : List Ty}

theorem Va.ir_eval (n : ℕ) (x : Va) (ρ : Env (Ctx Γ n)) : (x.ir n).evalP rw32 ρ = x.get n (SL.vals n ρ) := by
  cases x with
  | v l => exact SL.varIR_run rw32 [] n (n - 1 - l) ρ
  | n l => exact congrArg (fun z : Binary64 => -z) (SL.varIR_run rw32 [] n (n - 1 - l) ρ)
  | c w => rfl

private theorem Va.up {n : ℕ} {x : Va} (h : x.ok n = true) (z : Binary64) (xs : List Binary64) : x.get (n + 1) (z :: xs) = x.get n xs := by
  cases x with
  | v l => rw [Va.ok, decide_eq_true_eq] at h; simp only [Va.get]; rw [show n + 1 - 1 - l = n - 1 - l + 1 by omega, List.getD_cons_succ]
  | n l => rw [Va.ok, decide_eq_true_eq] at h; simp only [Va.get]; rw [show n + 1 - 1 - l = n - 1 - l + 1 by omega, List.getD_cons_succ]
  | c w => rfl

private theorem Va.up_eval {n : ℕ} {x : Va} (h : x.ok n = true) (z : Binary64) (ρ : Env (Ctx Γ n)) :
    (x.ir (n + 1)).evalP rw32 (Env.cons z ρ : Env (Ctx Γ (n + 1))) = x.get n (SL.vals n ρ) :=
  (Va.ir_eval (n + 1) x (Env.cons z ρ : Env (Ctx Γ (n + 1)))).trans (Va.up h z _)

private theorem last_eval (n : ℕ) (z : Binary64) (ρ : Env (Ctx Γ n)) :
    (lvX (n + 1) n : Exp (Ctx Γ (n + 1)) .f64).evalP rw32 (Env.cons z ρ : Env (Ctx Γ (n + 1))) = z := by
  refine (SL.varIR_run rw32 [] (n + 1) (n + 1 - 1 - n) (Env.cons z ρ : Env (Ctx Γ (n + 1)))).trans ?_
  rw [show n + 1 - 1 - n = 0 by omega]; rfl

/-- The environment with the values of an operation. -/
def KOp.env (n : ℕ) (o : KOp) (ρ : Env (Ctx Γ n)) : Env (Ctx Γ (SL.bump o.outs n)) :=
  let xs := SL.vals n ρ
  match o with
  | .add _ x y => .cons (x.get n xs + y.get n xs) ρ
  | .sub _ x y => .cons (x.get n xs - y.get n xs) ρ
  | .mul _ x y => .cons (x.get n xs * y.get n xs) ρ
  | .div _ x y => .cons (x.get n xs / y.get n xs) ρ
  | .fma _ x y z => .cons (ExecFloat.Binary.fma (x.get n xs) (y.get n xs) (z.get n xs)) ρ
  | .sqrt _ x => .cons (ExecFloat.Binary.sqrt (x.get n xs)) ρ
  | .sel _ x y p q => .cons (if x.get n xs < y.get n xs then p.get n xs else q.get n xs) ρ
  | .two _ _ x y => .cons (t2s (x.get n xs) (y.get n xs)).2 (.cons (t2s (x.get n xs) (y.get n xs)).1 ρ)
  | .fast _ _ x y => .cons (y.get n xs - ((x.get n xs + y.get n xs) - x.get n xs)) (.cons (x.get n xs + y.get n xs) ρ)
  | .prod _ _ x y => .cons (ExecFloat.Binary.fma (x.get n xs) (y.get n xs) (-(x.get n xs * y.get n xs))) (.cons (x.get n xs * y.get n xs) ρ)
  | .dek _ _ x y => .cons (dkP (x.get n xs) (y.get n xs) (x.get n xs * y.get n xs)) (.cons (x.get n xs * y.get n xs) ρ)

private theorem KOp.vals_env (n : ℕ) (o : KOp) (ρ : Env (Ctx Γ n)) : SL.vals (SL.bump o.outs n) (o.env n ρ) = o.ev n (SL.vals n ρ) := by
  cases o <;> rfl

private theorem let1 {t : Ty} {n : ℕ} {s : String} {a : Exp (Ctx Γ n) .f64} {k : Exp (Ctx Γ (n + 1)) t} {ρ : Env (Ctx Γ n)} {v : Binary64}
    (h : a.evalP rw32 ρ = v) : (Exp.let_ s a k).evalP rw32 ρ = k.evalP rw32 (Env.cons v ρ : Env (Ctx Γ (n + 1))) := by subst h; rfl

private theorem let2 {t : Ty} {n : ℕ} {s e : String} {a : Exp (Ctx Γ n) .f64} {b : Exp (Ctx Γ (n + 1)) .f64} {k : Exp (Ctx Γ (n + 2)) t}
    {ρ : Env (Ctx Γ n)} {v w : Binary64} (h : a.evalP rw32 ρ = v) (h' : b.evalP rw32 (Env.cons v ρ : Env (Ctx Γ (n + 1))) = w) :
    (Exp.let_ s a (Exp.let_ e b k)).evalP rw32 ρ = k.evalP rw32 (Env.cons w (Env.cons v ρ) : Env (Ctx Γ (n + 2))) := by subst h h'; rfl

private theorem KOp.ir_eval {t : Ty} {n : ℕ} {o : KOp} (h : o.ok n = true) (k : Exp (Ctx Γ (SL.bump o.outs n)) t) (ρ : Env (Ctx Γ n)) :
    (o.ir n k).evalP rw32 ρ = k.evalP rw32 (o.env n ρ) := by
  have R := fun x : Va => Va.ir_eval n x ρ
  cases o with
  | two s e x y =>
    refine unp_ev _ k _ ρ (p := t2s (x.get n (SL.vals n ρ)) (y.get n (SL.vals n ρ))) ?_
    rw [Mathri.Special.Logaddexp.F64.t2sIR_eval, R, R]
  | sel s x y p q =>
    refine let1 ?_
    by_cases c : x.get n (SL.vals n ρ) < y.get n (SL.vals n ρ) <;> simp [Exp.evalP, R, c]
  | fast s e x y =>
    simp only [KOp.ok, Bool.and_eq_true] at h
    refine let2 (congrArg₂ (fun a b : Binary64 => a + b) (R x) (R y)) ?_
    exact congrArg₂ (fun a b : Binary64 => a - b) (Va.up_eval h.2 _ ρ) (congrArg₂ (fun a b : Binary64 => a - b) (last_eval n _ ρ) (Va.up_eval h.1 _ ρ))
  | prod s e x y =>
    simp only [KOp.ok, Bool.and_eq_true] at h
    refine let2 (congrArg₂ (fun a b : Binary64 => a * b) (R x) (R y)) ?_
    show ExecFloat.Binary.fma _ _ (-_) = _
    rw [Va.up_eval h.1, Va.up_eval h.2, last_eval]
  | dek s e x y =>
    simp only [KOp.ok, Bool.and_eq_true] at h
    refine let2 (congrArg₂ (fun a b : Binary64 => a * b) (R x) (R y)) ?_
    refine (dkPCall_eval _ _ _ rw32 _).trans ?_
    exact congr (congrArg₂ dkP (Va.up_eval h.1 _ ρ) (Va.up_eval h.2 _ ρ)) (last_eval n _ ρ)
  | add s x y => exact let1 (congrArg₂ (fun a b : Binary64 => a + b) (R x) (R y))
  | sub s x y => exact let1 (congrArg₂ (fun a b : Binary64 => a - b) (R x) (R y))
  | mul s x y => exact let1 (congrArg₂ (fun a b : Binary64 => a * b) (R x) (R y))
  | div s x y => exact let1 (congrArg₂ (fun a b : Binary64 => a / b) (R x) (R y))
  | sqrt s x => exact let1 (congrArg ExecFloat.Binary.sqrt (R x))
  | fma s x y z => refine let1 ?_; show ExecFloat.Binary.fma _ _ _ = _; rw [R, R, R]

/-- The environment after the operations. -/
def kenv : (os : List KOp) → (n : ℕ) → Env (Ctx Γ n) → Env (Ctx Γ (kafter os n))
  | [], _, ρ => ρ
  | o :: os, n, ρ => kenv os (SL.bump o.outs n) (o.env n ρ)

theorem vals_kenv : ∀ (os : List KOp) (n : ℕ) (ρ : Env (Ctx Γ n)), SL.vals (kafter os n) (kenv os n ρ) = krun os n (SL.vals n ρ)
  | [], _, _ => rfl
  | o :: os, n, ρ => by simp only [kafter, kenv, krun]; rw [vals_kenv os, KOp.vals_env]

/-- **The program of the operations computes their values.** -/
theorem kcomp_eval {t : Ty} : ∀ {os : List KOp} {n : ℕ}, kok os n = true → ∀ (body : Exp (Ctx Γ (kafter os n)) t) (ρ : Env (Ctx Γ n)),
    (kcomp os n body).evalP rw32 ρ = body.evalP rw32 (kenv os n ρ)
  | [], _, _, _, _ => rfl
  | o :: os, n, h, body, ρ => by
    rw [kok, Bool.and_eq_true] at h
    rw [kcomp, KOp.ir_eval h.1]; exact kcomp_eval h.2 body _

/-- An operand after the operations. -/
theorem kcomp_get (os : List KOp) (n : ℕ) (x : Va) (ρ : Env (Ctx Γ n)) :
    (x.ir (kafter os n)).evalP rw32 (kenv os n ρ) = x.get (kafter os n) (krun os n (SL.vals n ρ)) := by
  rw [Va.ir_eval, vals_kenv]

end

end Mathri.Special.BesselN.F64
