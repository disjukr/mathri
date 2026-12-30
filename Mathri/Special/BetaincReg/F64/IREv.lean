/-
What `Exp.evalP` makes of the nodes the kernel's program uses, as opaque equations: a proof by `simp only [irEv]` is a chain of these, which Lean's
kernel checks without unfolding `Exp.evalP` (on `rfl` steps it took tens of seconds for a body of 20 parameters).
-/
module

public import Mathri.Special.BetaincReg.F64.SerIR

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

section
variable {Γ : List Ty} {t : Ty} (ρ : Env Γ)

theorem ev_var (x : Var Γ t) : (Exp.var x).evalP rwPool ρ = ρ.get x := id rfl
theorem ev_let {s : Ty} (nm : String) (e : Exp Γ s) (B : Exp (s :: Γ) t) : (Exp.let_ nm e B).evalP rwPool ρ = B.evalP rwPool (.cons (e.evalP rwPool ρ) ρ) := id rfl
theorem ev_note (n : Note) (e : Exp Γ t) : (Exp.note n e).evalP rwPool ρ = e.evalP rwPool ρ := id rfl
theorem ev_ite (c : Exp Γ .bool) (a b : Exp Γ t) :
    (Exp.ite c a b).evalP rwPool ρ = if c.evalP rwPool ρ = true then a.evalP rwPool ρ else b.evalP rwPool ρ := id rfl
theorem ev_tcons {ts : List Ty} (a : Exp Γ t) (b : Exp Γ (.tup ts)) : (Exp.tcons a b).evalP rwPool ρ = (a.evalP rwPool ρ, b.evalP rwPool ρ) := id rfl
theorem ev_tnil : (Exp.tnil : Exp Γ (.tup [])).evalP rwPool ρ = () := id rfl
theorem ev_f64 (w : ℕ) : (Exp.f64 w : Exp Γ .f64).evalP rwPool ρ = d64 w := id rfl
theorem ev_word {n : ℕ} (w : BitVec n) : (Exp.word w : Exp Γ (.bv n)).evalP rwPool ρ = w := id rfl
theorem ev_bconst (c : Bool) : (Exp.bconst c : Exp Γ .bool).evalP rwPool ρ = c := id rfl
theorem ev_lt64 (a b : Exp Γ .f64) : (Exp.lt64 a b).evalP rwPool ρ = decide ((a.evalP rwPool ρ : Binary64) < b.evalP rwPool ρ) := id rfl
theorem ev_add (a b : Exp Γ .f64) : (Exp.add64 a b).evalP rwPool ρ = (a.evalP rwPool ρ + b.evalP rwPool ρ : Binary64) := id rfl
theorem ev_sub (a b : Exp Γ .f64) : (Exp.sub64 a b).evalP rwPool ρ = (a.evalP rwPool ρ - b.evalP rwPool ρ : Binary64) := id rfl
theorem ev_mul (a b : Exp Γ .f64) : (Exp.mul64 a b).evalP rwPool ρ = (a.evalP rwPool ρ * b.evalP rwPool ρ : Binary64) := id rfl
theorem ev_div (a b : Exp Γ .f64) : (Exp.div64 a b).evalP rwPool ρ = (a.evalP rwPool ρ / b.evalP rwPool ρ : Binary64) := id rfl
theorem ev_neg (a : Exp Γ .f64) : (Exp.neg64 a).evalP rwPool ρ = (-(a.evalP rwPool ρ) : Binary64) := id rfl

/-! `unpack`, by the types of the tuple. -/

theorem ev_un2 (a : Exp Γ (.tup [.f64, .f64])) (B : Exp (.f64 :: .f64 :: Γ) t) (nm : List String) :
    (Exp.unpack (ts := [.f64, .f64]) a B nm).evalP rwPool ρ = B.evalP rwPool (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ)) := id rfl
theorem ev_un2w (a : Exp Γ (.tup [.f64, .u32])) (B : Exp (.u32 :: .f64 :: Γ) t) (nm : List String) :
    (Exp.unpack (ts := [.f64, .u32]) a B nm).evalP rwPool ρ = B.evalP rwPool (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ)) := id rfl
theorem ev_un3 (a : Exp Γ (.tup [.f64, .f64, .u64])) (B : Exp (.u64 :: .f64 :: .f64 :: Γ) t) (nm : List String) :
    (Exp.unpack (ts := [.f64, .f64, .u64]) a B nm).evalP rwPool ρ =
      B.evalP rwPool (.cons (a.evalP rwPool ρ).2.2.1 (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ))) := id rfl
theorem ev_un4 (a : Exp Γ (.tup [.f64, .f64, .f64, .f64])) (B : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (nm : List String) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64]) a B nm).evalP rwPool ρ =
      B.evalP rwPool (.cons (a.evalP rwPool ρ).2.2.2.1 (.cons (a.evalP rwPool ρ).2.2.1 (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ)))) := id rfl
theorem ev_un4w (a : Exp Γ (.tup [.f64, .f64, .f64, .u32])) (B : Exp (.u32 :: .f64 :: .f64 :: .f64 :: Γ) t) (nm : List String) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .u32]) a B nm).evalP rwPool ρ =
      B.evalP rwPool (.cons (a.evalP rwPool ρ).2.2.2.1 (.cons (a.evalP rwPool ρ).2.2.1 (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ)))) := id rfl

theorem get_zero (v : t.denote) : (Env.cons v ρ).get .zero = v := id rfl
theorem get_succ {s : Ty} (v : s.denote) (x : Var Γ t) : (Env.cons v ρ).get x.succ = ρ.get x := id rfl

end

/-- A choice by a proposition as one by a Boolean. -/
theorem iteD {α : Type} (p : Prop) [Decidable p] (u v : α) : (if p then u else v) = if decide p = true then u else v := by
  by_cases h : p <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- The value of a body, by the equations above and those of its calls. -/
macro "ir_ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (dsimp only [List.reverseAux]; simp only [$ts,*, ev_var, ev_let, ev_note, ev_ite, ev_tcons, ev_tnil, ev_f64, ev_word,
    ev_bconst, ev_lt64, ev_add, ev_sub, ev_mul, ev_div, ev_neg, ev_un2, ev_un2w, ev_un3, ev_un4, ev_un4w, get_zero, get_succ, tP, tQ, Prod.mk.eta]))

end Mathri.Special.BetaincReg.F64
