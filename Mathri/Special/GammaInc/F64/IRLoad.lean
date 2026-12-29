/-
The polynomials as MathriIR programs (`slIR`): the operands (`Src`), variables or entries of a table, bound the last one first, then the
operations of a list (`Mathri.IR.SL`); its value is two words of `SL.run` (`slIR_eval`).
-/
module

public import Mathri.IR.SL
public import Mathri.Special.F64.PairSum
public import Mathri.Special.Beta.F64.IRPart

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

/-- `T[i]` as a binary64. -/
def rd (T : List (BitVec 64)) (i : BitVec 32) : Binary64 := ExecFloat.Binary.ofNatBits (T.getD (i.toNat % T.length) 0).toNat

/-- An operand: a variable, or the entry `o + j` of a table. -/
inductive Src (Γ : List Ty) where
  | va (x : Var Γ .f64)
  | tab (T : List (BitVec 64)) (o : Var Γ .u32) (j : ℕ)

variable {Γ : List Ty}

def Src.val (ρ : Env Γ) : Src Γ → Binary64
  | .va x => ρ.get x
  | .tab T o j => rd T (ρ.get o + BitVec.ofNat 32 j)

/-- A variable under `n` more. -/
def shV {s : Ty} : (n : ℕ) → Var Γ s → Var (SL.Ctx Γ n) s
  | 0, x => x
  | n + 1, x => .succ (shV n x)

/-- The environment below. -/
def baseE : (n : ℕ) → Env (SL.Ctx Γ n) → Env Γ
  | 0, ρ => ρ
  | n + 1, .cons _ ρ => baseE n ρ

theorem shV_get {s : Ty} (x : Var Γ s) : ∀ (n : ℕ) (ρ : Env (SL.Ctx Γ n)), ρ.get (shV n x) = (baseE n ρ).get x
  | 0, _ => rfl
  | n + 1, .cons _ ρ => shV_get x n ρ

def Src.ir (n : ℕ) : Src Γ → Exp (SL.Ctx Γ n) .f64
  | .va x => .var (shV n x)
  | .tab T o j => .ofBits64 (.table "" T (.iadd (.var (shV n o)) (.word (BitVec.ofNat 32 j))))

theorem Src.ir_eval (n : ℕ) (s : Src Γ) (ρ : Env (SL.Ctx Γ n)) : (s.ir n).evalP rwPool ρ = s.val (baseE n ρ) := by
  cases s with
  | va x => exact shV_get x n ρ
  | tab T o j =>
    have := shV_get o n ρ
    simp only [Src.ir, Exp.evalP, Src.val, rd, this]

/-- `n` and the length. -/
def aft : List (Src Γ) → ℕ → ℕ
  | [], n => n
  | _ :: ss, n => aft ss (n + 1)

/-- The name of an operand in the C. -/
def Src.nm : Src Γ → String
  | .va _ => "w"
  | .tab _ _ j => s!"c{j}"

/-- The operands, bound one after the other. -/
def loads {t : Ty} : (ss : List (Src Γ)) → (n : ℕ) → Exp (SL.Ctx Γ (aft ss n)) t → Exp (SL.Ctx Γ n) t
  | [], _, k => k
  | s :: ss, n, k => .let_ s.nm (s.ir n) (loads ss (n + 1) k)

def loadE : (ss : List (Src Γ)) → (n : ℕ) → Env (SL.Ctx Γ n) → Env (SL.Ctx Γ (aft ss n))
  | [], _, ρ => ρ
  | s :: ss, n, ρ => loadE ss (n + 1) (.cons (s.val (baseE n ρ)) ρ)

theorem loads_eval {t : Ty} : ∀ (ss : List (Src Γ)) (n : ℕ) (k : Exp (SL.Ctx Γ (aft ss n)) t) (ρ : Env (SL.Ctx Γ n)),
    (loads ss n k).evalP rwPool ρ = k.evalP rwPool (loadE ss n ρ)
  | [], _, _, _ => rfl
  | s :: ss, n, k, ρ => by
    refine (Beta.F64.let1 (s.ir_eval n ρ)).trans ?_
    exact loads_eval ss (n + 1) k _

theorem vals_loadE : ∀ (ss : List (Src Γ)) (n : ℕ) (ρ : Env (SL.Ctx Γ n)),
    SL.vals (aft ss n) (loadE ss n ρ) = (ss.map (Src.val (baseE n ρ))).reverse ++ SL.vals n ρ
  | [], _, _ => rfl
  | s :: ss, n, ρ => by
    have := vals_loadE ss (n + 1) (.cons (s.val (baseE n ρ)) ρ)
    refine this.trans ?_
    change (ss.map (Src.val (baseE n ρ))).reverse ++ (s.val (baseE n ρ) :: SL.vals n ρ) = _
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Two values of the operations `os` on the operands `ss`. -/
def slIR (os : List SL.Op) (i j : ℕ) (ss : List (Src Γ)) : Exp Γ (.tup [.f64, .f64]) :=
  loads ss.reverse 0 (SL.compile os (aft ss.reverse 0) (.tcons (SL.varIR _ i) (.tcons (SL.varIR _ j) .tnil)))

theorem slIR_eval (os : List SL.Op) (i j : ℕ) (ss : List (Src Γ)) (ρ : Env Γ) : (slIR os i j ss).evalP rwPool ρ =
    ((SL.run os (ss.map (Src.val ρ))).getD i (SL.word 0), (SL.run os (ss.map (Src.val ρ))).getD j (SL.word 0), ()) := by
  unfold slIR
  refine (loads_eval ss.reverse 0 _ ρ).trans ((SL.compile_eval rwPool os _ _ _).trans ?_)
  have h : SL.vals (aft ss.reverse 0) (loadE ss.reverse 0 ρ) = ss.map (Src.val ρ) := by
    refine (vals_loadE ss.reverse 0 ρ).trans ?_
    simp only [List.map_reverse, List.reverse_reverse, SL.vals, List.append_nil, baseE]
  have e := SL.varIR_run rwPool os (aft ss.reverse 0) i (loadE ss.reverse 0 ρ)
  have e' := SL.varIR_run rwPool os (aft ss.reverse 0) j (loadE ss.reverse 0 ρ)
  rw [h] at e e'
  rw [← e, ← e']; rfl

/-! ## Bindings, one at a time -/

/-- A binding in the value of a program: `let y := x; F y`. -/
def bnd {α β : Type} (x : α) (F : α → β) : β := F x

theorem letF {s t : Ty} {n : String} {e : Exp Γ s} {body : Exp (s :: Γ) t} {ρ : Env Γ} {x : s.denote} {F : s.denote → t.denote} (h : e.evalP rwPool ρ = x)
    (k : ∀ y, body.evalP rwPool (.cons y ρ) = F y) : (Exp.let_ n e body).evalP rwPool ρ = bnd x F := by
  subst h; exact k _

/-- `unpack` for two, four and the exponential's three values, with the context of the body spelt out. -/
def unp2 {t : Ty} (ns : List String) (e : Exp Γ (.tup [.f64, .f64])) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t := .unpack e body ns
@[inherit_doc unp2]
def unp4 {t : Ty} (ns : List String) (e : Exp Γ (.tup [.f64, .f64, .f64, .f64])) (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) : Exp Γ t := .unpack e body ns
@[inherit_doc unp2]
def unpK {t : Ty} (ns : List String) (e : Exp Γ (.tup [.f64, .f64, .u64])) (body : Exp (.u64 :: .f64 :: .f64 :: Γ) t) : Exp Γ t := .unpack e body ns

theorem noteF {t : Ty} {n : Note} {e : Exp Γ t} {ρ : Env Γ} {x : t.denote} (h : e.evalP rwPool ρ = x) : (Exp.note n e).evalP rwPool ρ = x := h

theorem unpF {t : Ty} {e : Exp Γ (.tup [.f64, .f64])} {body : Exp (.f64 :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ} {p : Binary64 × Binary64 × Unit}
    {F : Binary64 → Binary64 → t.denote} (h : e.evalP rwPool ρ = p) (k : ∀ y z, body.evalP rwPool (.cons z (.cons y ρ)) = F y z) :
    (unp2 ns e body).evalP rwPool ρ = bnd p.1 fun y => bnd p.2.1 fun z => F y z := by
  subst h; exact k _ _

theorem unpF4 {t : Ty} {e : Exp Γ (.tup [.f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ}
    {p : Binary64 × Binary64 × Binary64 × Binary64 × Unit} {F : Binary64 → Binary64 → Binary64 → Binary64 → t.denote} (h : e.evalP rwPool ρ = p)
    (k : ∀ y z u v, body.evalP rwPool (.cons v (.cons u (.cons z (.cons y ρ)))) = F y z u v) :
    (unp4 ns e body).evalP rwPool ρ = bnd p.1 fun y => bnd p.2.1 fun z => bnd p.2.2.1 fun u => bnd p.2.2.2.1 fun v => F y z u v := by
  subst h; exact k _ _ _ _

theorem unpKF {t : Ty} {e : Exp Γ (.tup [.f64, .f64, .u64])} {body : Exp (.u64 :: .f64 :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ}
    {p : Binary64 × Binary64 × BitVec 64 × Unit} {F : Binary64 → Binary64 → BitVec 64 → t.denote} (h : e.evalP rwPool ρ = p)
    (k : ∀ y z u, body.evalP rwPool (.cons u (.cons z (.cons y ρ))) = F y z u) :
    (unpK ns e body).evalP rwPool ρ = bnd p.1 fun y => bnd p.2.1 fun z => bnd p.2.2.1 fun u => F y z u := by
  subst h; exact k _ _ _

/-! ## The values of the parts, as the tuples of the programs -/

def slF (os : List SL.Op) (i j : ℕ) (xs : List Binary64) : Binary64 × Binary64 × Unit := ((SL.run os xs).getD i (SL.word 0), (SL.run os xs).getD j (SL.word 0), ())

theorem slIR_evalF (os : List SL.Op) (i j : ℕ) (ss : List (Src Γ)) (ρ : Env Γ) : (slIR os i j ss).evalP rwPool ρ = slF os i j (ss.map (Src.val ρ)) := slIR_eval os i j ss ρ

def t2sP (a b : Binary64) : Binary64 × Binary64 × Unit := ((t2s a b).1, (t2s a b).2, ())

theorem t2sV_evalP (a b : Var Γ .f64) (ρ : Env Γ) : (Beta.F64.t2sV a b).evalP rwPool ρ = t2sP (ρ.get a) (ρ.get b) := Beta.F64.t2sV_eval a b ρ

end Mathri.Special.GammaInc.F64
