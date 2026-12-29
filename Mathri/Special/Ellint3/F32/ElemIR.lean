/-
What the programs of `ellint_3f` call: `log(1 + u)`, `arctan`, `R_C(1, 1 + e)` and the series of the end, as functions of the C.
-/
module

public import Mathri.Special.Ellint3.F32.Core
public import Mathri.Special.Ellint3.F32.Tau
import Mathri.F64.SignBit
import Mathri.F64.Special
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats

variable {Γ : List Ty}

/-! ## The elementary functions -/

/-- `|a|`. -/
def absIR (a : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-! `Exp.evalP` of each node. Not by `rfl`: `simp` then writes a step for each node, which the kernel checks at once, where it would
unfold the whole program to check the equations of `Exp.evalP`. -/

section
variable {t s : Ty} (p : ℕ → Binary32) (ρ : Env Γ)
theorem e_ite (c : Exp Γ .bool) (a b : Exp Γ t) : (Exp.ite c a b).evalP p ρ = if c.evalP p ρ = true then a.evalP p ρ else b.evalP p ρ := Eq.trans rfl rfl
theorem e_let (nm : String) (e : Exp Γ s) (b : Exp (s :: Γ) t) : (Exp.let_ nm e b).evalP p ρ = b.evalP p (.cons (e.evalP p ρ) ρ) := Eq.trans rfl rfl
theorem e_note (n : Note) (e : Exp Γ t) : (Exp.note n e).evalP p ρ = e.evalP p ρ := Eq.trans rfl rfl
theorem e_var (v : Var Γ t) : (Exp.var v).evalP p ρ = ρ.get v := Eq.trans rfl rfl
theorem e_f64 (w : ℕ) : (Exp.f64 w : Exp Γ .f64).evalP p ρ = d64 w := Eq.trans rfl rfl
theorem e_rnd (a : Exp Γ .f64) : (Exp.rnd a).evalP p ρ = rndF (a.evalP p ρ) := Eq.trans rfl rfl
theorem e_ext (a : Exp Γ .f32) : (Exp.ext a).evalP p ρ = extF (a.evalP p ρ) := Eq.trans rfl rfl
theorem e_add (a b : Exp Γ .f64) : (Exp.add64 a b).evalP p ρ = a.evalP p ρ + b.evalP p ρ := Eq.trans rfl rfl
theorem e_sub (a b : Exp Γ .f64) : (Exp.sub64 a b).evalP p ρ = a.evalP p ρ - b.evalP p ρ := Eq.trans rfl rfl
theorem e_mul (a b : Exp Γ .f64) : (Exp.mul64 a b).evalP p ρ = a.evalP p ρ * b.evalP p ρ := Eq.trans rfl rfl
theorem e_div (a b : Exp Γ .f64) : (Exp.div64 a b).evalP p ρ = a.evalP p ρ / b.evalP p ρ := Eq.trans rfl rfl
theorem e_neg (a : Exp Γ .f64) : (Exp.neg64 a).evalP p ρ = -a.evalP p ρ := Eq.trans rfl rfl
theorem e_lt (a b : Exp Γ .f64) : (Exp.lt64 a b).evalP p ρ = decide (a.evalP p ρ < b.evalP p ρ) := Eq.trans rfl rfl
end

theorem absIR_eval (pool : ℕ → Binary32) (a : Exp Γ .f64) (ρ : Env Γ) : (absIR a).evalP pool ρ = ExecFloat.Binary.abs (a.evalP pool ρ) := by
  show ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.evalP pool ρ)) &&& 0x7fffffffffffffff#64).toNat = _
  rw [F64.abs_eq_word, F64.toNat_and_mag64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F64.toNatBits_lt64 _)]

private theorem lp_eval (pool : ℕ → Binary32) (u : Binary64) (ρ : Env Γ) :
    (Mathri.Asinh.lpIR Mathri.Log2.F64.Data.W).evalP pool (.cons u ρ) = lg u := by
  unfold lg
  simp only [Mathri.Asinh.lpIR, Mathri.Asinh.lpF, Mathri.Log2.l64Pre, Exp.evalP, Mathri.Log2.l64nKerIR_eval, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (f64w Mathri.Asinh.wOne + u))).toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hs, ↓reduceIte, f64w, F64.d64]

/-- `log(1 + u)`; `cold` for the slow arm. -/
def lgIR (cold : Bool) (u : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["u"]) (if cold then "ellint_3f_log1p_slow" else "ellint_3f_log1p") (if cold then .cold else .hot)
    (Mathri.Asinh.lpIR Mathri.Log2.F64.Data.W) (.tcons u .tnil)

theorem lgIR_eval (pool : ℕ → Binary32) (cold : Bool) (u : Exp Γ .f64) (ρ : Env Γ) : (lgIR cold u).evalP pool ρ = lg (u.evalP pool ρ) :=
  lp_eval (Γ := []) pool _ .nil

/-- `arctan q`. -/
def atnIR (q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["q"]) "ellint_3f_atan" .hot (Mathri.Atan.atKIR Mathri.Atan.F32.Data.W) (.tcons q .tnil)

theorem atnIR_eval (pool : ℕ → Binary32) (q : Exp Γ .f64) (ρ : Env Γ) : (atnIR q).evalP pool ρ = atn (q.evalP pool ρ) :=
  Mathri.Atan.atKIR_eval (Γ := []) _ pool _ .nil

/-! ## The terms of the halvings -/

/-- `R_C(1, 1 + e)`, the series. -/
def rcIR (b : Bool) (e : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["e"]) (if b then "ellint_3f_rc" else "ellint_3f_nofma_rc") .hot
    (.note (.rem "R_C(1, 1 + e) = arctan(sqrt(e))/sqrt(e), or artanh(sqrt(-e))/sqrt(-e), for |e| <= 0.172.") <|
      kIR (Γ := []) (if b then rcOps else rcOpsN) rcC 1) (.tcons e .tnil)

theorem rcIR_eval (pool : ℕ → Binary32) (b : Bool) (e : Exp Γ .f64) (ρ : Env Γ) : (rcIR b e).evalP pool ρ = rc b (e.evalP pool ρ) :=
  kIR_eval (Γ := []) (if b then rcOps else rcOpsN) rcC 1 pool (.cons (e.evalP pool ρ) .nil)

/-- The series of the end, of `t`, `m` and `N`. -/
def jeIR (b : Bool) (t m n : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["n", "m", "t"]) (if b then "ellint_3f_rj" else "ellint_3f_nofma_rj") .hot
    (kIR (Γ := []) (if b then jeOps else jeOpsN) jeC 3) (.tcons n (.tcons m (.tcons t .tnil)))

theorem jeIR_eval (pool : ℕ → Binary32) (b : Bool) (t m n : Exp Γ .f64) (ρ : Env Γ) :
    (jeIR b t m n).evalP pool ρ = je b (t.evalP pool ρ) (m.evalP pool ρ) (n.evalP pool ρ) :=
  kIR_eval (Γ := []) (if b then jeOps else jeOpsN) jeC 3 pool (.cons (t.evalP pool ρ) (.cons (m.evalP pool ρ) (.cons (n.evalP pool ρ) .nil)))

/-- `R_C` of the slow arm, on `[f, e]`. -/
def rcGIR (b : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.lt64 (v# 1) (.f64 0xbfc0000000000000))
    (.note (.rem "artanh(r)/r, r = sqrt(-e), with 1 - r^2 = f computed without cancellation.") <|
     .let_ "ra" (.sqrt64 (.neg64 (v# 1))) <| .let_ "r2" (.mul64 (.f64 0x4000000000000000) (v# 0)) <|
     .div64 (lgIR true (.div64 (.mul64 (v# 0) (.add64 (.f64 0x3ff0000000000000) (v# 1))) (v# 2))) (v# 0))
    (rcIR b (v# 1))

theorem rcGIR_eval (pool : ℕ → Binary32) (b : Bool) (f e : Binary64) (ρ : Env Γ) : (rcGIR b).evalP pool (.cons f (.cons e ρ)) = rcG b e f := by
  unfold rcGIR rcG rcL
  simp only [Exp.evalP, Env.get, lgIR_eval, rcIR_eval, decide_eq_true_eq]

/-- `R_C` of an arm. -/
def rcA (slow b : Bool) : Binary64 → Binary64 → Binary64 := if slow then rcG b else rcH b

end Mathri.Special.Ellint3.F32
