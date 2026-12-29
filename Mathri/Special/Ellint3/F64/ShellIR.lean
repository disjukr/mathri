/-
The parts of `pi3F` (`Mathri.Special.Ellint3.F64.Shell`) in MathriIR, around any program `Qc` of the first quadrant: `hotE` and `farC`. The entry
is in `Mathri.Special.Ellint3.F64.EntryIR`.
-/
module

public import Mathri.Special.Ellint3.F64.Shell
public import Mathri.Special.Ellint3.F64.TinyIR
public import Mathri.Special.Ellint3.F64.JoinIR
public import Mathri.Special.F64.EllIRArg
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW)

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- A program of the first quadrant, on `k`, `ν`, `sin r` and `cos r`. -/
abbrev QE := {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])

/-- It computes `Q`. -/
def QEv (Qc : QE) (Q : QF) : Prop := ∀ {Γ : List Ty} (k n sh sl ch cl : Exp Γ .f64) (ρ : Env Γ),
  Exp.evalP rwPool (Qc k n sh sl ch cl) ρ = tP (Q ⟪k⟫ ⟪n⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫))

variable {Qc : QE} {Q : QF}

/-- `aw`. -/
def awE {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 := .and (.bits64 x) (.word 0x7fffffffffffffff#64)

theorem awE_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) : ⟪awE x⟫ = aw ⟪x⟫ := rfl

theorem ult_ev {Γ : List Ty} {n : ℕ} (a b : Exp Γ (.bv n)) (ρ : Env Γ) : ⟪Exp.ult a b⟫ = decide (⟪a⟫ < ⟪b⟫) := rfl

/-- `main3`. -/
def main3B (b : Bool) (Qc : QE) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "phi = n pi + s r with r in [0, pi/2], s = 1 or -1 and z = s r; the integral to r, then the n half turns; all times e.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "s", "zh", "zl"]) (argZC b (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (Qc (v# 10) (v# 9) (v# 6) (v# 5) (v# 4) (v# 3)) <|
  joinC b (v# 12) (v# 11) (v# 10) (v# 9) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc main3B]
def main3C {Γ : List Ty} (b : Bool) (Qc : QE) (k n x xs : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["k", "n", "x", "e"]) (n3 b "main") .dontCare (main3B b Qc) (.tcons k (.tcons n (.tcons x (.tcons xs .tnil))))

theorem main3B_eval (b : Bool) (h : QEv Qc Q) (k n x xs : Binary64) :
    (main3B b Qc).evalP rwPool (.cons xs (.cons x (.cons n (.cons k .nil)))) = tP (main3 b Q k n x xs) := by
  simp only [main3B, argZC_eval, h _, joinC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem main3C_eval {Γ : List Ty} (b : Bool) (h : QEv Qc Q) (k n x xs : Exp Γ .f64) (ρ : Env Γ) :
    ⟪main3C b Qc k n x xs⟫ = tP (main3 b Q ⟪k⟫ ⟪n⟫ ⟪x⟫ ⟪xs⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (main3B_eval b h _ _ _ _)

/-- `k40`, `n80`. -/
def k40E {Γ : List Ty} (k : Exp Γ .f64) : Exp Γ .f64 := .ite (.ult (awE k) (.word 0x3d70000000000000#64)) (.f64 0x3d70000000000000) k
def n80E {Γ : List Ty} (n : Exp Γ .f64) : Exp Γ .f64 := .ite (.ult (awE n) (.word 0x3af0000000000000#64)) (.f64 0x3af0000000000000) n

theorem k40E_eval {Γ : List Ty} (k : Exp Γ .f64) (ρ : Env Γ) : ⟪k40E k⟫ = k40 ⟪k⟫ := by
  simp only [k40E, Exp.evalP, awE_eval, ← BitVec.lt_def, decide_eq_true_eq]; rfl

theorem n80E_eval {Γ : List Ty} (n : Exp Γ .f64) (ρ : Env Γ) : ⟪n80E n⟫ = n80 ⟪n⟫ := by
  simp only [n80E, Exp.evalP, awE_eval, ← BitVec.lt_def, decide_eq_true_eq]; rfl

/-- `hotF`. -/
def hotE {Γ : List Ty} (b : Bool) (Qc : QE) (k n x : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "A k below 2^-40 and a nu below 2^-80 change nothing.") <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (main3C b Qc (k40E k) (n80E n) x (.f64 0x3ff0000000000000)) (.add64 (v# 1) (v# 0))

theorem hotE_eval {Γ : List Ty} (b : Bool) (h : QEv Qc Q) (k n x : Exp Γ .f64) (ρ : Env Γ) : ⟪hotE b Qc k n x⟫ = hotF b Q ⟪k⟫ ⟪n⟫ ⟪x⟫ := by
  simp only [hotE, main3C_eval b h, k40E_eval, n80E_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  rfl

/-- `coldF`. -/
def coldB (b : Bool) (Qc : QE) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "|nu| >= 2^251 is scaled by 4^-j, and phi >= 2^400 by 2^-e: the integral by 2^-j for nu < 0, by 4^-j for nu > 0.") <|
  .let_ "j" (.ite (.ult (awE (v# 1)) (.word 0x4fa0000000000000#64)) (.word 0#64) (.shr (.isub (xfE (v# 1)) (.word 1272#64)) 1)) <|
  .let_ "e" (.ite (.ult (awE (v# 1)) (.word 0x58f0000000000000#64)) (.word 0#64) (.word 600#64)) <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"])
    (main3C b Qc (k40E (v# 4)) (.mul64 (n80E (v# 3)) (xpE (.isub (.word 1023#64) (.shl (v# 1) 1)))) (v# 2) (xpE (.isub (.word 1023#64) (v# 0)))) <|
  .mul64 (.add64 (v# 1) (v# 0)) (xpE (.isub (.iadd (.word 1023#64) (v# 2)) (.ite (.lt64 (.f64 0x0) (v# 5)) (.shl (v# 3) 1) (v# 3))))

theorem coldB_eval (b : Bool) (h : QEv Qc Q) (k n x : Binary64) : (coldB b Qc).evalP rwPool (.cons x (.cons n (.cons k .nil))) = coldF b Q k n x := by
  simp only [coldB, main3C_eval b h, k40E_eval, n80E_eval, xpE_eval, xfE_eval, awE_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get,
    ← BitVec.lt_def, decide_eq_true_eq]
  rfl

@[inherit_doc coldB]
def coldC {Γ : List Ty} (b : Bool) (Qc : QE) (k n x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["k", "n", "x"]) (n3 b "scaled") .hot (coldB b Qc) (.tcons k (.tcons n (.tcons x .tnil)))

theorem coldC_eval {Γ : List Ty} (b : Bool) (h : QEv Qc Q) (k n x : Exp Γ .f64) (ρ : Env Γ) : ⟪coldC b Qc k n x⟫ = coldF b Q ⟪k⟫ ⟪n⟫ ⟪x⟫ :=
  (call_ev _ _ _ _ _ ρ).trans (coldB_eval b h _ _ _)

/-- NaN. -/
def nanE {Γ : List Ty} : Exp Γ .f64 := .f64 0x7ff8000000000000

/-- `farF` for infinite arguments and the integrals that diverge, on `[ax, an, ak, x, n, k]`; `e` for the others. -/
def farOf (e : Exp [.u64, .u64, .u64, .f64, .f64, .f64] .f64) : Exp [.f64, .f64, .f64] .f64 :=
  .let_ "ak" (awE (v# 2)) <| .let_ "an" (awE (v# 2)) <| .let_ "ax" (awE (v# 2)) <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) nanE <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) nanE <|
  .ite (.eq (v# 0) (.word 0#64)) (v# 3) <|
  .ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "phi infinite: the integral grows with every turn, but for k = 0 < nu - 1, where it has no limit.") <|
     .ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (.flag .invalid (v# 3) nanE) <|
     .ite (.lt64 (.f64 0x3ff0000000000000) (v# 4)) (.ite (.eq (v# 2) (.word 0#64)) (.flag .invalid (v# 3) nanE) (.f64 0xfff0000000000000)) (.f64 0x7ff0000000000000)) <|
  .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
    (.note (.rem "nu infinite: a zero, of the other sign for nu > 0. No limit where the integral diverges for every nu.") <|
     .ite (.ite (.lt64 (.f64 0x3ff921fb54442d18) (v# 3)) (.eq (v# 2) (.word 0x3ff0000000000000#64)) (.bconst false)) (.flag .invalid (v# 4) nanE)
       (.ite (.lt64 (v# 4) (.f64 0x0)) (.f64 0x0) (.f64 0x8000000000000000))) <|
  .ite (.ite (.lt64 (.f64 0x3ff921fb54442d18) (v# 3))
      (.ite (.eq (v# 2) (.word 0x3ff0000000000000#64)) (.bconst true) (.eq (.bits64 (v# 4)) (.word 0x3ff0000000000000#64))) (.bconst false))
    (.note (.rem "|k| = 1 or nu = 1, past pi/2: the integral diverges.") <| .flag .divByZero (.f64 0) <|
     .ite (.lt64 (.f64 0x3ff0000000000000) (v# 4)) (.f64 0xfff0000000000000) (.f64 0x7ff0000000000000)) e

/-- `farF`. -/
def farB (b : Bool) (W : L64Words) (Qc : QE) : Exp [.f64, .f64, .f64] .f64 :=
  farOf (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (tinyC b W (v# 5) (v# 4) (v# 3)) (coldC b Qc (v# 5) (v# 4) (v# 3)))

private theorem and_ev {p q : Prop} [Decidable p] [Decidable q] : ((if p then decide q else false) = true) = (p ∧ q) := by
  by_cases h : p <;> simp [h]

private theorem or_ev {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] : ((if p then (if q then true else decide r) else false) = true) = (p ∧ (q ∨ r)) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']

theorem farOf_eval (e : Exp [.u64, .u64, .u64, .f64, .f64, .f64] .f64) (k n x : Binary64) :
    (farOf e).evalP rwPool (.cons x (.cons n (.cons k .nil))) =
      if 0x7ff0000000000000#64 < aw n then d64 0x7ff8000000000000
      else if 0x7ff0000000000000#64 < aw x then d64 0x7ff8000000000000
      else if aw x = 0#64 then x
      else if aw x = 0x7ff0000000000000#64 then
        if aw n = 0x7ff0000000000000#64 then d64 0x7ff8000000000000
        else if d64 0x3ff0000000000000 < n then (if aw k = 0#64 then d64 0x7ff8000000000000 else d64 0xfff0000000000000) else d64 0x7ff0000000000000
      else if aw n = 0x7ff0000000000000#64 then
        if d64 0x3ff921fb54442d18 < x ∧ aw k = 0x3ff0000000000000#64 then d64 0x7ff8000000000000 else if n < d64 0 then d64 0 else d64 0x8000000000000000
      else if d64 0x3ff921fb54442d18 < x ∧ (aw k = 0x3ff0000000000000#64 ∨ bw n = 0x3ff0000000000000#64) then
        if d64 0x3ff0000000000000 < n then d64 0xfff0000000000000 else d64 0x7ff0000000000000
      else e.evalP rwPool (.cons (aw x) (.cons (aw n) (.cons (aw k) (.cons x (.cons n (.cons k .nil)))))) := by
  simp only [farOf, nanE, awE_eval, Exp.evalP, Env.get, ← BitVec.lt_def, decide_eq_true_eq]
  simp only [or_ev, and_ev]
  rfl

theorem farB_eval (b : Bool) (W : L64Words) (h : QEv Qc Q) (k n x : Binary64) :
    (farB b W Qc).evalP rwPool (.cons x (.cons n (.cons k .nil))) = farF b W Q k n x := by
  unfold farB farF
  rw [farOf_eval]
  simp only [Exp.evalP, Env.get, tinyC_eval, coldC_eval b h, ← BitVec.lt_def, decide_eq_true_eq]

@[inherit_doc farB]
def farC {Γ : List Ty} (b : Bool) (W : L64Words) (Qc : QE) (k n x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["k", "n", "x"]) (n3 b "far") .cold (farB b W Qc) (.tcons k (.tcons n (.tcons x .tnil)))

theorem farC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (h : QEv Qc Q) (k n x : Exp Γ .f64) (ρ : Env Γ) : ⟪farC b W Qc k n x⟫ = farF b W Q ⟪k⟫ ⟪n⟫ ⟪x⟫ :=
  (call_ev _ _ _ _ _ ρ).trans (farB_eval b W h _ _ _)

end Mathri.Special.Ellint3.F64
