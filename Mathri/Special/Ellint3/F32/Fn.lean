/-
The binary32 program of `ellint_3(k, ν, φ)` (`pi3Fn`), and what it computes (`pi3Fn_run`).

`|k| < 1`, `ν` finite and not 1, `2^-12 ≤ |φ| < 2^20` take the sine and the cosine from one reduction and two rows of `mathri_sinf_cr`'s
table; without FMA it is `|φ| ≥ 2^-12`, and they are a binary64 `sin` and `cos`. Every other input is out of line (`farF`).
-/
module

public import Mathri.Special.Ellint3.F32.FarIR
public import Mathri.IR.Three

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 Mathri.Sin.Row Mathri.Special.Sincos FloatLib.Floats

/-- Its top bit is 0 for `|k| < 1`, `ν` finite, `2^-12 ≤ |φ| < 2^20` (`< ∞` without FMA). -/
def hotW (b : Bool) (k n x : Binary32) : BitVec 32 :=
  (0x3f7fffff#32 - ax k ||| (ax x - 0x39800000#32)) ||| ((if b then 0x497fffff#32 else 0x7f7fffff#32) - ax x) ||| (0x7f7fffff#32 - ax n)

def pi3F (b : Bool) (sinD cosD : Binary64 → Binary64) (k n x : Binary32) : Binary32 :=
  if hotW b k n x < 0x80000000#32 then
    if wd n = 0x3f800000#32 then farF b sinD cosD k n x
    else if b then mainF b x (rowS x) (rowC x) (sqK k) (extF n) else mainF b x (sinD (extF x)) (cosD (extF x)) (sqK k) (extF n)
  else farF b sinD cosD k n x

/-! ## The program -/

/-- The two rows and what follows, on `[x, n, k]`. -/
def rowIR3 : Exp [.f32, .f32, .f32] .f32 :=
  .let_ "xd" (.ext (v# 0)) <| .let_ "kd" (.ext (v# 3)) <| .let_ "v" (.ext (v# 3)) <|
  .note (.rem "phi/pi = (k0 - C) + r, k0 - C in steps of 1/64.") <|
  .let_ "k0" (.fma64 (v# 2) (.f64 0x3fd45f306dc9c883) (.f64 (rwC false))) <|
  .let_ "r" (.fma64 (v# 3) (.f64 0xbc76b01ec5417056) (.fma64 (v# 3) (.f64 0x3fd45f306dc9c883) (.sub64 (.f64 (rwC false)) (v# 0)))) <|
  .note (.rem "The kernel on row k0 mod 128, eight words each, and for cos a quarter turn on.") <|
  .let_ "j" (.trunc (.bits64 (v# 1))) <|
  .let_ "s" (.let_ "i8" (.shl (.and (v# 0) (.word 127#32)) 3) (.let_ "rs" (v# 2) (.let_ "is" (v# 1) ksinIR))) <|
  .let_ "c" (.let_ "j8" (.shl (.and (.iadd (v# 1) (.word 32#32)) (.word 127#32)) 3) (.let_ "rc" (v# 3) (.let_ "ic" (v# 1) ksinIR))) <|
  -- [c, s, j, r, k0, v, kd, xd, x, n, k]
  .note (.rem "m = k^2 is exact.") <|
  .let_ "m" (.mul64 (v# 6) (v# 6)) <|
  mainAt true (v# 9) (v# 2) (v# 1) (v# 0) (v# 6)

theorem rowIR3_eval (pool : ℕ → Binary32) (k n x : Binary32) :
    rowIR3.evalP pool (.cons x (.cons n (.cons k .nil))) = mainF true x (rowS x) (rowC x) (sqK k) (extF n) := by
  unfold rowIR3
  simp only [e_let, e_note, e_ext, e_mul, e_var, mainAt_eval, ksinIR_eval, Env.get]
  rfl

/-- Without FMA. -/
def dirIR (sn cn : String) (S Cs : Fn1D) : Exp [.f32, .f32, .f32] .f32 :=
  .let_ "X" (.ext (v# 0)) <| .let_ "kd" (.ext (v# 3)) <|
  .let_ "s" (callD sn S (v# 1)) <| .let_ "c" (callD cn Cs (v# 2)) <|
  .note (.rem "m = k^2 is exact.") <|
  mainAt false (v# 4) (v# 1) (v# 0) (.mul64 (v# 2) (v# 2)) (.ext (v# 5))

theorem dirIR_eval (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) :
    (dirIR sn cn S Cs).evalP pool0 (.cons x (.cons n (.cons k .nil))) = mainF false x (S.run (extF x)) (Cs.run (extF x)) (sqK k) (extF n) := by
  have cs : ∀ {Δ : List Ty} (nm : String) (F : Fn1D) (a : Exp Δ .f64) (ρ : Env Δ), (callD nm F a).evalP pool0 ρ = F.run (a.evalP pool0 ρ) := fun _ _ _ _ => rfl
  unfold dirIR
  simp only [e_let, e_note, e_ext, e_mul, e_var, cs, mainAt_eval]
  rfl

/-- `f` on `[x, n, k]`, as a function out of line. -/
def cal3 (nm : String) (f : Exp [.f32, .f32, .f32] .f32) : Exp [.f32, .f32, .f32] .f32 :=
  .call (ps := [.f32, .f32, .f32]) (params := ["k", "nu", "phi"]) nm .cold f (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem cal3_eval (nm : String) (f : Exp [.f32, .f32, .f32] .f32) (k n x : Binary32) :
    (cal3 nm f).evalP pool0 (.cons x (.cons n (.cons k .nil))) = f.evalP pool0 (.cons x (.cons n (.cons k .nil))) := rfl

def farAt (b : Bool) (sn cn : String) (S Cs : Fn1D) : Exp [.f32, .f32, .f32] .f32 :=
  cal3 (if b then "ellint_3f_far" else "ellint_3f_nofma_far") (farIR b sn cn S Cs)

theorem farAt_eval (b : Bool) (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) :
    (farAt b sn cn S Cs).evalP pool0 (.cons x (.cons n (.cons k .nil))) = farF b S.run Cs.run k n x := by
  unfold farAt
  rw [cal3_eval]
  exact farIR_eval b sn cn S Cs k n x

/-- `hotW` below `2^31`, on `[x, n, k]`. -/
def hotE (b : Bool) : Exp [.f32, .f32, .f32] .bool :=
  .ult (.or (.or (.or (.isub (.word 0x3f7fffff#32) (axE (v# 2))) (.isub (axE (v# 0)) (.word 0x39800000#32)))
    (.isub (.word (if b then 0x497fffff#32 else 0x7f7fffff#32)) (axE (v# 0)))) (.isub (.word 0x7f7fffff#32) (axE (v# 1)))) (.word 0x80000000#32)

/-- The function: `b` with FMA. -/
def pi3Fn (b : Bool) (sn cn : String) (S Cs : Fn1D) (name : String) : Fn3 := ⟨name,
  .ite (.expect (hotE b) true)
    (.ite (.expect (.eq (.bits (v# 1)) (.word 0x3f800000#32)) false) (farAt b sn cn S Cs) (if b then rowIR3 else dirIR sn cn S Cs))
    (farAt b sn cn S Cs)⟩

theorem hotE_eval (b : Bool) (k n x : Binary32) :
    (hotE b).evalP pool0 (.cons x (.cons n (.cons k .nil))) = decide (hotW b k n x < 0x80000000#32) := by
  have a : ∀ {Δ : List Ty} (ρ : Env Δ) (y : Exp Δ .f32), (axE y).evalP pool0 ρ = ax (y.evalP pool0 ρ) := fun _ _ => rfl
  unfold hotE hotW
  simp only [Exp.evalP, Env.get, a, ← BitVec.lt_def]

private theorem e_expect {Γ : List Ty} (c : Exp Γ .bool) (v : Bool) (p : ℕ → Binary32) (ρ : Env Γ) : (Exp.expect c v).evalP p ρ = c.evalP p ρ := Eq.trans rfl rfl

private theorem ev (name : String) (c d : Exp [.f32, .f32, .f32] .bool) (e f : Exp [.f32, .f32, .f32] .f32) (k n x : Binary32) :
    Fn3.run ⟨name, .ite (.expect c true) (.ite (.expect d false) e f) e⟩ k n x =
      if c.evalP pool0 (.cons x (.cons n (.cons k .nil))) = true then
        (if d.evalP pool0 (.cons x (.cons n (.cons k .nil))) = true then e.evalP pool0 (.cons x (.cons n (.cons k .nil)))
          else f.evalP pool0 (.cons x (.cons n (.cons k .nil))))
      else e.evalP pool0 (.cons x (.cons n (.cons k .nil))) := by
  unfold Fn3.run Exp.eval
  rw [e_ite, e_expect, e_ite, e_expect]

private theorem one_eval (k n x : Binary32) : (Exp.eq (.bits (v# 1)) (.word 0x3f800000#32) : Exp [.f32, .f32, .f32] .bool).evalP pool0
    (.cons x (.cons n (.cons k .nil))) = decide (wd n = 0x3f800000#32) := rfl

private theorem two_eval (b : Bool) (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) :
    (if b then rowIR3 else dirIR sn cn S Cs).evalP pool0 (.cons x (.cons n (.cons k .nil))) =
      if b then mainF b x (rowS x) (rowC x) (sqK k) (extF n) else mainF b x (S.run (extF x)) (Cs.run (extF x)) (sqK k) (extF n) := by
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact dirIR_eval sn cn S Cs k n x
  · rw [ite_eq_left rfl, ite_eq_left rfl]; exact rowIR3_eval pool0 k n x

theorem pi3Fn_run (b : Bool) (sn cn : String) (S Cs : Fn1D) (name : String) (k n x : Binary32) :
    (pi3Fn b sn cn S Cs name).run k n x = pi3F b S.run Cs.run k n x := by
  unfold pi3Fn pi3F
  rw [ev, hotE_eval, one_eval, farAt_eval, two_eval]
  simp only [decide_eq_true_eq]

end Mathri.Special.Ellint3.F32
