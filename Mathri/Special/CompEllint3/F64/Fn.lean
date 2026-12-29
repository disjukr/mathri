/-
`mathri_comp_ellint_3_p0` as a program (docs/comp_ellint_3_64.md): `Π(n, k)` in binary64 within an ulp (`pi3F_spec` in `Mathri.Special.CompEllint3.F64.Spec`).

    |k| < 1, finite n ≠ 1          the pair of `Mathri.Special.CompEllint3.F64.Pair`, rounded, and two powers of two
    n > 1 and |k| < 2^-537         -0: the value is below 2^-1074
    n = 1, |k| ≥ 1, n = ±∞, NaN    the ends (`endF`)
-/
module

public import Mathri.Special.CompEllint3.Promise64
public import Mathri.Special.CompEllint3.F64.PairIR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm)

set_option exponentiation.threshold 2000

/-- The word of the largest value below 1. -/
def wBelow : BitVec 64 := 0x3fefffffffffffff#64
/-- The word of the largest finite value. -/
def wMaxF : BitVec 64 := 0x7fefffffffffffff#64
/-- The word of `2^-537`. -/
def wTiny : BitVec 64 := 0x1e60000000000000#64
/-- The word of a NaN. -/
def wNaN : BitVec 64 := 0x7ff8000000000000#64

/-- The ends. -/
def endF (k n : Binary64) : Binary64 :=
  if wUnit.toNat < (aw k).toNat then ofW wNaN
  else if wInf.toNat < (aw n).toNat then ofW wNaN
  else if aw n = wInf then if aw k = wUnit then ofW wNaN else ofW ((bw n ^^^ 0xffffffffffffffff#64) &&& wSgn)
  else if n < d64 0x3ff0000000000000 then ofW wInf
  else if bw n = wUnit then ofW wInf
  else ofW 0xfff0000000000000#64

/-- `Π(n, k)` for `|k| < 1` and finite `n ≠ 1`. -/
def midF (b : Bool) (k n : Binary64) : Binary64 :=
  let s := compS b false (ofW (aw k)) n
  ((s.v.1 + s.v.2) * s.s1) * s.s2

/-- `Π(n, k)`. -/
def pi3F (b : Bool) (k n : Binary64) : Binary64 :=
  if (wBelow - aw k ||| (wMaxF - aw n)) &&& wSgn = 0#64 then
    if bw n = wUnit then endF k n
    else if (if d64 0x3ff0000000000000 < n then aw k else wTiny).toNat < wTiny.toNat then ofW wSgn
    else midF b k n
  else endF k n

/-- `endF`. -/
def endB : Exp [.f64, .f64] .f64 :=
  .let_ "a" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "c" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.word wUnit) (v# 1))
    (.flag .invalid (.ite (.ult (.word wInf) (v# 0)) (v# 2) (v# 3)) (.ofBits64 (.word wNaN))) <|
  .ite (.ult (.word wInf) (v# 0)) (.ofBits64 (.word wNaN)) <|
  .ite (.eq (v# 0) (.word wInf))
    (.ite (.eq (v# 1) (.word wUnit)) (.flag .invalid (v# 2) (.ofBits64 (.word wNaN)))
      (.note (.rem "The limits: 0 with the sign of -n.") <| .ofBits64 (.and (.xor (.bits64 (v# 2)) (.word 0xffffffffffffffff#64)) (.word wSgn)))) <|
  .note (.rem "n = 1 or |k| = 1: the integral diverges.") <|
  .flag .divByZero (.f64 0) <|
  .ite (.lt64 (v# 2) (.f64 0x3ff0000000000000)) (.ofBits64 (.word wInf))
    (.ite (.eq (.bits64 (v# 2)) (.word wUnit)) (.ofBits64 (.word wInf)) (.ofBits64 (.word 0xfff0000000000000#64)))

@[inherit_doc endB]
def endC {Γ : List Ty} (k n : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["k", "n"]) "comp_ellint_3_ends" .cold endB (.tcons k (.tcons n .tnil))

theorem endB_eval (k n : Binary64) : endB.evalP rwPool (.cons n (.cons k .nil)) = endF k n := by
  unfold endB endF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem endC_eval {Γ : List Ty} (k n : Exp Γ .f64) (ρ : Env Γ) : (endC k n).evalP rwPool ρ = endF (k.evalP rwPool ρ) (n.evalP rwPool ρ) :=
  (call_ev _ _ _ _ _ ρ).trans (endB_eval _ _)

/-- `midF` on `[…]`, `k` its absolute value. -/
def midC {Γ : List Ty} (b : Bool) (a n : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["vh", "vl", "s1", "s2"]) (compSC b false a n) <|
  .note (.rem "In two steps, as the product of the scales can be subnormal where the result is not.") <|
  .mul64 (.mul64 (.add64 (v# 3) (v# 2)) (v# 1)) (v# 0)

theorem midC_eval {Γ : List Ty} (b : Bool) (a n : Exp Γ .f64) (ρ : Env Γ) (k : Binary64) (h : a.evalP rwPool ρ = ofW (aw k)) :
    (midC b a n).evalP rwPool ρ = midF b k (n.evalP rwPool ρ) := by
  unfold midC midF
  simp only [Exp.evalP, compSC_eval, h]
  rfl

/-- `pi3F` for any program `m` of the integral and `e₁`, `e₂` of the ends: the kernel is slow on the text of the real ones. -/
def pi3Of (e₁ e₂ : Exp [.bv 64, .bv 64, .f64, .f64] .f64) (m : Exp [.f64, .bv 64, .bv 64, .bv 64, .f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .let_ "u" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "w" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.eq (.and (.or (.isub (.word wBelow) (v# 1)) (.isub (.word wMaxF) (v# 0))) (.word wSgn)) (.word 0#64)) true)
    (.ite (.expect (.eq (.bits64 (v# 2)) (.word wUnit)) false) e₁
      (.note (.rem "n > 1 and |k| < 2^-537, with one branch.") <|
       .let_ "t" (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 2)) (v# 1) (.word wTiny)) <|
       .ite (.expect (.ult (v# 0) (.word wTiny)) false)
        (.note (.rem "-k^2/n times an integral of the size of 1: below 2^-1074.") <| .ofBits64 (.word wSgn))
        (.let_ "a" (.ofBits64 (v# 2)) m)))
    (.note (.rem "|k| >= 1, or n infinite or NaN.") e₂)

theorem pi3Of_eval (e₁ e₂ : Exp [.bv 64, .bv 64, .f64, .f64] .f64) (m : Exp [.f64, .bv 64, .bv 64, .bv 64, .f64, .f64] .f64) (k n : Binary64) {x y z : Binary64}
    (h₁ : e₁.evalP rwPool (.cons (aw n) (.cons (aw k) (.cons n (.cons k .nil)))) = x)
    (h₂ : e₂.evalP rwPool (.cons (aw n) (.cons (aw k) (.cons n (.cons k .nil)))) = y)
    (h₃ : m.evalP rwPool (.cons (ofW (aw k)) (.cons (if d64 0x3ff0000000000000 < n then aw k else wTiny) (.cons (aw n) (.cons (aw k) (.cons n (.cons k .nil)))))) = z) :
    (pi3Of e₁ e₂ m).evalP rwPool (.cons n (.cons k .nil)) =
      if (wBelow - aw k ||| (wMaxF - aw n)) &&& wSgn = 0#64 then
        if bw n = wUnit then x else if (if d64 0x3ff0000000000000 < n then aw k else wTiny).toNat < wTiny.toNat then ofW wSgn else z
      else y := by
  subst h₁ h₂ h₃
  unfold pi3Of
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

/-- `pi3F`. -/
def pi3B (b : Bool) : Exp [.f64, .f64] .f64 := pi3Of (endC (v# 3) (v# 2)) (endC (v# 3) (v# 2)) (midC b (v# 0) (v# 4))

theorem pi3B_eval (b : Bool) (k n : Binary64) : (pi3B b).evalP rwPool (.cons n (.cons k .nil)) = pi3F b k n :=
  pi3Of_eval _ _ _ k n (endC_eval _ _ _) (endC_eval _ _ _) (midC_eval b _ _ _ k rfl)

/-- The function. -/
def pi3Fn (b : Bool) (name : String) : Fn2D := ⟨name, pi3B b⟩

theorem pi3Fn_run (b : Bool) (name : String) (k n : Binary64) : (pi3Fn b name).run k n = pi3F b k n :=
  (run_eval _ _ _ _).trans (pi3B_eval b k n)

end Mathri.Special.CompEllint3.F64
