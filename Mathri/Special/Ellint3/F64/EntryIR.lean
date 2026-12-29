/-
The entry of the binary64 `ellint_3` (`pi3Fn`, `pi3Fn_run`): one comparison of words finds the usual arguments, `φ` itself is the answer for
most of the tiny ones, and `farC` is out of line.
-/
module

public import Mathri.Special.Ellint3.F64.ShellIR
public import Mathri.IR.Three
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW)

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

variable {Qc : QE} {Q : QF}

/-- Its top bit is 0 for the usual arguments, `ν = 1` with them. -/
def hotW (k n x : Binary64) : BitVec 64 :=
  ((0x3fefffffffffffff#64 - aw k) ||| (aw x - 0x3e50000000000000#64)) ||| ((0x58efffffffffffff#64 - aw x) ||| (0x4f9fffffffffffff#64 - aw n))

theorem top_or (a b : BitVec 64) : a ||| b < 0x8000000000000000#64 ↔ a < 0x8000000000000000#64 ∧ b < 0x8000000000000000#64 := by
  have t : ∀ a : BitVec 64, a < 0x8000000000000000#64 ↔ a.msb = false := fun a => by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.lt_def, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega
  rw [t, t, t, BitVec.msb_or, Bool.or_eq_false_iff]

theorem top_sub {a c : BitVec 64} (ha : a.toNat < 2 ^ 63) (hc : c.toNat < 2 ^ 63) : c - a < 0x8000000000000000#64 ↔ a.toNat ≤ c.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_sub, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega

theorem hot_iff (k n x : Binary64) : hotW k n x < 0x8000000000000000#64 ↔
    aw k < 0x3ff0000000000000#64 ∧ 0x3e50000000000000#64 ≤ aw x ∧ aw x < 0x58f0000000000000#64 ∧ aw n < 0x4fa0000000000000#64 := by
  unfold hotW
  rw [top_or, top_or, top_or, top_sub (aw_63 k) (by decide), top_sub (by decide) (aw_63 x), top_sub (aw_63 x) (by decide), top_sub (aw_63 n) (by decide),
    BitVec.lt_def, BitVec.le_def, BitVec.lt_def, BitVec.lt_def]
  rw [show (0x3fefffffffffffff#64).toNat = (0x3ff0000000000000#64).toNat - 1 from rfl, show (0x58efffffffffffff#64).toNat = (0x58f0000000000000#64).toNat - 1 from rfl,
    show (0x4f9fffffffffffff#64).toNat = (0x4fa0000000000000#64).toNat - 1 from rfl]
  have a : 0 < (0x3ff0000000000000#64).toNat ∧ 0 < (0x58f0000000000000#64).toNat ∧ 0 < (0x4fa0000000000000#64).toNat := by decide
  generalize (0x3ff0000000000000#64).toNat = A at *
  generalize (0x58f0000000000000#64).toNat = B at *
  generalize (0x4fa0000000000000#64).toNat = C at *
  omega

/-- `|ν|φ²` in the test of the tiny amplitudes, 1 for the others. -/
def qk (n x : Binary64) : Binary64 :=
  if 0x7fffffffffffffff#64 < (aw x - 0x3e50000000000000#64) &&& (aw n - 0x7ff0000000000000#64) then ofW (aw n) * ofW (aw x) * ofW (aw x)
  else d64 0x3ff0000000000000

theorem qk_iff (n x : Binary64) : qk n x < d64 0x3c60000000000000 ↔ Quick n x := by
  have t : ∀ a : BitVec 64, 0x7fffffffffffffff#64 < a ↔ a.msb = true := fun a => by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.lt_def, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  have s : ∀ {a c : BitVec 64}, a.toNat < 2 ^ 63 → c.toNat < 2 ^ 63 → ((a - c).msb = true ↔ a < c) := fun {a c} ha hc => by
    rw [← t, BitVec.lt_def, BitVec.lt_def, BitVec.toNat_sub, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  have key : 0x7fffffffffffffff#64 < (aw x - 0x3e50000000000000#64) &&& (aw n - 0x7ff0000000000000#64) ↔ aw x < 0x3e50000000000000#64 ∧ aw n < 0x7ff0000000000000#64 := by
    rw [t, BitVec.msb_and, Bool.and_eq_true, s (aw_63 x) (by decide), s (aw_63 n) (by decide)]
  unfold qk Quick
  rw [ofW_aw, ofW_aw]
  by_cases h : aw x < 0x3e50000000000000#64 ∧ aw n < 0x7ff0000000000000#64
  · rw [ite_eq_left (key.2 h)]; exact ⟨fun u => ⟨h.1, h.2, u⟩, fun u => u.2.2⟩
  · rw [ite_eq_right (mt key.1 h)]; exact ⟨fun u => absurd u (by decide +kernel), fun u => absurd ⟨u.1, u.2.1⟩ h⟩

/-- The entry around any programs `H` and `F` of the usual arguments and of the others, on `[a, X, ax, an, ak, x, n, k]`. -/
def pi3Of (H F : Exp [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] .f64) : Exp [.f64, .f64, .f64] .f64 :=
  .let_ "ak" (awE (v# 2)) <| .let_ "an" (awE (v# 2)) <| .let_ "ax" (awE (v# 2)) <|
  .let_ "X" (.ofBits64 (v# 0)) <| .let_ "a" (.ofBits64 (v# 3)) <|
  .note (.rem "|k| < 1, 2^-26 <= |phi| < 2^400 and |nu| < 2^251. The function is odd in phi.") <|
  .ite (.expect (.ult (.or (.or (.isub (.word 0x3fefffffffffffff#64) (v# 4)) (.isub (v# 2) (.word 0x3e50000000000000#64)))
      (.or (.isub (.word 0x58efffffffffffff#64) (v# 2)) (.isub (.word 0x4f9fffffffffffff#64) (v# 3)))) (.word 0x8000000000000000#64)) true)
    (.ite (.expect (.eq (.bits64 (v# 6)) (.word 0x3ff0000000000000#64)) false)
      (.ofBits64 (.xor (.bits64 F) (.xor (.bits64 (v# 5)) (v# 2)))) (.ofBits64 (.xor (.bits64 H) (.xor (.bits64 (v# 5)) (v# 2))))) <|
  .ite (.expect (.ult (.word 0x3ff0000000000000#64) (v# 4)) false)
    (.note (.rem "|k| > 1 and a NaN k.") <| .flag .invalid (v# 7) <| .ofBits64 (.or (.bits64 (v# 5)) (.word 0x7ff8000000000000#64))) <|
  .note (.rem "|phi| < 2^-26 with |nu| phi^2 < 2^-57: phi.") <|
  .ite (.lt64 (.let_ "t" (.mul64 (.mul64 (.ofBits64 (v# 3)) (v# 1)) (v# 1)) <|
      .ite (.ult (.word 0x7fffffffffffffff#64) (.and (.isub (v# 3) (.word 0x3e50000000000000#64)) (.isub (v# 4) (.word 0x7ff0000000000000#64))))
        (v# 0) (.f64 0x3ff0000000000000)) (.f64 0x3c60000000000000)) (v# 5)
    (.ofBits64 (.xor (.bits64 F) (.xor (.bits64 (v# 5)) (v# 2))))

/-- `pi3Of` on opaque programs. -/
private theorem pi3Of_eval (H F : Exp [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] .f64) (k n x : Binary64) :
    (pi3Of H F).evalP rwPool (.cons x (.cons n (.cons k .nil))) =
      let ρ : Env [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] := .cons (ofW (aw k)) (.cons (ofW (aw x)) (.cons (aw x) (.cons (aw n) (.cons (aw k) (.cons x (.cons n (.cons k .nil)))))))
      if hotW k n x < 0x8000000000000000#64 then
        if bw n = 0x3ff0000000000000#64 then ofW (bw (F.evalP rwPool ρ) ^^^ (bw x ^^^ aw x)) else ofW (bw (H.evalP rwPool ρ) ^^^ (bw x ^^^ aw x))
      else if 0x3ff0000000000000#64 < aw k then ofW (bw x ||| 0x7ff8000000000000#64)
      else if qk n x < d64 0x3c60000000000000 then x else ofW (bw (F.evalP rwPool ρ) ^^^ (bw x ^^^ aw x)) := by
  simp only [pi3Of, awE_eval, Exp.evalP, Env.get, ← BitVec.lt_def, decide_eq_true_eq]
  rfl

/-- **The function.** -/
def pi3Fn (b : Bool) (W : L64Words) (Qc : QE) (name : String) : Fn3D :=
  ⟨name, pi3Of (hotE b Qc (v# 0) (v# 6) (v# 1)) (farC b W Qc (v# 0) (v# 6) (v# 1))⟩

/-- The choices of the entry are those of `pi3F`. -/
private theorem entry_eq (b : Bool) (W : L64Words) (k n x : Binary64) :
    (if hotW k n x < 0x8000000000000000#64 then
        if bw n = 0x3ff0000000000000#64 then ofW (bw (farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x)) ^^^ (bw x ^^^ aw x))
        else ofW (bw (hotF b Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x)) ^^^ (bw x ^^^ aw x))
      else if 0x3ff0000000000000#64 < aw k then ofW (bw x ||| 0x7ff8000000000000#64)
      else if qk n x < d64 0x3c60000000000000 then x
      else ofW (bw (farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x)) ^^^ (bw x ^^^ aw x))) = pi3F b W Q k n x := by
  unfold pi3F
  dsimp only
  have hot : Hot k n x ↔ hotW k n x < 0x8000000000000000#64 ∧ ¬bw n = 0x3ff0000000000000#64 := by
    rw [hot_iff]; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩, fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
  generalize farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) = u
  generalize hotF b Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x) = v
  by_cases c : hotW k n x < 0x8000000000000000#64
  · obtain ⟨a1, a2, -⟩ := (hot_iff k n x).1 c
    have nq : ¬Quick n x := fun q => absurd q.1 (BitVec.not_lt.2 a2)
    rw [ite_eq_left c, ite_eq_right (BitVec.lt_asymm a1), ite_eq_right nq]
    by_cases d : bw n = 0x3ff0000000000000#64
    · rw [ite_eq_left d, ite_eq_right fun t => (hot.1 t).2 d]
    · rw [ite_eq_right d, ite_eq_left (hot.2 ⟨c, d⟩)]
  · rw [ite_eq_right c, ite_eq_right fun t => c (hot.1 t).1]
    by_cases a : 0x3ff0000000000000#64 < aw k
    · rw [ite_eq_left a, ite_eq_left a]
    · rw [ite_eq_right a, ite_eq_right a]
      by_cases q : Quick n x
      · rw [ite_eq_left q, ite_eq_left ((qk_iff n x).2 q)]
      · rw [ite_eq_right q, ite_eq_right (mt (qk_iff n x).1 q)]

private theorem run3 (name : String) (e : Exp [.f64, .f64, .f64] .f64) (k n x : Binary64) :
    (Fn3D.mk name e).run k n x = e.evalP rwPool (.cons x (.cons n (.cons k .nil))) := rfl

private theorem at_env {y a X x n k : Binary64} {ax an ak : BitVec 64} {f : Binary64 → Binary64 → Binary64 → Binary64}
    (h : y = f ((v# 0 : Exp [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] .f64).evalP rwPool (.cons a (.cons X (.cons ax (.cons an (.cons ak (.cons x (.cons n (.cons k .nil)))))))))
      ((v# 6 : Exp [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] .f64).evalP rwPool (.cons a (.cons X (.cons ax (.cons an (.cons ak (.cons x (.cons n (.cons k .nil)))))))))
      ((v# 1 : Exp [.f64, .f64, .u64, .u64, .u64, .f64, .f64, .f64] .f64).evalP rwPool (.cons a (.cons X (.cons ax (.cons an (.cons ak (.cons x (.cons n (.cons k .nil)))))))))) :
    y = f a n X := h

theorem pi3Fn_run (b : Bool) (W : L64Words) (h : QEv Qc Q) (name : String) (k n x : Binary64) : (pi3Fn b W Qc name).run k n x = pi3F b W Q k n x := by
  unfold pi3Fn
  rw [run3, pi3Of_eval]
  dsimp only
  rw [at_env (f := hotF b Q) (hotE_eval b h _ _ _ _), at_env (f := farF b W Q) (farC_eval b W h _ _ _ _), ofW_aw, ofW_aw]
  exact entry_eq b W k n x

end Mathri.Special.Ellint3.F64
