/-
The binary32 program of `comp_ellint_3(k, n)`, and what it computes (`pi3Fn_run`): in binary64, rounded once. With `m = k²`,

- `n < 1`: `p = 1 - n`, `α = 1`, `f = 1`;
- `n > 1`: `p = (n - m)/n`, `α = 0`, `f = -m/n`;

the result is `f` times the integral of `Mathri.Special.CompEllint3.F32.Step` with `b = √(1 - m)` and `P = √p`. One division by
`d = 1` or `n` and one square root of `u·d`, for `p = u/d`, give `P` and `1/P`. The choices between the two are selects.
-/
module

public import Mathri.Special.CompEllint3.F32.Step
public import Mathri.Special.Ellint1.F32.Fn
public import Mathri.F32.Special

@[expose] public section

namespace Mathri.Special.CompEllint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats

/-- `m = k² < 1`, `v` finite and not 1. -/
def mainD (m v : Binary64) : Binary64 :=
  let one := d64 0x3ff0000000000000
  let u := if v < one then one - v else v - m
  let d := if v < one then one else v
  let α := if v < one then one else d64 0
  let e := if v < one then one else -m
  let q := one / d
  let s := ExecFloat.Binary.sqrt (u * d)
  cel (e * q) (ExecFloat.Binary.sqrt (one - m)) (s * q) (s / u) α

/-- `|k| < 1`, `n` finite and not 1. -/
def mainF (k n : Binary32) : Binary32 := rndF (mainD (extF k * extF k) (extF n))

/-- The other inputs. -/
def endF (k n : Binary32) : Binary32 :=
  if 0x3f800000#32 < ax k then F32.nan32
  else if 0x7f800000#32 < ax n then F32.nan32
  else if ax n = 0x7f800000#32 then
    if ax k = 0x3f800000#32 then F32.nan32
    else ExecFloat.Binary.ofNatBits ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) ^^^ 0xffffffff#32) &&& 0x80000000#32).toNat
  else if extF n < d64 0x3ff0000000000000 then F32.inf32
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) = 0x3f800000#32 then F32.inf32
  else F32.ninf32

def pi3F (k n : Binary32) : Binary32 :=
  if (0x3f7fffff#32 - ax k ||| (0x7f7fffff#32 - ax n)) &&& 0x80000000#32 = 0#32 then
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) = 0x3f800000#32 then endF k n else mainF k n
  else endF k n

/-! ## The program -/

variable {Γ : List Ty}

/-- A step on `[W, A, P, b, a]`, `c` the word of `4^j`. -/
def stpIR (c : ℕ) {t : Ty} (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t :=
  .let_ "r" (.div64 (.f64 0x3ff0000000000000) (v# 2)) <|
  .let_ "g" (.mul64 (.mul64 (.mul64 (.f64 c) (v# 5)) (v# 4)) (v# 0)) <|
  .let_ "a" (.mul64 (.add64 (v# 6) (v# 5)) (.f64 0x3fe0000000000000)) <|
  .let_ "b" (.sqrt64 (.mul64 (v# 7) (v# 6))) <|
  .let_ "P" (.add64 (v# 6) (v# 2)) <|
  .let_ "A" (.add64 (v# 6) (.mul64 (v# 5) (v# 4))) <|
  .let_ "W" (.let_ "w" (.add64 (.mul64 (v# 7) (v# 4)) (v# 6)) (.add64 (v# 0) (v# 0))) e

theorem stpIR_eval (pool : ℕ → Binary32) (c : ℕ) {t : Ty} (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t)
    (s : St) (ρ : Env Γ) :
    (stpIR c e).evalP pool (.cons s.W (.cons s.A (.cons s.P (.cons s.b (.cons s.a ρ))))) =
      e.evalP pool (.cons (stp c s).W (.cons (stp c s).A (.cons (stp c s).P (.cons (stp c s).b (.cons (stp c s).a
        (.cons (gF c s (d64 0x3ff0000000000000 / s.P)) (.cons (d64 0x3ff0000000000000 / s.P)
          (.cons s.W (.cons s.A (.cons s.P (.cons s.b (.cons s.a ρ))))))))))) ) := rfl

/-- The last step, which needs no `b`, and the value: on `[W, A, P, b, a]` and `f` at `i`. -/
def lastIR (c : ℕ) (f : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "r" (.div64 (.f64 0x3ff0000000000000) (v# 2)) <|
  .let_ "g" (.mul64 (.mul64 (.mul64 (.f64 c) (v# 5)) (v# 4)) (v# 0)) <|
  .let_ "a" (.mul64 (.add64 (v# 6) (v# 5)) (.f64 0x3fe0000000000000)) <|
  .let_ "P" (.add64 (v# 5) (v# 1)) <|
  .let_ "A" (.add64 (v# 5) (.mul64 (v# 4) (v# 3))) <|
  .let_ "W" (.let_ "w" (.add64 (.mul64 (v# 6) (v# 3)) (v# 5)) (.add64 (v# 0) (v# 0))) <|
  .note (.rem "pi/2 f (A a + W)/(a (a + P)), with the powers of two of the six steps in t = 64 a.") <|
  .let_ "t" (.mul64 (.f64 0x4050000000000000) (v# 3)) <|
  .div64 (.mul64 (.mul64 f (.f64 0x3ff921fb54442d18)) (.add64 (.mul64 (v# 2) (v# 0)) (v# 1))) (.mul64 (v# 0) (.add64 (v# 0) (v# 3)))

/-- The kernel on `[α, r, P, b, f]`. -/
def celIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "g" (.mul64 (v# 3) (v# 1)) <|
  .let_ "a1" (.mul64 (.add64 (.f64 0x3ff0000000000000) (v# 4)) (.f64 0x3fe0000000000000)) <|
  .let_ "b1" (.sqrt64 (v# 5)) <|
  .let_ "P1" (.add64 (v# 5) (v# 2)) <|
  .let_ "A1" (.add64 (v# 4) (.mul64 (v# 5) (v# 5))) <|
  .let_ "W1" (.let_ "w" (.add64 (.mul64 (v# 5) (v# 4)) (v# 6)) (.add64 (v# 0) (v# 0))) <|
  stpIR 0x4010000000000000 <| stpIR 0x4030000000000000 <| stpIR 0x4050000000000000 <| stpIR 0x4070000000000000 <|
  lastIR 0x4090000000000000 (v# 45)

theorem celIR_eval (pool : ℕ → Binary32) (f b P r α : Binary64) (ρ : Env Γ) :
    celIR.evalP pool (.cons α (.cons r (.cons P (.cons b (.cons f ρ))))) = cel f b P r α := by
  unfold celIR
  simp only [Exp.evalP, Env.get]
  refine (stpIR_eval pool _ _ (fst b P r α) _).trans ?_
  refine (stpIR_eval pool _ _ (stp _ _) _).trans ?_
  refine (stpIR_eval pool _ _ (stp _ (stp _ _)) _).trans ?_
  refine (stpIR_eval pool _ _ (stp _ (stp _ (stp _ _))) _).trans ?_
  rfl

/-- `v < 1`, `n` at `i` as a binary64. -/
abbrev lt1 (v : Exp Γ .f64) : Exp Γ .bool := .lt64 v (.f64 0x3ff0000000000000)

/-- On `[m, v]`. -/
def coreIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "n < 1: the integral itself, P^2 = 1 - n. n > 1: the principal value is -m/n times that of sin^2 over 1 - (m/n) sin^2,\n\
   P^2 = (n - m)/n. In both P^2 = u/d.") <|
  .let_ "um" (.sub64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .let_ "up" (.sub64 (v# 2) (v# 1)) <|
  .let_ "mm" (.neg64 (v# 2)) <|
  -- [mm, up, um, m, v]
  .let_ "u" (.ite (lt1 (v# 4)) (v# 2) (v# 1)) <|
  .let_ "d" (.ite (lt1 (v# 5)) (.f64 0x3ff0000000000000) (v# 5)) <|
  .let_ "al" (.ite (lt1 (v# 6)) (.f64 0x3ff0000000000000) (.f64 0)) <|
  .let_ "e" (.ite (lt1 (v# 7)) (.f64 0x3ff0000000000000) (v# 3)) <|
  -- [e, al, d, u, mm, up, um, m, v]
  .let_ "q" (.div64 (.f64 0x3ff0000000000000) (v# 2)) <|
  .let_ "s" (.sqrt64 (.mul64 (v# 4) (v# 3))) <|
  -- [s, q, e, al, d, u, mm, up, um, m, v]
  .note (.rem "Six steps of the arithmetic-geometric mean on a = 1, b = sqrt(1 - m) with P -> (P + ab/P)/2, A -> (A + W/P)/2 and\n\
   W -> (A ab/P + W)/2, which keep the integral of (A a^2 cos^2 + W P sin^2)/((a^2 cos^2 + P^2 sin^2) sqrt(a^2 cos^2 + b^2 sin^2)).\n\
   After step j, P and A hold 2^j times and W 4^j times their values, which saves the halvings.") <|
  .let_ "f" (.mul64 (v# 2) (v# 1)) <|
  .let_ "b" (.sqrt64 (.sub64 (.f64 0x3ff0000000000000) (v# 10))) <|
  .let_ "P" (.mul64 (v# 2) (v# 3)) <|
  .let_ "r" (.div64 (v# 3) (v# 8)) <|
  .let_ "A" (v# 7) celIR

theorem coreIR_eval (pool : ℕ → Binary32) (m v : Binary64) (ρ : Env Γ) : coreIR.evalP pool (.cons m (.cons v ρ)) = mainD m v := by
  unfold coreIR mainD lt1
  simp only [Exp.evalP, Env.get, celIR_eval, decide_eq_true_eq]

/-- On `[n, k]`. -/
def mainIR : Exp (.f32 :: .f32 :: Γ) .f32 :=
  .let_ "K" (.ext (v# 1)) <| .let_ "v" (.ext (v# 1)) <|
  .note (.rem "m = k^2 is exact.") <|
  .let_ "m" (.mul64 (v# 1) (v# 1)) <|
  .rnd coreIR

theorem mainIR_eval (pool : ℕ → Binary32) (k n : Binary32) (ρ : Env Γ) :
    mainIR.evalP pool (.cons n (.cons k ρ)) = mainF k n := by
  unfold mainIR mainF
  simp only [Exp.evalP, Env.get, coreIR_eval]
  rfl

def isOne (n : Exp Γ .f32) : Exp Γ .bool := .eq (.bits n) (.word 0x3f800000#32)

/-- On `[n, k]`. -/
def endIR : Exp [.f32, .f32] .f32 :=
  .let_ "an" (.and (.bits (v# 0)) (.word 0x7fffffff#32)) <| .let_ "ak" (.and (.bits (v# 2)) (.word 0x7fffffff#32)) <|
  -- [ak, an, n, k]
  .ite (.ult (.word 0x3f800000#32) (v# 0))
    (.flag .invalid (.ite (.ult (.word 0x7f800000#32) (v# 1)) (v# 2) (v# 3)) (.ofBits (.word 0x7fc00000#32))) <|
  .ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32)) <|
  .ite (.eq (v# 1) (.word 0x7f800000#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))
      (.note (.rem "The limits: 0 with the sign of -n.") <| .ofBits (.and (.xor (.bits (v# 2)) (.word 0xffffffff#32)) (.word 0x80000000#32)))) <|
  .note (.rem "n = 1 or |k| = 1: the integral diverges.") <|
  .flag .divByZero (.f64 0) <|
  .ite (lt1 (.ext (v# 2))) (.ofBits (.word 0x7f800000#32)) (.ite (isOne (v# 2)) (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0xff800000#32)))

theorem endIR_eval (pool : ℕ → Binary32) (k n : Binary32) : endIR.evalP pool (.cons n (.cons k .nil)) = endF k n := by
  unfold endIR endF lt1 isOne ax
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ← BitVec.lt_def]
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffff#32 = ak
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) &&& 0x7fffffff#32 = an
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits n) = w
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) fun _ => rfl) fun _ => ?_
  exact ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => rfl

def endAt (k n : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) (params := ["k", "n"]) "comp_ellint_3f_ends" .cold endIR (.tcons k (.tcons n .tnil))

private theorem call2 (pool : ℕ → Binary32) (body : Exp [.f32, .f32] .f32) (nm : String) (a b : Exp Γ .f32) (ρ : Env Γ) :
    (Exp.call (ps := [.f32, .f32]) (params := ["k", "n"]) nm .cold body (.tcons a (.tcons b .tnil))).evalP pool ρ =
      body.evalP pool (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil)) := rfl

private theorem endAt_eval (pool : ℕ → Binary32) (a b : Exp Γ .f32) (ρ : Env Γ) :
    (endAt a b).evalP pool ρ = endF (a.evalP pool ρ) (b.evalP pool ρ) := by
  exact (call2 pool endIR _ a b ρ).trans (endIR_eval pool _ _)

/-- On `[n, k]`. -/
def pi3IR : Exp [.f32, .f32] .f32 :=
  .ite (.expect (.eq (.and (.or (.isub (.word 0x3f7fffff#32) (.and (.bits (v# 1)) (.word 0x7fffffff#32)))
      (.isub (.word 0x7f7fffff#32) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))) (.word 0x80000000#32)) (.word 0#32)) true)
    (.ite (.expect (isOne (v# 0)) false) (endAt (v# 1) (v# 0)) mainIR)
    (.note (.rem "|k| >= 1, or n infinite or NaN.") (endAt (v# 1) (v# 0)))

theorem pi3IR_eval (pool : ℕ → Binary32) (k n : Binary32) : pi3IR.evalP pool (.cons n (.cons k .nil)) = pi3F k n := by
  simp only [pi3IR, pi3F, isOne, Exp.evalP, Env.get, decide_eq_true_eq, endAt_eval, mainIR_eval, ax]
  exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) fun _ => rfl) fun _ => rfl

/-- The function. -/
def pi3Fn (name : String) : Fn2 := ⟨name, pi3IR⟩

private theorem run_eq (nm : String) (e : Exp [.f32, .f32] .f32) (k n : Binary32) :
    (Fn2.mk nm e).run k n = e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons k .nil)) := rfl

theorem pi3Fn_run (name : String) (k n : Binary32) : (pi3Fn name).run k n = pi3F k n := by
  rw [pi3Fn, run_eq, pi3IR_eval]

end Mathri.Special.CompEllint3.F32
