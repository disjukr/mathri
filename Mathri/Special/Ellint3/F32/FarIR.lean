/-
`ellint_3f` at the inputs that are out of line (`farF`), and its program (`farIR`): `|φ| < 2^-12`, `|k| = 1`, `ν = 1`, what is infinite
or a NaN; with FMA also `|φ| ≥ 2^20`.
-/
module

public import Mathri.Special.Ellint3.F32.RedIR
public import Mathri.Special.Ellint3.F32.OneOne
public import Mathri.Special.Ellint3.F32.Tiny
public import Mathri.Special.Ellint1.F32.Fn
public import Mathri.Special.F64.CallD

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 Mathri.Sin.Row Mathri.Special.Sincos FloatLib.Floats

/-- The word. -/
def wd (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

def ofW32 (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- `±∞` or a NaN, where the integral diverges or `φ` is infinite. -/
def infF (k n x : Binary32) : Binary32 :=
  if one < extF n then
    if ax x = 0x7f800000#32 then if ax k = 0#32 then F32.nan32 else ofW32 (((wd x &&& 0x80000000#32) ||| 0x7f800000#32) ^^^ 0x80000000#32)
    else ofW32 (((wd x &&& 0x80000000#32) ||| 0x7f800000#32) ^^^ 0x80000000#32)
  else ofW32 ((wd x &&& 0x80000000#32) ||| 0x7f800000#32)

/-- `ν` infinite, `φ` not 0. -/
def nuF (k n x : Binary32) : Binary32 :=
  if ax x = 0x7f800000#32 then F32.nan32
  else if ax k = 0x3f800000#32 then
    if ax x < 0x3fc90fdb#32 then ofW32 ((wd x ^^^ (wd n ^^^ 0xffffffff#32)) &&& 0x80000000#32) else F32.nan32
  else ofW32 ((wd x ^^^ (wd n ^^^ 0xffffffff#32)) &&& 0x80000000#32)

/-- `|φ| ≥ 2^-26`. -/
def regF (b : Bool) (sinD cosD : Binary64 → Binary64) (k n x : Binary32) : Binary32 :=
  if ax k = 0x3f800000#32 then
    if wd n = 0x3f800000#32 then rndF (onD (sinD (extF x)) (cosD (extF x))) else mainF b x (sinD (extF x)) (cosD (extF x)) (sqK k) (extF n)
  else mainF b x (sinD (extF x)) (cosD (extF x)) (sqK k) (extF n)

/-- `0 < |φ| < 2^-12`. -/
def tinF (b : Bool) (sinD cosD : Binary64 → Binary64) (k n x : Binary32) : Binary32 :=
  if d64 0x3e50000000000000 < ExecFloat.Binary.abs (extF n) * (extF x * extF x) then
    if ax x < 0x32800000#32 then rndF (tnD (extF n) (sqK k) (extF x)) else regF b sinD cosD k n x
  else x

/-- `|k| ≤ 1`, `ν` finite, `0 < |φ|` finite, and none of the cases of `infF`. -/
def finF (b : Bool) (sinD cosD : Binary64 → Binary64) (k n x : Binary32) : Binary32 :=
  if ax x < 0x39800000#32 then
    if d64 0x3e50000000000000 < ExecFloat.Binary.abs (extF n) * (extF x * extF x) then
      if ax x < 0x32800000#32 then rndF (tnD (extF n) (sqK k) (extF x)) else regF b sinD cosD k n x
    else x
  else regF b sinD cosD k n x

def farF (b : Bool) (sinD cosD : Binary64 → Binary64) (k n x : Binary32) : Binary32 :=
  if 0x3f800000#32 < ax k then F32.nan32
  else if 0x7f800000#32 < ax n then F32.nan32
  else if 0x7f800000#32 < ax x then F32.nan32
  else if ax x = 0#32 then x
  else if ax n = 0x7f800000#32 then nuF k n x
  else if ax x < 0x39800000#32 then tinF b sinD cosD k n x
  else if ax x < 0x3fc90fdb#32 then regF b sinD cosD k n x
  else if ax x = 0x7f800000#32 then infF k n x
  else if ax k = 0x3f800000#32 then infF k n x
  else if wd n = 0x3f800000#32 then infF k n x
  else regF b sinD cosD k n x

/-! ## The program -/

variable {Γ : List Ty}

/-- The constants of binary32. -/
abbrev pool0 : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-- `onD`, on `[c, s]`. -/
def onIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "nu = 1, |k| = 1: (sin/cos^2 + artanh(sin))/2.") <|
  .let_ "a" (.ite (.lt64 (v# 1) (.f64 0)) (.neg64 (v# 1)) (v# 1)) <|
  .let_ "q" (.div64 (.f64 0x3ff0000000000000) (.mul64 (v# 1) (v# 1))) <|
  .mul64 (v# 3) (.mul64 (.f64 0x3fe0000000000000) (.add64 (v# 0) (.div64 (.mul64 (.f64 0x3fe0000000000000)
    (lgIR true (.mul64 (.mul64 (.mul64 (.f64 0x4000000000000000) (v# 1)) (.add64 (.f64 0x3ff0000000000000) (v# 1))) (v# 0)))) (v# 1))))

theorem onIR_eval (pool : ℕ → Binary32) (s c : Binary64) (ρ : Env Γ) : onIR.evalP pool (.cons c (.cons s ρ)) = onD s c := by
  unfold onIR onD
  simp only [Exp.evalP, Env.get, lgIR_eval, decide_eq_true_eq]

/-- `tnD`, on `[X, m, v]`. -/
def tnIR : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "|phi| < 2^-26 and |nu| > 2^26: phi T with cos(phi) = Delta = 1. The rest is negligible.") <|
  .let_ "s2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "oN" (.ite (.lt64 (v# 2) (.mul64 (v# 3) (v# 3))) (.mul64 (.sub64 (v# 3) (v# 2)) (.div64 (.f64 0x3ff0000000000000) (v# 3)))
    (.sub64 (.f64 0x3ff0000000000000) (v# 3))) <|
  .mul64 (v# 2) (tauAt true (.f64 0x3ff0000000000000) (.f64 0x3ff0000000000000) (v# 1) (.sub64 (v# 4) (.f64 0x3ff0000000000000)) (v# 0)
    (.add64 (.mul64 (.f64 0x3ff0000000000000) (.f64 0x3ff0000000000000)) (.mul64 (v# 0) (v# 1))))

theorem tnIR_eval (pool : ℕ → Binary32) (X m v : Binary64) (ρ : Env Γ) : tnIR.evalP pool (.cons X (.cons m (.cons v ρ))) = tnD v m X := by
  unfold tnIR tnD pP pO
  simp only [Exp.evalP, Env.get, tauAt_eval, decide_eq_true_eq]

def axE (x : Exp Γ .f32) : Exp Γ .u32 := .and (.bits x) (.word 0x7fffffff#32)

def nanE : Exp Γ .f32 := .ofBits (.word 0x7fc00000#32)

theorem nanE_eval (pool : ℕ → Binary32) (ρ : Env Γ) : (nanE : Exp Γ .f32).evalP pool ρ = F32.nan32 := rfl

/-- What `simp` leaves of `.bits`. -/
theorem wd_e (x : Binary32) : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wd x := rfl

/-- `infF`, on `[ax, ak, x, n, k]`. -/
def infIR : Exp (.u32 :: .u32 :: .f32 :: .f32 :: .f32 :: Γ) .f32 :=
  .note (.rem "+-inf with the sign of phi, the other sign for nu > 1.") <|
  .let_ "si" (.or (.and (.bits (v# 2)) (.word 0x80000000#32)) (.word 0x7f800000#32)) <|
  .ite (.lt64 (.f64 0x3ff0000000000000) (.ext (v# 4)))
    (.ite (.eq (v# 1) (.word 0x7f800000#32))
      (.ite (.eq (v# 2) (.word 0#32)) (.flag .invalid (v# 3) nanE) (.ofBits (.xor (v# 0) (.word 0x80000000#32))))
      (.flag .divByZero (.f64 0) (.ofBits (.xor (v# 0) (.word 0x80000000#32)))))
    (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.ofBits (v# 0)) (.flag .divByZero (.f64 0) (.ofBits (v# 0))))

theorem infIR_eval (pool : ℕ → Binary32) (k n x : Binary32) (ρ : Env Γ) :
    infIR.evalP pool (.cons (ax x) (.cons (ax k) (.cons x (.cons n (.cons k ρ))))) = infF k n x := by
  unfold infIR infF nanE wd ofW32
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_self]
  rfl

/-- `nuF`, on `[ax, ak, x, n, k]`. -/
def nuIR : Exp (.u32 :: .u32 :: .f32 :: .f32 :: .f32 :: Γ) .f32 :=
  .note (.rem "nu infinite: a zero with the sign of phi, the other sign for nu > 1. No limit where the integral diverges for every nu.") <|
  .let_ "z" (.and (.xor (.bits (v# 2)) (.xor (.bits (v# 3)) (.word 0xffffffff#32))) (.word 0x80000000#32)) <|
  .ite (.eq (v# 1) (.word 0x7f800000#32)) (.flag .invalid (v# 4) nanE)
    (.ite (.eq (v# 2) (.word 0x3f800000#32)) (.ite (.ult (v# 1) (.word 0x3fc90fdb#32)) (.ofBits (v# 0)) (.flag .invalid (v# 4) nanE)) (.ofBits (v# 0)))

theorem nuIR_eval (pool : ℕ → Binary32) (k n x : Binary32) (ρ : Env Γ) :
    nuIR.evalP pool (.cons (ax x) (.cons (ax k) (.cons x (.cons n (.cons k ρ))))) = nuF k n x := by
  unfold nuIR nuF nanE wd ofW32
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ← BitVec.lt_def]
  rfl

/-- `ν = 1`, `|k| = 1`, or the main program; on `[m, X, v, ax, ak, x, n, k]`. -/
def regIR (b : Bool) (sn cn : String) (S Cs : Fn1D) : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f32 :: .f32 :: .f32 :: Γ) .f32 :=
  .let_ "s" (callD sn S (v# 1)) <| .let_ "c" (callD cn Cs (v# 2)) <|
  -- [c, s, m, X, v, ax, ak, x, n, k]
  .ite (.eq (v# 6) (.word 0x3f800000#32))
    (.ite (.eq (.bits (v# 8)) (.word 0x3f800000#32)) (.rnd onIR) (mainAt b (v# 7) (v# 1) (v# 0) (v# 2) (v# 4)))
    (mainAt b (v# 7) (v# 1) (v# 0) (v# 2) (v# 4))

theorem regIR_eval (b : Bool) (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) (ρ : Env Γ) :
    (regIR b sn cn S Cs).evalP pool0 (.cons (sqK k) (.cons (extF x) (.cons (extF n) (.cons (ax x) (.cons (ax k) (.cons x (.cons n (.cons k ρ)))))))) =
      regF b S.run Cs.run k n x := by
  have cs : ∀ {Δ : List Ty} (nm : String) (F : Fn1D) (a : Exp Δ .f64) (ρ : Env Δ), (callD nm F a).evalP pool0 ρ = F.run (a.evalP pool0 ρ) := fun _ _ _ _ => rfl
  unfold regIR regF
  simp only [e_let, e_ite, e_rnd, cs, mainAt_eval, onIR_eval]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, wd_e]

/-- `f`, on `[ax, ak, x, n, k]`, as a function out of line. -/
def cal5 (nm : String) (f : Exp [.u32, .u32, .f32, .f32, .f32] .f32) : Exp [.u32, .u32, .f32, .f32, .f32] .f32 :=
  .call (ps := [.f32, .f32, .f32, .u32, .u32]) (params := ["k", "nu", "phi", "ak", "axx"]) nm .cold
    f (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

theorem cal5_eval (nm : String) (f : Exp [.u32, .u32, .f32, .f32, .f32] .f32) (a c : BitVec 32) (k n x : Binary32) :
    (cal5 nm f).evalP pool0 (.cons a (.cons c (.cons x (.cons n (.cons k .nil))))) = f.evalP pool0 (.cons a (.cons c (.cons x (.cons n (.cons k .nil))))) := rfl

/-- `regF`. -/
def regC (b : Bool) (sn cn : String) (S Cs : Fn1D) : Exp [.u32, .u32, .f32, .f32, .f32] .f32 :=
  cal5 (if b then "ellint_3f_full" else "ellint_3f_nofma_full") <|
    .let_ "v" (.ext (v# 3)) <| .let_ "X" (.ext (v# 3)) <| .let_ "m" (.let_ "K" (.ext (v# 6)) (.mul64 (v# 0) (v# 0))) (regIR b sn cn S Cs)

theorem regC_eval (b : Bool) (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) :
    (regC b sn cn S Cs).evalP pool0 (.cons (ax x) (.cons (ax k) (.cons x (.cons n (.cons k .nil))))) = regF b S.run Cs.run k n x := by
  unfold regC
  rw [cal5_eval]
  simp only [e_let, e_ext, e_mul]
  exact regIR_eval b sn cn S Cs k n x .nil

/-- `tinF`. -/
def tinC (b : Bool) (sn cn : String) (S Cs : Fn1D) : Exp [.u32, .u32, .f32, .f32, .f32] .f32 :=
  cal5 (if b then "ellint_3f_small" else "ellint_3f_nofma_small") <|
    .note (.rem "|phi| < 2^-12: phi for |nu| phi^2 <= 2^-26.") <|
    .ite (.lt64 (.f64 0x3e50000000000000) (.mul64 (absIR (.ext (v# 3))) (.mul64 (.ext (v# 2)) (.ext (v# 2)))))
      (.ite (.ult (v# 0) (.word 0x32800000#32))
        (.rnd (.let_ "nu" (.ext (v# 3)) <| .let_ "mt" (.let_ "K" (.ext (v# 5)) (.mul64 (v# 0) (v# 0))) <| .let_ "Xt" (.ext (v# 4)) tnIR)) (regC b sn cn S Cs))
      (v# 2)

theorem tinC_eval (b : Bool) (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) :
    (tinC b sn cn S Cs).evalP pool0 (.cons (ax x) (.cons (ax k) (.cons x (.cons n (.cons k .nil))))) = tinF b S.run Cs.run k n x := by
  unfold tinC
  rw [cal5_eval]
  unfold tinF sqK
  simp only [Exp.evalP, Env.get, tnIR_eval, absIR_eval, regC_eval, decide_eq_true_eq, ← BitVec.lt_def]
  rfl

/-- `infF`. -/
def infC : Exp [.u32, .u32, .f32, .f32, .f32] .f32 := cal5 "ellint_3f_inf" infIR

theorem infC_eval (k n x : Binary32) : infC.evalP pool0 (.cons (ax x) (.cons (ax k) (.cons x (.cons n (.cons k .nil))))) = infF k n x := by
  unfold infC
  rw [cal5_eval]
  exact infIR_eval _ k n x .nil

/-- `farF`, on `[x, n, k]`. -/
def farIR (b : Bool) (sn cn : String) (S Cs : Fn1D) : Exp [.f32, .f32, .f32] .f32 :=
  .let_ "ak" (axE (v# 2)) <| .let_ "axx" (axE (v# 1)) <|
  -- [ax, ak, x, n, k]
  .ite (.ult (.word 0x3f800000#32) (v# 1)) (.flag .invalid (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.f32 0) (v# 4)) nanE) <|
  .ite (.ult (.word 0x7f800000#32) (axE (v# 3))) nanE <|
  .ite (.ult (.word 0x7f800000#32) (v# 0)) nanE <|
  .ite (.eq (v# 0) (.word 0#32)) (v# 2) <|
  .ite (.eq (axE (v# 3)) (.word 0x7f800000#32)) nuIR <|
  .ite (.ult (v# 0) (.word 0x39800000#32)) (tinC b sn cn S Cs) <|
  .ite (.ult (v# 0) (.word 0x3fc90fdb#32)) (regC b sn cn S Cs) <|
  .ite (.eq (v# 0) (.word 0x7f800000#32)) infC <|
  .ite (.eq (v# 1) (.word 0x3f800000#32)) infC <|
  .ite (.eq (.bits (v# 3)) (.word 0x3f800000#32)) infC (regC b sn cn S Cs)

theorem farIR_eval (b : Bool) (sn cn : String) (S Cs : Fn1D) (k n x : Binary32) :
    (farIR b sn cn S Cs).evalP pool0 (.cons x (.cons n (.cons k .nil))) = farF b S.run Cs.run k n x := by
  have a : ∀ {Δ : List Ty} (ρ : Env Δ) (y : Exp Δ .f32), (axE y).evalP pool0 ρ = ax (y.evalP pool0 ρ) := fun _ _ => rfl
  unfold farIR farF
  simp only [e_let, e_ite, nanE_eval]
  simp only [Exp.evalP, Env.get, a, tinC_eval, regC_eval, infC_eval, nuIR_eval, nanE_eval, wd_e, decide_eq_true_eq, ← BitVec.lt_def]

end Mathri.Special.Ellint3.F32
