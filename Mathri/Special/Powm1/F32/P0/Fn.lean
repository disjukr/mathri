/-
The program of `powm1f`, `x^y - 1`, in binary64. On finite nonzero `x` and `y`, with `s = -1` for `x < 0` and an
odd `y`, else 1,

    T = y·l(|x|)                     l a binary64 log, within 2^3 ulp
    E = e(T)                         e a binary64 expm1, within 2^17 ulp
    the result is E, or -2 - min(E, 2^200) for s = -1, rounded to binary32

A negative `x` goes to a function of its own (`negIR`), with the test of `y`. The rest, and a negative `x` with
`y` no integer, is C's `pow` (the shell of `powf`, `Mathri.Pow.powfG`, around a core that no such input
reaches) less 1.
-/
module

public import Mathri.Special.Powm1.Spec
public import Mathri.Special.F32.Pair
public import Mathri.Pow.F32.Fn
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Powm1.F32

open Mathri.IR Mathri.F32 Mathri.F32.Pair FloatLib.Floats Mathri.Pow
open Mathri.F64 (extF rndF d64)

/-- The words of `-2` and `2^200` in binary64 and of `1` in binary32. -/
def wm2 : Nat := 0xc000000000000000
def wBig : Nat := 0x4c70000000000000
def w1 : Nat := 0x3f800000

/-! ## The model -/

/-- `e^(y·l(a)) - 1` in binary64. -/
def ker (e l : Binary64 → Binary64) (a y : Binary32) : Binary64 := e (extF y * l (extF a))

/-- A core that is not reached. -/
def noMag (_ : BitVec 32) (_ : Binary64) : BitVec 32 := 0#32

/-- C's `pow` less 1, off the domain. -/
def cold (x y : Binary32) : Binary32 := powfG noMag x y - one32

/-- A negative `x`. -/
def neg (e l : Binary64 → Binary64) (x y : Binary32) : Binary32 :=
  if yNotIntW (wAbs y) then cold x y
  else
    let E := ker e l (-x) y
    if yOddW (wAbs y) then rndF (d64 wm2 - (if decide (E < d64 wBig) then E else d64 wBig)) else rndF E

/-- `powm1f`. -/
def powm1F (e l : Binary64 → Binary64) (x y : Binary32) : Binary32 :=
  if decide ((wAbs y - 1#32).toNat < (0x7f7fffff#32).toNat) then
    if decide ((wd x - 1#32).toNat < (0x7f7fffff#32).toNat) then rndF (ker e l x y)
    else if decide ((wAbs x - 1#32).toNat < (0x7f7fffff#32).toNat) then neg e l x y
    else cold x y
  else cold x y

/-! ## The program -/

/-- `ker` on `[y, a]`. `sfx` ends the names of the C functions that depend on `e` and `l`. -/
def kerIR (sfx : String) (e l : Exp [.f64] .f64) : Exp [.f32, .f32] .f64 :=
  .let_ "T" (.mul64 (.ext (v# 0)) (.call (ps := [.f64]) ("powm1f_log" ++ sfx) .hot l
    (.tcons (.ext (v# 1)) .tnil)))
  (.call (ps := [.f64]) ("powm1f_expm1" ++ sfx) .hot e (.tcons (v# 0) .tnil))

/-- `cold` on `[y, x]`. -/
def coldIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "Off the domain of pow: its special value, less 1") <|
  .sub (.call (ps := [.f32, .f32]) "powm1f_pow" .cold (powfIR fun _ _ => .word 0#32)
    (.tcons (v# 1) (.tcons (v# 0) .tnil))) (.f32 w1)

def coldC {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) "powm1f_cold" .cold coldIR (.tcons x (.tcons y .tnil))

/-- `neg` on `[y, x]`. -/
def negIR (sfx : String) (e l : Exp [.f64] .f64) : Exp [.f32, .f32] .f32 :=
  .note (.rem "x < 0: |x|^y - 1 for an even integer y, -|x|^y - 1 for an odd one") <|
  .let_ "ay" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (yNotIntIR (v# 0)) (coldC (v# 2) (v# 1))
  (.let_ "E" (.call (ps := [.f32, .f32]) ("powm1f_ker" ++ sfx) .hot (kerIR sfx e l)
      (.tcons (.neg (v# 2)) (.tcons (v# 1) .tnil)))
  (.ite (yOddIR (v# 1)) (.rnd (.sub64 (.f64 wm2) (.ite (.lt64 (v# 0) (.f64 wBig)) (v# 0) (.f64 wBig)))) (.rnd (v# 0)))))

/-- `powm1f` on `[y, x]`. -/
def powm1IR (sfx : String) (e l : Exp [.f64] .f64) : Exp [.f32, .f32] .f32 :=
  .note (.rem "x^y - 1 = expm1(y log|x|) in binary64, rounded once") <|
  .let_ "ay" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.ite (.expect (.ult (.isub (.bits (v# 2)) (.word 1#32)) (.word 0x7f7fffff#32)) true)
      (.rnd (.call (ps := [.f32, .f32]) ("powm1f_ker" ++ sfx) .hot (kerIR sfx e l)
        (.tcons (v# 2) (.tcons (v# 1) .tnil))))
      (.ite (.ult (.isub (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
        (.call (ps := [.f32, .f32]) ("powm1f_neg" ++ sfx) .dontCare (negIR sfx e l)
          (.tcons (v# 2) (.tcons (v# 1) .tnil)))
        (coldC (v# 2) (v# 1))))
    (coldC (v# 2) (v# 1)))

/-- The function around a binary64 `expm1` and `log`. -/
def powm1Fn (sfx : String) (e l : Fn1D) (name : String) : Fn2 := ⟨name, powm1IR sfx e.body l.body⟩

private theorem kerIR_eval (sfx : String) (e l : Fn1D) (a y : Binary32) :
    (kerIR sfx e.body l.body).eval (.cons y (.cons a .nil)) = ker e.run l.run a y := by
  simp only [kerIR, ker, Fn1D.run, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, extF]

private theorem coldIR_eval (x y : Binary32) : coldIR.eval (.cons y (.cons x .nil)) = cold x y := by
  have h := powfIR_eval (mag := fun _ _ => .word 0#32) (magF := noMag) (fun _ _ _ => rfl) x y
  unfold coldIR cold
  simp only [Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux] at h ⊢
  rw [h]; rfl

private theorem notIntIR_eval {Γ : List Ty} (pool : Nat → Binary32) (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yNotIntIR ay).evalP pool ρ = yNotIntW (ay.evalP pool ρ) := by
  simp only [yNotIntIR, yNotIntW, yShift, Exp.evalP, Env.get]
  rfl

private theorem oddIR_eval {Γ : List Ty} (pool : Nat → Binary32) (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yOddIR ay).evalP pool ρ = yOddW (ay.evalP pool ρ) := by
  simp only [yOddIR, yOddW, yFracZeroIR, yFracZero, yShift, Exp.evalP, Env.get]
  rfl

private theorem negIR_eval (sfx : String) (e l : Fn1D) (x y : Binary32) :
    (negIR sfx e.body l.body).eval (.cons y (.cons x .nil)) = neg e.run l.run x y := by
  have hc := coldIR_eval x y
  have hk := kerIR_eval sfx e l (-x) y
  unfold negIR neg coldC
  simp only [Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, notIntIR_eval, oddIR_eval] at hc hk ⊢
  rw [hc]
  generalize ker e.run l.run (-x) y = k at hk ⊢
  subst hk
  rfl

theorem powm1Fn_run (sfx : String) (e l : Fn1D) (name : String) (x y : Binary32) :
    (powm1Fn sfx e l name).run x y = powm1F e.run l.run x y := by
  have hc := coldIR_eval x y
  have hk := kerIR_eval sfx e l x y
  have hn := negIR_eval sfx e l x y
  unfold powm1Fn Fn2.run powm1IR powm1F coldC
  simp only [Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux] at hc hk hn ⊢
  rw [hc, hk, hn]
  rfl

end Mathri.Special.Powm1.F32
