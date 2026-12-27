/-
`cexp_pe3` for the directed modes: the faithful `exp`, `sin` and `cos` of `RealsM`, multiplied in the
caller's mode, up to `x = 709`. Beyond 1500 every nonzero part overflows; between the two the C keeps the
program of round-to-nearest. The special arm is that of round-to-nearest. Here the values arm by arm; the
proof is `Mathri.Complex.Exp.F64.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Exp.F64.PE3.Fn
public import Mathri.Complex.Sinh.F64.AnyMode.Fn
import Mathri.Complex.NonFinite

@[expose] public section

namespace Mathri.Complex.Exp

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)
open Mathri.Complex.Sinh (Zero64 ovfE infV evD ite_evD shellD_fin shellD_not env64 c709 gsin gcos)

/-! ## The program -/

/-- `e^x`, exact at `x = +-0`. -/
def expD (e : Fn1D) : Exp [.f64, .f64] .f64 := .ite (isZero64E (v# 1)) (.f64 0x3ff0000000000000) (call1 e (v# 1))

def smallD (e s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Up to 709: e^x*cos y and e^x*sin y; where y = +-0 the imaginary part is y itself.") <|
  .let_ "e" (expD e)
    (pairE (.mul64 (v# 0) (call1 c (v# 1)))
      (F64.PE3.orZeroE (v# 1) (.mul64 (v# 0) (call1 s (v# 1)))))

def bigD (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x > 1500 (the C keeps the other program up to there): every nonzero part overflows.") <|
  .let_ "cy" (call1 c (v# 0)) (.let_ "sy" (call1 s (v# 1))
    (pairE (ovfE (v# 1)) (F64.PE3.orZeroE (v# 2) (ovfE (v# 0)))))

def mainD (e s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (.f64 0x4086280000000000) (v# 1)) false) (bigD s c) (smallD e s c)

def cexpAlt (R : RealsM) : Fn2DI where
  name := "mathri_cexp_pe3_any"
  body := Sinh.shellE64 "mathri_cexp_special_any" (mainD R.exp (gsin R) (gcos R))
    (F64.PE3.specialE (gsin R) (gcos R))

/-! ## What it computes -/

/-- `±0` with the sign of `a`. -/
def zeroV (a : Binary64) : Binary64 := if a < zero64 then nzero64 else zero64

section

variable (m : Mode) (x y : Binary64)

theorem mainD_ev (e s c : Fn1D) :
    evD m x y (mainD e s c) =
      if c709 < x then evD m x y (bigD s c) else evD m x y (smallD e s c) := by
  have h : (Exp.expect (.lt64 (.f64 0x4086280000000000) (v# 1)) false :
      Exp [.f64, .f64] .bool).eval (env64 x y) = decide (c709 < x) := rfl
  unfold mainD
  rw [ite_evD m x y _ _ _ rfl, h]
  simp only [decide_eq_true_iff]

open Classical in
theorem smallD_ev (e s c : Fn1D) : evD m x y (smallD e s c) =
    (ExecFloat.Binary.mul (if Zero64 x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
        else e.runM m x) (c.runM m y) m,
      if Zero64 y then y else ExecFloat.Binary.mul (if Zero64 x then
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else e.runM m x) (s.runM m y) m) := by
  have ex : (expD e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y) =
      if Zero64 x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else e.runM m x := by
    change (if (isZero64E (v# 1)).eval (env64 x y) = true then _ else _) = _
    exact if_congr (isZero64E_iff (ρ := env64 x y) (v# 1)) rfl rfl
  have key : ∀ a : Binary64, a = (if Zero64 x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else e.runM m x) →
      (ExecFloat.Binary.mul a (c.runM m y) m,
        if (isZero64E (v# 1)).eval (Γ := [.f64, .f64, .f64]) (.cons (t := .f64) a (env64 x y)) = true
        then y else ExecFloat.Binary.mul a (s.runM m y) m) =
      (ExecFloat.Binary.mul (if Zero64 x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
          else e.runM m x) (c.runM m y) m,
        if Zero64 y then y else ExecFloat.Binary.mul (if Zero64 x then
          ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else e.runM m x) (s.runM m y) m) := by
    rintro a rfl
    exact congrArg _ (if_congr (isZero64E_iff (ρ := .cons (t := .f64) _ (env64 x y)) (v# 1)) rfl rfl)
  exact key _ ex

open Classical in
theorem bigD_ev (s c : Fn1D) : evD m x y (bigD s c) =
    (infV (c.runM m y), if Zero64 y then y else infV (s.runM m y)) := by
  have h : (isZero64E (v# 2)).eval (Sinh.envD m x y s c) = true ↔ Zero64 y :=
    isZero64E_iff (ρ := Sinh.envD m x y s c) (v# 2)
  change (infV (c.runM m y),
    if (isZero64E (v# 2)).eval (Sinh.envD m x y s c) = true then y else infV (s.runM m y)) = _
  exact congrArg _ (if_congr h rfl rfl)

/-! ## The special arm -/

variable (s c : Fn1D)

private theorem ite_t {c : Exp [.f64, .f64] .bool} {a b : Exp [.f64, .f64] (.tup [.f64, .f64])}
    (hc : c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y) = c.eval (env64 x y))
    (h : c.eval (env64 x y) = true) : evD m x y (.ite c a b) = evD m x y a :=
  (ite_evD m x y _ _ _ hc).trans (ite_eq_left h)

private theorem ite_f {c : Exp [.f64, .f64] .bool} {a b : Exp [.f64, .f64] (.tup [.f64, .f64])}
    (hc : c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y) = c.eval (env64 x y))
    (h : ¬ c.eval (env64 x y) = true) : evD m x y (.ite c a b) = evD m x y b :=
  (ite_evD m x y _ _ _ hc).trans (ite_eq_right h)

private theorem note_ev (n : Note) (b : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    evD m x y (.note n b) = evD m x y b := rfl

open Classical in
/-- `orZeroE` of a variable. -/
theorem orZero_ev {Γ : List Ty} (ρ : Env Γ) (n : Var Γ .f64) (b : Exp Γ .f64) :
    (F64.PE3.orZeroE (.var n) b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      if Zero64 (ρ.get n) then ρ.get n
      else b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := by
  have h : (isZero64E (.var n)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (isZero64E (.var n)).eval ρ := rfl
  change (if (isZero64E (.var n)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = true
    then _ else _) = _
  rw [h]
  exact if_congr (isZero64E_iff (ρ := ρ) (.var n)) rfl rfl

end

end Mathri.Complex.Exp
