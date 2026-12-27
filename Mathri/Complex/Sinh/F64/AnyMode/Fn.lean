/-
`csinh_pe3` and `ccosh_pe3` for the directed modes: the faithful real functions of `RealsM` behind the
guards of `Mathri.Complex.AnyModeArith`, and their products in the caller's mode, up to `|x| = 709`.
Beyond 1500 every nonzero part overflows; between the two the C keeps the program of round-to-nearest.
The special arm is that of round-to-nearest. Here the values arm by arm; the proof is
`Mathri.Complex.Sinh.F64.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Sinh.F64.PE3.Fn
public import Mathri.Complex.RealsM
public import Mathri.Complex.AnyModeArith
public import Mathri.IR.ModeIn
import Mathri.Complex.NonFinite
import Mathri.Complex.Sinh.F64.Ends

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-! ## The programs -/

/-- `±∞` with the sign of `a`, raising the overflow flag. -/
def ovfE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .flag .overflow (.f64 0x7fe0000000000000) (infOf64E a)

/-- The shell of the main arm, for finite `x = v# 1` and `y = v# 0`. -/
def mainD (big small : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (.f64 0x4086280000000000) (signE (v# 1) (v# 1))) false) big small

/-- `(f x · g y, h x · k y)`. -/
def smallD (f g h k : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Up to 709: a product of faithful values for each part.") <|
  pairE (.mul64 (call1 f (v# 1)) (call1 g (v# 0))) (.mul64 (call1 h (v# 1)) (call1 k (v# 0)))

def bigSinhD (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| > 1500 (the C keeps the other program up to there): every nonzero part overflows.") <|
  .let_ "cy" (call1 c (v# 0)) (.let_ "sy" (call1 s (v# 1))
    (pairE (ovfE (signE (v# 3) (v# 1))) (.ite (isZero64E (v# 2)) (v# 2) (ovfE (v# 0)))))

def bigCoshD (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| > 1500 (the C keeps the other program up to there): every nonzero part overflows.") <|
  .let_ "cy" (call1 c (v# 0)) (.let_ "sy" (call1 s (v# 1))
    (pairE (ovfE (v# 1))
      (.ite (isZero64E (v# 2)) (signE (v# 3) (v# 2)) (ovfE (signE (v# 3) (v# 0))))))

def csinhAlt (R : RealsM) : Fn2DI where
  name := "mathri_csinh_pe3_any"
  body := shellE64 "mathri_csinh_special_any"
    (mainD (bigSinhD (gsin R) (gcos R)) (smallD (gsinh R) (gcos R) (gcosh R) (gsin R)))
    (sinhSpecial64 (gsin R) (gcos R))

def ccoshAlt (R : RealsM) : Fn2DI where
  name := "mathri_ccosh_pe3_any"
  body := shellE64 "mathri_ccosh_special_any"
    (mainD (bigCoshD (gsin R) (gcos R)) (smallD (gcosh R) (gcos R) (gsinh R) (gsin R)))
    (coshSpecial64 (gsin R) (gcos R))

/-! ## What they compute -/

section

variable (m : Mode) (x y : Binary64)

/-- A body run on `(x, y)` in the mode `m`. -/
def evD (e : Exp [.f64, .f64] (.tup [.f64, .f64])) : Binary64 × Binary64 := (Fn2DI.mk "" e).runM m x y

theorem ite_evD (c : Exp [.f64, .f64] .bool) (a b : Exp [.f64, .f64] (.tup [.f64, .f64]))
    (hc : c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y) = c.eval (env64 x y)) :
    evD m x y (.ite c a b) = if c.eval (env64 x y) = true then evD m x y a else evD m x y b := by
  rw [← hc]
  exact apply_ite (fun r : Ty.denote (.tup [.f64, .f64]) => (r.1, r.2.1))
    (c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y) = true)
    (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y))
    (b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y))

private theorem cond_iffD :
    (Exp.expect (.ite (isFin64E (v# 0)) (isFin64E (v# 1)) (.bconst false)) true :
      Exp [.f64, .f64] .bool).eval (env64 x y) = true ↔ Fin64 x ∧ Fin64 y := by
  have h1 := isFin64E_iff (ρ := env64 x y) (v# 0)
  have h2 := isFin64E_iff (ρ := env64 x y) (v# 1)
  change (if (isFin64E (v# 0)).eval (env64 x y) = true then (isFin64E (v# 1)).eval (env64 x y)
    else false) = true ↔ _
  split_ifs with h
  · exact ⟨fun h' => ⟨h2.1 h', h1.1 h⟩, fun h' => h2.2 h'.1⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (h1.2 h'.2) h⟩

theorem shellD_fin (n : String) (a b : Exp [.f64, .f64] (.tup [.f64, .f64])) (hx : Fin64 x)
    (hy : Fin64 y) : evD m x y (shellE64 n a b) = evD m x y a :=
  (ite_evD m x y _ _ _ rfl).trans (ite_eq_left ((cond_iffD x y).2 ⟨hx, hy⟩))

theorem shellD_not (n : String) (a b : Exp [.f64, .f64] (.tup [.f64, .f64]))
    (h : ¬ (Fin64 x ∧ Fin64 y)) : evD m x y (shellE64 n a b) = evD m x y b :=
  (ite_evD m x y _ _ _ rfl).trans (ite_eq_right fun hc => h ((cond_iffD x y).1 hc))

/-- The bound of the products. -/
def c709 : Binary64 := ExecFloat.Binary.ofNatBits 0x4086280000000000

theorem mainD_ev (big small : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    evD m x y (mainD big small) =
      if c709 < signF x x then evD m x y big else evD m x y small := by
  have h : (Exp.expect (.lt64 (.f64 0x4086280000000000) (signE (v# 1) (v# 1))) false :
      Exp [.f64, .f64] .bool).eval (env64 x y) = decide (c709 < signF x x) := by
    change decide (c709 < (signE (Γ := [.f64, .f64]) (v# 1) (v# 1)).eval (env64 x y)) = _
    rw [signE_ev]; rfl
  have hm : (Exp.expect (.lt64 (.f64 0x4086280000000000) (signE (v# 1) (v# 1))) false :
      Exp [.f64, .f64] .bool).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env64 x y) =
      (Exp.expect (.lt64 (.f64 0x4086280000000000) (signE (v# 1) (v# 1))) false).eval (env64 x y) :=
    rfl
  unfold mainD
  rw [ite_evD m x y _ _ _ hm, h]
  simp only [decide_eq_true_iff]

theorem smallD_ev (f g h k : Fn1D) : evD m x y (smallD f g h k) =
    (ExecFloat.Binary.mul (f.runM m x) (g.runM m y) m,
      ExecFloat.Binary.mul (h.runM m x) (k.runM m y) m) := rfl

/-- The environment of the big arm's pair. -/
def envD (m : Mode) (x y : Binary64) (s c : Fn1D) : Env [.f64, .f64, .f64, .f64] :=
  .cons (t := .f64) (s.runM m y) (.cons (t := .f64) (c.runM m y) (env64 x y))

open Classical in
private theorem zeroD (s c : Fn1D) :
    (isZero64E (v# 2)).eval (envD m x y s c) = true ↔ Zero64 y :=
  isZero64E_iff (ρ := envD m x y s c) (v# 2)

/-- `±∞` with the sign of `a`. -/
def infV (a : Binary64) : Binary64 := if a < zero64 then ninf64 else inf64

open Classical in
theorem bigSinhD_ev (s c : Fn1D) : evD m x y (bigSinhD s c) =
    (infV (signF x (c.runM m y)),
      if Zero64 y then y else infV (s.runM m y)) := by
  have h := zeroD m x y s c
  change (infV (signF x (c.runM m y)),
    if (isZero64E (v# 2)).eval (envD m x y s c) = true then y else infV (s.runM m y)) = _
  exact congrArg _ (if_congr h rfl rfl)

open Classical in
theorem bigCoshD_ev (s c : Fn1D) : evD m x y (bigCoshD s c) =
    (infV (c.runM m y),
      if Zero64 y then signF x y else infV (signF x (s.runM m y))) := by
  have h := zeroD m x y s c
  change (infV (c.runM m y),
    if (isZero64E (v# 2)).eval (envD m x y s c) = true then signF x y
    else infV (signF x (s.runM m y))) = _
  exact congrArg _ (if_congr h rfl rfl)

end

/-! ## The special arms -/

section

variable (m : Mode) (x y : Binary64)

/-- The values of the special arms, arm by arm. -/
theorem special_evD (E a b d : Exp [.f64, .f64] (.tup [.f64, .f64]))
    (hE : E = .ite (isFin64E (v# 0)) (.ite (isZero64E (v# 0)) a b) d) :
    (Zero64 y → evD m x y E = evD m x y a) ∧
      (Fin64 y → val y ≠ 0 → evD m x y E = evD m x y b) ∧
      (¬ Fin64 y → evD m x y E = evD m x y d) := by
  subst hE
  have h1 := isFin64E_iff (ρ := env64 x y) (v# 0)
  have h2 := isZero64E_iff (ρ := env64 x y) (v# 0)
  rw [ite_evD m x y _ _ _ rfl, ite_evD m x y _ _ _ rfl]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ite_eq_left (h1.2 h.1), ite_eq_left (h2.2 h)]
  · rw [ite_eq_left (h1.2 h), ite_eq_right (fun hc => h' (h2.1 hc).2)]
  · rw [ite_eq_right (fun hc => h (h1.1 hc))]

end

end Mathri.Complex.Sinh
