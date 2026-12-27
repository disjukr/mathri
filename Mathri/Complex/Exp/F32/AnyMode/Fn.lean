/-
`cexpf_pe0` for the directed modes: the faithful `exp`, `sin` and `cos` of `RealsM`, their products in
binary64 in the caller's mode, and the rounding to binary32 of `Mathri.Complex.Near32`. Here the program
and its values arm by arm; the proof is `Mathri.Complex.Exp.F32.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Exp.F32.PE0.Fn
public import Mathri.Complex.Sinh.F32.AnyMode.Fn
public import Mathri.Complex.Sinh.Spec
public import Mathri.F64.Mode
import Mathri.Complex.NonFinite
import Mathri.F64.Exact
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Exp

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF extM)
open Mathri.Complex.Sinh (Zero32 Zero64 sc_ne env)

/-! ## The program -/

/-- `exp a`, exactly 1 at `±0`. -/
def expE {Γ : List Ty} (e : Fn1D) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (isZero64E a) (.f64 0x3ff0000000000000) (call1 e a)

/-- Both parts for finite `x = v# 1` and `y = v# 0`. -/
def mainA (e s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x cut to +-200: above, every nonzero part overflows binary32; below, it is under its least.") <|
  .let_ "xd" (Sinh.cutE (.ext (v# 1))) (.let_ "yd" (.ext (v# 1))
    (.let_ "d" dirE
    (.let_ "e" (expE e (v# 2))
    (.note (.rem "Products of faithful binary64 values, rounded to binary32.") <|
    pairE (near32E (v# 1) (.mul64 (v# 0) (call1 c (v# 2))))
      (.ite (isZeroE (v# 4)) (v# 4) (near32E (v# 1) (.mul64 (v# 0) (call1 s (v# 2)))))))))

def cexpfAlt (R : RealsM) : Fn2I where
  name := "mathri_cexpf_pe0_any"
  body := Sinh.shellE "mathri_cexpf_special_any" (mainA R.exp (Sinh.gsin R) (Sinh.gcos R))
    (F32.PE0.specialE (Sinh.gsin R) (Sinh.gcos R))

/-! ## The values of the arms -/

/-- The value of `expE`. -/
noncomputable def expV (m : Mode) (e : Fn1D) (a : Binary64) : Binary64 := by
  classical
  exact if Zero64 a then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else e.runM m a

variable (m : Mode) (x y : Binary32)

open Classical in
theorem mainA_ev (e s c : Fn1D) (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Sinh.evM m x y (mainA e s c) =
    (near32M m (dirM m)
      (ExecFloat.Binary.mul (expV m e (Sinh.cutF (extF x))) (c.runM m (extF y)) m),
      if Zero32 y then y else near32M m (dirM m)
        (ExecFloat.Binary.mul (expV m e (Sinh.cutF (extF x))) (s.runM m (extF y)) m)) := by
  have ex := F64.extM_eq m hx
  have ey := F64.extM_eq m hy
  have cu : ∀ (ρ : Env [.f32, .f32]) (a : Exp [.f32, .f32] .f64),
      (Sinh.cutE a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        Sinh.cutF (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a => by
    show (if decide _ = true then _ else if decide _ = true then _ else _) = _
    simp only [decide_eq_true_iff]
    rfl
  have et : (Sinh.cutE (Γ := [.f32, .f32]) (.ext (v# 1))).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (env x y) = Sinh.cutF (extF x) :=
    (cu _ _).trans (congrArg Sinh.cutF ex)
  have key : ∀ (t yd a d : Binary64), t = Sinh.cutF (extF x) → yd = extF y →
      a = expV m e (Sinh.cutF (extF x)) → d = dirM m →
      ((near32M m d (ExecFloat.Binary.mul a (c.runM m yd) m),
        if (isZeroE (v# 4)).eval (Γ := [.f64, .f64, .f64, .f64, .f32, .f32])
          (.cons (t := .f64) a (.cons (t := .f64) d (.cons (t := .f64) yd (.cons (t := .f64) t (env x y))))) = true
        then y else near32M m d (ExecFloat.Binary.mul a (s.runM m yd) m)) : Binary32 × Binary32) =
      (near32M m (dirM m)
        (ExecFloat.Binary.mul (expV m e (Sinh.cutF (extF x))) (c.runM m (extF y)) m),
        if Zero32 y then y else near32M m (dirM m)
          (ExecFloat.Binary.mul (expV m e (Sinh.cutF (extF x))) (s.runM m (extF y)) m)) := by
    rintro t yd a d rfl rfl rfl rfl
    exact congrArg _ (if_congr (isZeroE_iff (ρ := .cons (t := .f64) _ (.cons (t := .f64) _
      (.cons (t := .f64) _ (.cons (t := .f64) _ (env x y))))) (v# 4)) rfl rfl)
  have ee : ∀ (t yd d : Binary64), t = Sinh.cutF (extF x) →
      (expE e (v# 2)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (t := .f64) d (.cons (t := .f64) yd (.cons (t := .f64) t (env x y)))) =
      expV m e (Sinh.cutF (extF x)) := by
    rintro t yd d rfl
    unfold expV
    change (if (isZero64E (v# 2)).eval (Γ := [.f64, .f64, .f64, .f32, .f32])
      (.cons (t := .f64) d (.cons (t := .f64) yd (.cons (t := .f64) (Sinh.cutF (extF x)) (env x y))))
        = true then _ else _) = _
    exact if_congr (isZero64E_iff (ρ := .cons (t := .f64) d (.cons (t := .f64) yd
      (.cons (t := .f64) (Sinh.cutF (extF x)) (env x y)))) (v# 2)) rfl rfl
  exact key _ _ _ _ et ey (ee _ _ _ et) (dirE_evalM m _ _)

/-! ## The special arms -/

section

variable (s c : Fn1D)

private theorem sign_of {a : Binary64} {G : ℝ} (hg : Rel a G ud) (h : G ≠ 0) :
    Fin64 a ∧ (val a < 0 ↔ G < 0) :=
  ⟨hg.1, (sc_ne hg (by rw [ud_eq]; norm_num) h).2⟩

private theorem zeroOf32E_evalM {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f64) {w : Binary64} {r : ℝ}
    (ha : a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = w) (hf : Fin64 w)
    (hs : val w < 0 ↔ r < 0) :
    (zeroOf32E a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = zeroOf32 r := by
  have e : (zeroOf32E a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (zeroOf32E (v# 0)).eval (Γ := [.f64])
        (.cons (t := .f64) (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil) := rfl
  rw [e, ha]
  exact zeroOf32E_eval (.cons (t := .f64) w .nil) (v# 0) hf hs

private theorem infOf32E_evalM {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f64) {w : Binary64} {r : ℝ}
    (ha : a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = w) (hf : Fin64 w)
    (hs : val w < 0 ↔ r < 0) :
    (infOf32E a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = infOf32 r := by
  have e : (infOf32E a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (infOf32E (v# 0)).eval (Γ := [.f64])
        (.cons (t := .f64) (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil) := rfl
  rw [e, ha]
  exact infOf32E_eval (.cons (t := .f64) w .nil) (v# 0) hf hs

open Classical in
theorem special_fin (hy : F32.Fin32 y) :
    (x = F32.inf32 ∨ x = F32.ninf32 → Real.cos (F32.val y) ≠ 0 →
      (F32.val y ≠ 0 → Real.sin (F32.val y) ≠ 0) →
      Rel (c.runM m (extF y)) (Real.cos (F32.val y)) ud →
      Rel (s.runM m (extF y)) (Real.sin (F32.val y)) ud →
      Sinh.evM m x y (F32.PE0.specialE s c) =
      (if x = F32.ninf32 then zeroOf32 (Real.cos (F32.val y)) else infOf32 (Real.cos (F32.val y)),
        if Zero32 y then y else if x = F32.ninf32 then zeroOf32 (Real.sin (F32.val y))
          else infOf32 (Real.sin (F32.val y)))) ∧
    (NaN32 x → Sinh.evM m x y (F32.PE0.specialE s c) = (x, if Zero32 y then y else x)) := by
  have ey := F64.extM_eq m hy
  have h1 : (isFinE (v# 0)).eval (env x y) = true := (isFinE_iff (ρ := env x y) (v# 0)).2 hy
  have top : Sinh.evM m x y (F32.PE0.specialE s c) =
      Sinh.evM m x y (.let_ "yd" (.ext (v# 0))
        (.ite (isNInfE (v# 2))
          (pairE (zeroOf32E (call1 c (v# 0)))
            (.ite (isZeroE (v# 1)) (v# 1) (zeroOf32E (call1 s (v# 0)))))
          (.ite (isPInfE (v# 2))
            (pairE (infOf32E (call1 c (v# 0)))
              (.ite (isZeroE (v# 1)) (v# 1) (infOf32E (call1 s (v# 0)))))
            (pairE (v# 2) (.ite (isZeroE (v# 1)) (v# 1) (v# 2)))))) := by
    refine (Sinh.ite_evM m x y _ _ _ rfl).trans ((ite_eq_left h1).trans rfl)
  rw [top]
  set ρ : Env [.f64, .f32, .f32] := .cons (t := .f64) (extM m y) (env x y) with hρ
  have inner : ∀ a b : Exp [.f64, .f32, .f32] (.tup [.f32, .f32]),
      ∀ q : Exp [.f64, .f32, .f32] .bool, q.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        q.eval ρ →
      (Exp.ite q a b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        if q.eval ρ = true then a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ
        else b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := fun a b q h => by
    rw [← h]; rfl
  have z : (isZeroE (v# 1)).eval ρ = true ↔ Zero32 y := isZeroE_iff (ρ := ρ) (v# 1)
  have pick : ∀ (p q : Exp [.f64, .f32, .f32] .f32) (a b : Binary32),
      p.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = a →
      q.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = b →
      (Exp.ite (isZeroE (v# 1)) p q).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        if Zero32 y then a else b := fun p q a b hp hq => by
    show (if (isZeroE (v# 1)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = true
      then _ else _) = _
    rw [hp, hq]
    exact if_congr z rfl rfl
  have body : ∀ E : Exp [.f64, .f32, .f32] (.tup [.f32, .f32]),
      Sinh.evM m x y (.let_ "yd" (.ext (v# 0)) E) =
      ((E.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ).1,
        (E.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ).2.1) := fun E => rfl
  rw [body, inner _ _ _ rfl]
  have n1 : (isNInfE (v# 2)).eval ρ = true ↔ x = F32.ninf32 := isNInfE_iff (ρ := ρ) (v# 2)
  have p1 : (isPInfE (v# 2)).eval ρ = true ↔ x = F32.inf32 := isPInfE_iff (ρ := ρ) (v# 2)
  have eyy : ρ = .cons (t := .f64) (extF y) (env x y) := by rw [hρ, ey]
  refine ⟨fun hx hc hs rc rs => ?_, fun hx => ?_⟩
  · have sc : Fin64 (c.runM m (extF y)) ∧ (val (c.runM m (extF y)) < 0 ↔ Real.cos (F32.val y) < 0) :=
      sign_of rc hc
    have ss : ¬ Zero32 y →
        Fin64 (s.runM m (extF y)) ∧ (val (s.runM m (extF y)) < 0 ↔ Real.sin (F32.val y) < 0) :=
      fun h => sign_of rs (hs fun h0 => h ⟨hy, h0⟩)
    have ec : (call1 c (v# 0)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        c.runM m (extF y) := by rw [eyy]; rfl
    have es : (call1 s (v# 0)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        s.runM m (extF y) := by rw [eyy]; rfl
    have both : ∀ (P Q : Exp [.f64, .f32, .f32] .f32) (a b : Binary32),
        P.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = a →
        (¬ Zero32 y → Q.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = b) →
        (((pairE P (.ite (isZeroE (v# 1)) (v# 1) Q)).evalM m
            (fun w => ExecFloat.Binary.ofNatBits w) ρ).1,
          ((pairE P (.ite (isZeroE (v# 1)) (v# 1) Q)).evalM m
            (fun w => ExecFloat.Binary.ofNatBits w) ρ).2.1) =
        (a, if Zero32 y then y else b) := by
      intro P Q a b hp hq
      refine congrArg₂ Prod.mk hp ?_
      by_cases h : Zero32 y
      · rw [ite_eq_left h]
        exact (pick _ Q y _ rfl rfl).trans (ite_eq_left h)
      · rw [ite_eq_right h]
        exact (pick _ Q y _ rfl (hq h)).trans (ite_eq_right h)
    rcases hx with hx | hx
    · have ne : x ≠ F32.ninf32 := by rw [hx]; decide
      rw [ite_eq_right (fun h => ne (n1.1 h)), inner _ _ _ rfl, ite_eq_left (p1.2 hx),
        ite_eq_right ne, ite_eq_right ne]
      exact both _ _ _ _ (infOf32E_evalM m ρ _ ec sc.1 sc.2)
        fun h => infOf32E_evalM m ρ _ es (ss h).1 (ss h).2
    · rw [ite_eq_left (n1.2 hx), ite_eq_left hx, ite_eq_left hx]
      exact both _ _ _ _ (zeroOf32E_evalM m ρ _ ec sc.1 sc.2)
        fun h => zeroOf32E_evalM m ρ _ es (ss h).1 (ss h).2
  · have ne1 : x ≠ F32.ninf32 := by rintro rfl; revert hx; unfold NaN32; decide
    have ne2 : x ≠ F32.inf32 := by rintro rfl; revert hx; unfold NaN32; decide
    rw [ite_eq_right (fun h => ne1 (n1.1 h)), inner _ _ _ rfl, ite_eq_right (fun h => ne2 (p1.1 h))]
    refine congrArg₂ Prod.mk rfl ?_
    exact pick _ _ y x rfl rfl

/-- The environment of `y`'s special arm in the mode `m`. -/
def env3M : Env [.f32, .f32, .f32] := .cons (t := .f32) (ExecFloat.Binary.sub y y m) (env x y)

open Classical in
theorem special_nf (hy : ¬ F32.Fin32 y) : Sinh.evM m x y (F32.PE0.specialE s c) =
    if x = F32.ninf32 then (F32.zero32, F32.zero32)
    else (if F32.Fin32 x then y - y else x, y - y) := by
  have h1 : ¬ (isFinE (v# 0)).eval (env x y) = true := fun h =>
    hy ((isFinE_iff (ρ := env x y) (v# 0)).1 h)
  have n1 : (isNInfE (v# 1)).eval (env x y) = true ↔ x = F32.ninf32 :=
    isNInfE_iff (ρ := env x y) (v# 1)
  have f1 := isFinE_iff (ρ := env3M m x y) (v# 2)
  have top : Sinh.evM m x y (F32.PE0.specialE s c) =
      Sinh.evM m x y (.ite (isNInfE (v# 1)) (pairE (.f32 0) (.f32 0))
        (.let_ "d" (.sub (v# 0) (v# 0)) (pairE (.ite (isFinE (v# 2)) (v# 0) (v# 2)) (v# 0)))) :=
    (Sinh.ite_evM m x y _ _ _ rfl).trans ((ite_eq_right h1).trans rfl)
  rw [top, Sinh.ite_evM m x y _ _ _ rfl]
  by_cases hn : x = F32.ninf32
  · rw [ite_eq_left (n1.2 hn), ite_eq_left hn]; rfl
  rw [ite_eq_right (fun h => hn (n1.1 h)), ite_eq_right hn]
  show ((if (isFinE (v# 2)).eval (env3M m x y) = true then ExecFloat.Binary.sub y y m else x),
    ExecFloat.Binary.sub y y m) = _
  rw [sub32_nf m y y hy]
  exact congrArg (·, y - y) (if_congr f1 rfl rfl)

end

end Mathri.Complex.Exp
