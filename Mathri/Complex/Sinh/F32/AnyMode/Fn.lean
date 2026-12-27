/-
`csinhf_pe0` and `ccoshf_pe0` for the directed modes: the faithful real functions of `RealsM` behind the
guards of `Mathri.Complex.AnyModeArith`, their products in binary64 in the caller's mode, and the rounding
to binary32 of `Mathri.Complex.Near32`. The special arms are those of round-to-nearest. Here their values
arm by arm; the proof is `Mathri.Complex.Sinh.F32.AnyMode.Spec`.
-/
module

public import Mathri.Complex.Sinh.F32.PE0.Fn
public import Mathri.Complex.RealsM
public import Mathri.Complex.AnyModeArith
public import Mathri.Complex.Near32
public import Mathri.IR.ModeIn
import Mathri.Complex.NonFinite
import Mathri.F64.Exact
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF extM inf64 ninf64 zero64)

/-! ## The programs -/


/-- `mainE` in the caller's mode. -/
def mainA (f g h k : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x cut to +-200, where every nonzero part already overflows binary32.") <|
  .let_ "xd" (cutE (.ext (v# 1))) (.let_ "yd" (.ext (v# 1))
    (.let_ "d" dirE
    (.note (.rem "Products of faithful binary64 values, rounded to binary32.") <|
    pairE (near32E (v# 0) (.mul64 (call1 f (v# 2)) (call1 g (v# 1))))
      (near32E (v# 0) (.mul64 (call1 h (v# 2)) (call1 k (v# 1)))))))

def csinhfAlt (R : RealsM) : Fn2I where
  name := "mathri_csinhf_pe0_any"
  body := shellE "mathri_csinhf_special_any" (mainA (gsinh R) (gcos R) (gcosh R) (gsin R))
    (sinhSpecial (gsin R) (gcos R))

def ccoshfAlt (R : RealsM) : Fn2I where
  name := "mathri_ccoshf_pe0_any"
  body := shellE "mathri_ccoshf_special_any" (mainA (gcosh R) (gcos R) (gsinh R) (gsin R))
    (coshSpecial (gsin R) (gcos R))

/-! ## The values of the arms -/

section

variable (m : Mode) (x y : Binary32)

/-- A body run on `(x, y)` in the mode `m`. -/
def evM (e : Exp [.f32, .f32] (.tup [.f32, .f32])) : Binary32 × Binary32 := (Fn2I.mk "" e).runM m x y

theorem mainA_ev (f g h k : Fn1D) (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    evM m x y (mainA f g h k) =
    (near32M m (dirM m)
      (ExecFloat.Binary.mul (f.runM m (cutF (extF x))) (g.runM m (extF y)) m),
     near32M m (dirM m)
      (ExecFloat.Binary.mul (h.runM m (cutF (extF x))) (k.runM m (extF y)) m)) := by
  have ex := F64.extM_eq m hx
  have ey := F64.extM_eq m hy
  have c : ∀ (ρ : Env [.f32, .f32]) (a : Exp [.f32, .f32] .f64),
      (cutE a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        cutF (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a => by
    show (if decide _ = true then _ else if decide _ = true then _ else _) = _
    simp only [decide_eq_true_iff]
    rfl
  have e : (cutE (Γ := [.f32, .f32]) (.ext (v# 1))).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (env x y) = cutF (extF x) := (c _ _).trans (congrArg cutF ex)
  show (near32M m (dirM m) (ExecFloat.Binary.mul
        (f.runM m ((cutE (Γ := [.f32, .f32]) (.ext (v# 1))).evalM m
          (fun w => ExecFloat.Binary.ofNatBits w) (env x y))) (g.runM m (extM m y)) m),
      near32M m (dirM m) (ExecFloat.Binary.mul
        (h.runM m ((cutE (Γ := [.f32, .f32]) (.ext (v# 1))).evalM m
          (fun w => ExecFloat.Binary.ofNatBits w) (env x y))) (k.runM m (extM m y)) m)) = _
  rw [e, ey]

theorem ite_evM (c : Exp [.f32, .f32] .bool) (a b : Exp [.f32, .f32] (.tup [.f32, .f32]))
    (hc : c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y) = c.eval (env x y)) :
    evM m x y (.ite c a b) = if c.eval (env x y) = true then evM m x y a else evM m x y b := by
  rw [← hc]
  exact apply_ite (fun r : Ty.denote (.tup [.f32, .f32]) => (r.1, r.2.1))
    (c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y) = true)
    (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y))
    (b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env x y))

private theorem cond_iffM :
    (Exp.expect (.ite (isFinE (v# 0)) (isFinE (v# 1)) (.bconst false)) true :
      Exp [.f32, .f32] .bool).eval (env x y) = true ↔ F32.Fin32 x ∧ F32.Fin32 y := by
  have h1 := isFinE_iff (ρ := env x y) (v# 0)
  have h2 := isFinE_iff (ρ := env x y) (v# 1)
  change (if (isFinE (v# 0)).eval (env x y) = true then (isFinE (v# 1)).eval (env x y) else false)
    = true ↔ _
  split_ifs with h
  · exact ⟨fun h' => ⟨h2.1 h', h1.1 h⟩, fun h' => h2.2 h'.1⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (h1.2 h'.2) h⟩

theorem shellE_finM (n : String) (a b : Exp [.f32, .f32] (.tup [.f32, .f32])) (hx : F32.Fin32 x)
    (hy : F32.Fin32 y) : evM m x y (shellE n a b) = evM m x y a :=
  (ite_evM m x y _ _ _ rfl).trans (ite_eq_left ((cond_iffM x y).2 ⟨hx, hy⟩))

theorem shellE_notM (n : String) (a b : Exp [.f32, .f32] (.tup [.f32, .f32]))
    (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) : evM m x y (shellE n a b) = evM m x y b :=
  (ite_evM m x y _ _ _ rfl).trans (ite_eq_right fun hc => h ((cond_iffM x y).1 hc))

end

/-! ## The special arms -/

/-- A non-finite number times a finite nonzero one is not finite. -/
private theorem mul_nf {x : Binary32} (hx : ¬ F32.Fin32 x) {w : Binary64}
    (hw : NaN32 x ∨ (Fin64 w ∧ val w ≠ 0)) : ¬ Fin64 (extF x * w) := by
  rcases inf_or_nan32 hx with h | h
  · rcases hw with hw | ⟨hw, h0⟩
    · exact F64.nan_not_fin (nan_mul (.inl (nan_ext hw)))
    obtain ⟨p, q⟩ := inf_mul hw h0
    have inf : ∀ r : ℝ, ¬ Fin64 (F64.infOf64 r) := fun r => by
      unfold F64.infOf64
      split_ifs <;> decide
    rcases h with rfl | rfl
    · rw [ext_inf.1, p]; exact inf _
    · rw [ext_inf.2, q]; exact inf _
  · exact F64.nan_not_fin (nan_mul (.inl (nan_ext h)))

private theorem ext_nf {x : Binary32} (hx : ¬ F32.Fin32 x) : ¬ Fin64 (extF x) := by
  rcases inf_or_nan32 hx with h | h
  · rcases h with rfl | rfl
    · rw [ext_inf.1]; decide
    · rw [ext_inf.2]; decide
  · exact F64.nan_not_fin (nan_ext h)

private theorem extMM (m : Mode) {x : Binary32} (hx : ¬ F32.Fin32 x) : extM m x = extF x :=
  extM_nf m x hx

private theorem sq_nf {x : Binary32} (hx : ¬ F32.Fin32 x) : ¬ Fin64 (extF x * extF x) := by
  rcases inf_or_nan32 hx with h | h
  · rw [ext_sq_inf h]; decide
  · exact F64.nan_not_fin (nan_mul (.inl (nan_ext h)))

private theorem sq_mul_nf {x : Binary32} (hx : ¬ F32.Fin32 x) {w : Binary64}
    (hw : Fin64 w) (h0 : val w ≠ 0) : ¬ Fin64 (extF x * extF x * w) := by
  rcases inf_or_nan32 hx with h | h
  · rw [ext_sq_inf h, (inf_mul hw h0).1]
    unfold F64.infOf64
    split_ifs <;> decide
  · exact F64.nan_not_fin (nan_mul (.inl (nan_mul (.inl (nan_ext h)))))

section

variable (m : Mode) (x y : Binary32)

/-- The values of the special arms, arm by arm. -/
theorem special_evM (E a b d : Exp [.f32, .f32] (.tup [.f32, .f32]))
    (hE : E = .ite (isFinE (v# 0)) (.ite (isZeroE (v# 0)) a b) d) :
    (Zero32 y → evM m x y E = evM m x y a) ∧
      (F32.Fin32 y → F32.val y ≠ 0 → evM m x y E = evM m x y b) ∧
      (¬ F32.Fin32 y → evM m x y E = evM m x y d) := by
  subst hE
  have h1 := isFinE_iff (ρ := env x y) (v# 0)
  have h2 := isZeroE_iff (ρ := env x y) (v# 0)
  rw [ite_evM m x y _ _ _ rfl, ite_evM m x y _ _ _ rfl]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ite_eq_left (h1.2 h.1), ite_eq_left (h2.2 h)]
  · rw [ite_eq_left (h1.2 h), ite_eq_right (fun hc => h' (h2.1 hc).2)]
  · rw [ite_eq_right (fun hc => h (h1.1 hc))]

/-- The environment of `y`'s special arm in the mode `m`. -/
def env3M : Env [.f32, .f32, .f32] := .cons (t := .f32) (ExecFloat.Binary.sub y y m) (env x y)

variable (s c : Fn1D)

open Classical in
theorem sinhSpecial_evM
    (hc : ∀ y, F32.Fin32 y → Rel (c.runM m (extF y)) (Real.cos (F32.val y)) ud)
    (hs : ∀ y, F32.Fin32 y → Rel (s.runM m (extF y)) (Real.sin (F32.val y)) ud)
    (hsin : ∀ y, F32.Fin32 y → F32.val y ≠ 0 → Real.sin (F32.val y) ≠ 0)
    (hcos : ∀ y, F32.Fin32 y → Real.cos (F32.val y) ≠ 0) :
    (Zero32 y → evM m x y (sinhSpecial s c) = (x, y)) ∧
    (¬ F32.Fin32 x → F32.Fin32 y → F32.val y ≠ 0 → evM m x y (sinhSpecial s c) =
      (rndF (extF x * c.runM m (extF y)), rndF (extF x * extF x * s.runM m (extF y)))) ∧
    (¬ F32.Fin32 y → evM m x y (sinhSpecial s c) =
      (if Zero32 x then x else if F32.Fin32 x then y - y else x, y - y)) := by
  have h := special_evM m x y (sinhSpecial s c) _ _ _ rfl
  refine ⟨fun hz => (h.1 hz).trans rfl, fun hx hy h0 => (h.2.1 hy h0).trans ?_,
    fun hy => (h.2.2 hy).trans ?_⟩
  · have udl : ud < 1 := by rw [ud_eq]; norm_num
    have nc := sc_ne (hc y hy) udl (hcos y hy)
    have ns := sc_ne (hs y hy) udl (hsin y hy h0)
    show (F64.rndM m (ExecFloat.Binary.mul (extM m x) (c.runM m (extM m y)) m),
      F64.rndM m (ExecFloat.Binary.mul (ExecFloat.Binary.mul (extM m x) (extM m x) m)
        (s.runM m (extM m y)) m)) = _
    rw [extM_nf m x hx, F64.extM_eq m hy, mul64_nf m _ _ (ext_nf hx),
      rndM_nf m _ (mul_nf hx (.inr ⟨(hc y hy).1, nc.1⟩)), mul64_nf m _ _ (ext_nf hx),
      mul64_nf m _ _ (sq_nf hx), rndM_nf m _ (sq_mul_nf hx (hs y hy).1 ns.1)]
  · have h1 := isFinE_iff (ρ := env3M m x y) (v# 2)
    have h2 := isZeroE_iff (ρ := env3M m x y) (v# 2)
    show (if (isZeroE (v# 2)).eval (env3M m x y) = true then x else
      if (isFinE (v# 2)).eval (env3M m x y) = true then ExecFloat.Binary.sub y y m else x,
      ExecFloat.Binary.sub y y m) = _
    rw [sub32_nf m y y hy]
    exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
theorem coshSpecial_evM
    (hc : ∀ y, F32.Fin32 y → Rel (c.runM m (extF y)) (Real.cos (F32.val y)) ud)
    (hs : ∀ y, F32.Fin32 y → Rel (s.runM m (extF y)) (Real.sin (F32.val y)) ud)
    (hsin : ∀ y, F32.Fin32 y → F32.val y ≠ 0 → Real.sin (F32.val y) ≠ 0)
    (hcos : ∀ y, F32.Fin32 y → Real.cos (F32.val y) ≠ 0) :
    (¬ F32.Fin32 x → Zero32 y → evM m x y (coshSpecial s c) =
      (x * x, if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (¬ F32.Fin32 x → F32.Fin32 y → F32.val y ≠ 0 → evM m x y (coshSpecial s c) =
      (rndF (extF x * extF x * c.runM m (extF y)), rndF (extF x * s.runM m (extF y)))) ∧
    (¬ F32.Fin32 y → evM m x y (coshSpecial s c) =
      (if F32.Fin32 x then y - y else x * x, if Zero32 x then x else y - y)) := by
  have h := special_evM m x y (coshSpecial s c) _ _ _ rfl
  refine ⟨fun hx hz => (h.1 hz).trans ?_, fun hx hy h0 => (h.2.1 hy h0).trans ?_,
    fun hy => (h.2.2 hy).trans ?_⟩
  · have h1 := isNegE_iff (ρ := env x y) (v# 1)
    show (ExecFloat.Binary.mul x x m,
      if (isNegE (v# 1)).eval (env x y) = true then -y else y) = _
    rw [mul32_nf m x x hx]
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  · have udl : ud < 1 := by rw [ud_eq]; norm_num
    have nc := sc_ne (hc y hy) udl (hcos y hy)
    have ns := sc_ne (hs y hy) udl (hsin y hy h0)
    show (F64.rndM m (ExecFloat.Binary.mul (ExecFloat.Binary.mul (extM m x) (extM m x) m)
        (c.runM m (extM m y)) m),
      F64.rndM m (ExecFloat.Binary.mul (extM m x) (s.runM m (extM m y)) m)) = _
    rw [extM_nf m x hx, F64.extM_eq m hy, mul64_nf m _ _ (ext_nf hx),
      mul64_nf m _ _ (sq_nf hx), rndM_nf m _ (sq_mul_nf hx (hc y hy).1 nc.1),
      mul64_nf m _ _ (ext_nf hx), rndM_nf m _ (mul_nf hx (.inr ⟨(hs y hy).1, ns.1⟩))]
  · have h1 := isFinE_iff (ρ := env3M m x y) (v# 2)
    have h2 := isZeroE_iff (ρ := env3M m x y) (v# 2)
    show (if (isFinE (v# 2)).eval (env3M m x y) = true then ExecFloat.Binary.sub y y m else
      ExecFloat.Binary.mul x x m,
      if (isZeroE (v# 2)).eval (env3M m x y) = true then x else
      ExecFloat.Binary.sub y y m) = _
    rw [sub32_nf m y y hy]
    by_cases hx : F32.Fin32 x
    · rw [ite_eq_left hx, ite_eq_left (h1.2 hx)]
      exact congrArg₂ Prod.mk rfl (if_congr h2 rfl rfl)
    · rw [mul32_nf m x x hx]
      exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

end

end Mathri.Complex.Sinh
