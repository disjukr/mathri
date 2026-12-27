/-
`casin_pe4` and `cacos_pe4` in the directed modes: the program of the caller's mode behind any
round-to-nearest program that keeps the promise keeps it in every directed mode (`sin_ok`,
`cos_ok`). The same pieces serve `casinh` and `cacosh` (`Mathri.Complex.Asinh.F64.AnyMode.Spec`).
-/
module

public import Mathri.Complex.Asin.F64.AnyMode.Kernel
public import Mathri.Complex.Asin.Spec
public import Mathri.Complex.OrElse
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Complex.Asin.F64.Core
import Mathri.Complex.Asin.F64.Near
import Mathri.Complex.Sqrt.Sign64
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Complex.Asin.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp)
open Mathri.Real (atan2R)
open Mathri.Complex (asN asS)
open Mathri.Atan2.F64.AnyMode (nfF)

/-! ## The program's steps -/

section
variable (m : Mode) {Γ : List Ty}

theorem abs64E_evalM (a : Exp Γ .f64) (ρ : Env Γ) :
    (abs64E a).evalM m pool0 ρ = abs64F (a.evalM m pool0 ρ) := rfl

theorem sgE64_evalM (y a : Exp Γ .f64) (ρ : Env Γ) :
    (sgE64 y a).evalM m pool0 ρ = sg64 (y.evalM m pool0 ρ) (a.evalM m pool0 ρ) := by
  have h : (isNeg64E y).evalM m pool0 ρ = neg64 (y.evalM m pool0 ρ) :=
    isNeg64E_eq (v# 0) (.cons (y.evalM m pool0 ρ) .nil)
  show (if (isNeg64E y).evalM m pool0 ρ = true then -(a.evalM m pool0 ρ : Binary64)
    else a.evalM m pool0 ρ) = _
  rw [h]; rfl

theorem atan2E_evalM (y x : Exp Γ .f64) (ρ : Env Γ) :
    (atan2E y x).evalM m pool0 ρ = nfF m (y.evalM m pool0 ρ) (x.evalM m pool0 ρ) := by
  rw [← Mathri.Atan2.F64.AnyMode.nfFn_runM]; rfl

theorem withRedE_evalM (X : Exp [.f64, .f64] .f64) (Y : Exp [.f64, .f64, .f64] .f64)
    (out : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])) (x y ax ay : Binary64)
    (hX : X.evalM m pool0 (.cons y (.cons x .nil)) = ax)
    (hY : Y.evalM m pool0 (.cons ax (.cons y (.cons x .nil))) = ay) :
    (withRedE X Y out).evalM m pool0 (.cons y (.cons x .nil)) =
      if okP m ax ay then
        out.evalM m pool0 (.cons (redV m ax ay).2 (.cons (redV m ax ay).1
          (.cons ay (.cons ax (.cons y (.cons x .nil))))))
      else (nansE : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])).evalM m pool0
        (.cons ay (.cons ax (.cons y (.cons x .nil)))) := by
  have r := redE_evalM m ax ay
  unfold withRedE
  generalize redE = R at r ⊢
  simp only [Exp.evalM, hX, hY]
  have c : (okE (Γ := [.f64, .f64, .f64, .f64]) (v# 1) (v# 0)).evalM m pool0
      (.cons ay (.cons ax (.cons y (.cons x .nil)))) = okP m ax ay := rfl
  rw [c]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  change out.evalM m pool0 (Env.pushT (R.evalM m pool0 (.cons ay (.cons ax .nil)))
    (.cons ay (.cons ax (.cons y (.cons x .nil))))) = _
  rw [r]
  rfl

end

/-! ## Results -/

theorem nan_sg {y a : Binary64} (h : NaN64 a) : NaN64 (sg64 y a) := by
  unfold sg64
  cases neg64 y
  · exact h
  · unfold NaN64 ExecFloat.Binary.isNaN at *
    rw [ite_eq_left rfl, ExecFloat.Binary.toModel_neg]
    exact (Formats.BinaryInterchange.Model.isNaN_neg _).trans h

theorem nans_evalM (m : Mode) {Γ : List Ty} (ρ : Env Γ) :
    NaN64 ((nansE : Exp Γ _).evalM m pool0 ρ).1 := by
  show ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) = true
  decide +kernel

theorem close_neg {w : Binary64} {v : ℝ} (hf : Fin64 w) (h : F64.Close64 w v 4) :
    F64.Close64 (-w) (-v) 4 := by
  rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
  · refine .inl ⟨F64.neg_fin hf, ?_⟩
    rw [F64.val_neg hf, F64.ulp_neg, show -val w - -v = -(val w - v) by ring, abs_neg]
    exact h2
  · refine absurd hf ?_
    rw [h1]
    unfold F64.infOf64
    split_ifs <;> decide +kernel

/-- Where the guard holds and the `atan2` of the kernel's `N` decides, both parts are within 16
ulp: `Im` of `arsinh S`, and `atan2(X, N)`. -/
theorem atan_im {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x y : Binary64}
    (ok : okP m (abs64F x) (abs64F y) = true) :
    Fin64 x ∧ Fin64 y ∧ 1 / 2 ^ 990 ≤ val (abs64F y) ∧
      F64.Close64 (redV m (abs64F x) (abs64F y)).2
        (Real.arsinh (asS (val (abs64F x)) (val (abs64F y)))) 4 ∧
      Fin64 (redV m (abs64F x) (abs64F y)).2 ∧
      (NaN64 (nfF m (abs64F x) (redV m (abs64F x) (abs64F y)).1) ∨
        (val (abs64F x) ≠ 0 ∧ Fin64 (nfF m (abs64F x) (redV m (abs64F x) (abs64F y)).1) ∧
          F64.Close64 (nfF m (abs64F x) (redV m (abs64F x) (abs64F y)).1)
            (atan2R (val (abs64F x)) (asN (val (abs64F x)) (val (abs64F y)))) 4)) := by
  obtain ⟨fx, fy, h1, ly⟩ := ok_spec ok
  have fX := (abs64F_spec fx).1
  have fY := (abs64F_spec fy).1
  have x0 : 0 ≤ val (abs64F x) := by rw [(abs64F_spec fx).2]; exact abs_nonneg _
  obtain ⟨kn, fi, ci⟩ := red_spec hm fX x0 h1 fY ly
  refine ⟨fx, fy, ly, ci, fi, ?_⟩
  rcases Mathri.Atan2.F64.AnyMode.nfF_spec hm (abs64F x) (redV m (abs64F x) (abs64F y)).1 with
    h | ⟨-, -, s0, -, fw, hw⟩
  · exact .inl h
  have py : 0 < val (abs64F y) := lt_of_lt_of_le (by positivity) ly
  have N0 : 0 < asN (val (abs64F x)) (val (abs64F y)) :=
    py.trans_le (Mathri.Complex.Asin.le_asN py.le)
  obtain ⟨a, b⟩ := at_spec N0 (lt_of_le_of_ne x0 (Ne.symm s0)) kn.err
  exact .inr ⟨s0, fw, done fw hw a b⟩

/-- Both parts decided at finite nonzero arguments, within 16 ulp; else a NaN. -/
def Partial (r : Binary64 × Binary64) (x y : Binary64) (v : ℂ) : Prop :=
  NaN64 r.1 ∨ NaN64 r.2 ∨
    (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0 ∧ CClose64 r v 4)

/-- A partial program in front of `g`: `g`'s values where an argument is zero or not finite. -/
theorem orElse_ends {g h : Binary64 → Binary64 → Binary64 × Binary64} {v : Binary64 → Binary64 → ℂ}
    (p : ∀ x y, Partial (h x y) x y (v x y)) {x y : Binary64}
    (n : ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0)) : orElse h g x y = g x y := by
  rcases orElse_cases h g x y with e | ⟨-, a, b⟩
  · exact e
  rcases p x y with c | c | ⟨c1, c2, c3, c4, -⟩
  · exact absurd c a
  · exact absurd c b
  · exact absurd ⟨c1, c2, c3, c4⟩ n

/-- And where all are finite, `g`'s closeness is kept. -/
theorem orElse_close {g h : Binary64 → Binary64 → Binary64 × Binary64} {x y : Binary64} {v : ℂ}
    (p : Partial (h x y) x y v) (c : CClose64 (g x y) v 4) : CClose64 (orElse h g x y) v 4 := by
  rcases orElse_cases h g x y with e | ⟨e, a, b⟩
  · rw [e]; exact c
  rcases p with d | d | ⟨-, -, -, -, d⟩
  · exact absurd d a
  · exact absurd d b
  · rw [e]; exact d

theorem inf_not_fin {x : Binary64} (h : Inf64 x) : ¬ Fin64 x := by
  unfold Fin64
  rcases h with rfl | rfl <;> decide +kernel

theorem casinEnds_orElse {A : Angles} {g h : Binary64 → Binary64 → Binary64 × Binary64}
    (n : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0) → orElse h g x y = g x y)
    (e : CasinEnds64 A g) : CasinEnds64 A (orElse h g) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  refine ⟨fun x y f z => ?_, fun x y fx fy z a => ?_, fun x y i => ?_, fun x y f i => ?_,
    fun x y i => ?_, fun x y i j k l => ?_⟩
  · rw [n x y (fun c => c.2.2.1 z)]; exact e1 x y f z
  · rw [n x y (fun c => c.2.2.2 z)]; exact e2 x y fx fy z a
  · rw [n x y (fun c => inf_not_fin i c.1)]; exact e3 x y i
  · rw [n x y (fun c => inf_not_fin i c.2.1)]; exact e4 x y f i
  · rw [n x y (fun c => by
      rcases i with ⟨a, -⟩ | ⟨-, a⟩
      · exact inf_not_fin a c.1
      · exact inf_not_fin a c.2.1)]
    exact e5 x y i
  · rw [n x y (fun c => by
      rcases l with a | a
      · exact not_fin_nan64 a c.1
      · exact not_fin_nan64 a c.2.1)]
    exact e6 x y i j k l

theorem cacosEnds_orElse {A : Angles} {g h : Binary64 → Binary64 → Binary64 × Binary64}
    (n : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0) → orElse h g x y = g x y)
    (e : CacosEnds64 A g) : CacosEnds64 A (orElse h g) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  have inf : Inf64 F64.inf64 ∧ Inf64 F64.ninf64 := ⟨.inl rfl, .inr rfl⟩
  refine ⟨fun x y fx fy z => ?_, fun x y i => ?_, fun y f => ?_, fun y i => ?_, fun x y f i => ?_,
    fun x y i => ?_, fun x y f z a => ?_, fun x y i j k l => ?_⟩
  · rw [n x y (fun c => c.2.2.2 z)]; exact e1 x y fx fy z
  · rw [n x y (fun c => by
      rcases i with a | a
      · exact inf_not_fin a c.1
      · exact inf_not_fin a c.2.1)]
    exact e2 x y i
  · rw [n _ y (fun c => inf_not_fin inf.1 c.1), n _ y (fun c => inf_not_fin inf.2 c.1)]
    exact e3 y f
  · rw [n _ y (fun c => inf_not_fin inf.1 c.1), n _ y (fun c => inf_not_fin inf.2 c.1)]
    exact e4 y i
  · rw [n x y (fun c => inf_not_fin i c.2.1)]; exact e5 x y f i
  · rw [n x y (fun c => by
      rcases i with ⟨a, -⟩ | ⟨-, a⟩
      · exact inf_not_fin a c.1
      · exact inf_not_fin a c.2.1)]
    exact e6 x y i
  · rw [n x y (fun c => c.2.2.1 z)]; exact e7 x y f z a
  · rw [n x y (fun c => by
      rcases l with a | a
      · exact not_fin_nan64 a c.1
      · exact not_fin_nan64 a c.2.1)]
    exact e8 x y i j k l

/-! ## `casin` and `cacos` -/

private theorem sin_any {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    Partial (sinAlt.runM m x y) x y
      (sideIm (casinC (c64 (x, y))) (val y) (neg64 y)) := by
  have e : sinAlt.runM m x y =
      ((sinE.evalM m pool0 (.cons y (.cons x .nil))).1,
        (sinE.evalM m pool0 (.cons y (.cons x .nil))).2.1) := rfl
  have s : sinE.evalM m pool0 (.cons y (.cons x .nil)) =
      if okP m (abs64F x) (abs64F y) then
        (sg64 x (nfF m (abs64F x) (redV m (abs64F x) (abs64F y)).1),
          sg64 y (redV m (abs64F x) (abs64F y)).2, ())
      else (nansE : Exp [.f64, .f64, .f64, .f64] _).evalM m pool0
        (.cons (abs64F y) (.cons (abs64F x) (.cons y (.cons x .nil)))) := by
    unfold sinE
    rw [withRedE_evalM m _ _ _ x y (abs64F x) (abs64F y) rfl rfl]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    simp only [pairE, Exp.evalM, sgE64_evalM, atan2E_evalM, Env.get]
  rw [e, s]
  by_cases ok : okP m (abs64F x) (abs64F y) = true
  swap
  · rw [ite_eq_right ok]; exact .inl (nans_evalM m _)
  rw [ite_eq_left ok]
  obtain ⟨fx, fy, ly, ci, fi, h⟩ := atan_im hm ok
  rcases h with h | ⟨s0, fw, cw⟩
  · exact .inl (nan_sg h)
  have vx := (abs64F_spec fx).2
  have vy := (abs64F_spec fy).2
  have xne : val x ≠ 0 := fun z => s0 (by rw [vx, z, abs_zero])
  have yne : val y ≠ 0 := fun z => by
    rw [vy, z, abs_zero] at ly; exact absurd ly (not_le.2 (by positivity))
  refine .inr (.inr ⟨fx, fy, xne, yne, ?_⟩)
  obtain ⟨n1, n2⟩ := neg64_val fx
  obtain ⟨n3, n4⟩ := neg64_val fy
  obtain ⟨s1, s2⟩ := Mathri.Complex.Asin.casin_side n1 n2 n3 n4
  rw [vx, vy, Mathri.Complex.Asin.asN_absy, Mathri.Complex.Asin.asN_abs] at cw
  rw [vx, vy, Mathri.Complex.Asin.asS_absy, Mathri.Complex.Asin.asS_abs] at ci
  unfold CClose64 c64
  rw [s1, s2]
  dsimp only
  exact ⟨close64_sg fw cw, close64_sg fi ci⟩

private theorem cos_any {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    Partial (cosAlt.runM m x y) x y
      (sideIm (cacosC (c64 (x, y))) (val y) (!neg64 y)) := by
  have e : cosAlt.runM m x y =
      ((cosE.evalM m pool0 (.cons y (.cons x .nil))).1,
        (cosE.evalM m pool0 (.cons y (.cons x .nil))).2.1) := rfl
  have s : cosE.evalM m pool0 (.cons y (.cons x .nil)) =
      if okP m (abs64F x) (abs64F y) then
        (nfF m (redV m (abs64F x) (abs64F y)).1 x,
          sg64 y (-(redV m (abs64F x) (abs64F y)).2), ())
      else (nansE : Exp [.f64, .f64, .f64, .f64] _).evalM m pool0
        (.cons (abs64F y) (.cons (abs64F x) (.cons y (.cons x .nil)))) := by
    unfold cosE
    rw [withRedE_evalM m _ _ _ x y (abs64F x) (abs64F y) rfl rfl]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    simp only [pairE, Exp.evalM, sgE64_evalM, atan2E_evalM, Env.get]
  rw [e, s]
  by_cases ok : okP m (abs64F x) (abs64F y) = true
  swap
  · rw [ite_eq_right ok]; exact .inl (nans_evalM m _)
  rw [ite_eq_left ok]
  obtain ⟨fx, fy, h1, ly⟩ := ok_spec ok
  have fX := (abs64F_spec fx).1
  have fY := (abs64F_spec fy).1
  have vx := (abs64F_spec fx).2
  have vy := (abs64F_spec fy).2
  have x0 : 0 ≤ val (abs64F x) := by rw [vx]; exact abs_nonneg _
  obtain ⟨kn, fi, ci⟩ := red_spec hm fX x0 h1 fY ly
  rcases Mathri.Atan2.F64.AnyMode.nfF_spec hm (redV m (abs64F x) (abs64F y)).1 x with
    h | ⟨-, -, -, xne, fw, hw⟩
  · exact .inl h
  have yne : val y ≠ 0 := fun z => by
    rw [vy, z, abs_zero] at ly; exact absurd ly (not_le.2 (by positivity))
  refine .inr (.inr ⟨fx, fy, xne, yne, ?_⟩)
  have py : 0 < val (abs64F y) := lt_of_lt_of_le (by positivity) ly
  have N0 : 0 < asN (val (abs64F x)) (val (abs64F y)) :=
    py.trans_le (Mathri.Complex.Asin.le_asN py.le)
  obtain ⟨a, b⟩ := ac_spec N0 xne kn.err
  have cw := done fw hw a b
  obtain ⟨n3, n4⟩ := neg64_val fy
  obtain ⟨s1, s2⟩ := Mathri.Complex.Asin.cacos_side (x := val x) n3 n4
  rw [vx, vy, Mathri.Complex.Asin.asN_absy, Mathri.Complex.Asin.asN_abs] at cw
  rw [vx, vy, Mathri.Complex.Asin.asS_absy, Mathri.Complex.Asin.asS_abs] at ci
  unfold CClose64 c64
  rw [s1, s2, Mathri.Complex.Asin.acR_eq]
  refine ⟨cw, ?_⟩
  have := close64_sg (y := y) (F64.neg_fin fi) (close_neg fi ci)
  dsimp only
  cases hn : neg64 y <;> rw [hn] at this
  · simpa only [Bool.false_eq_true, ite_false] using this
  · simpa only [ite_true, neg_neg] using this

/-- **`casin` in the directed modes.** -/
theorem sin_ok {g : Binary64 → Binary64 → Binary64 × Binary64} (h : CasinSpec64 g 4) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) : CasinSpec64 (orElse (sinAlt.runM m) g) 4 :=
  ⟨fun x y fx fy => orElse_close (sin_any hm x y) (h.1 x y fx fy),
    casinEnds_orElse (fun _ _ => orElse_ends (sin_any hm)) h.2⟩

/-- **`cacos` in the directed modes.** -/
theorem cos_ok {g : Binary64 → Binary64 → Binary64 × Binary64} (h : CacosSpec64 g 4) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) : CacosSpec64 (orElse (cosAlt.runM m) g) 4 :=
  ⟨fun x y fx fy => orElse_close (cos_any hm x y) (h.1 x y fx fy),
    cacosEnds_orElse (fun _ _ => orElse_ends (cos_any hm)) h.2⟩

end Mathri.Complex.Asin.F64.AnyMode
