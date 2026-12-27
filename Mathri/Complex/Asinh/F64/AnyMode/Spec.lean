/-
`casinh_pe4` and `cacosh_pe4` in the directed modes, by the kernel of `casin`
(`Mathri.Complex.Asin.F64.AnyMode`): `sinh_ok`, `cosh_ok`.
-/
module

public import Mathri.Complex.Asin.F64.AnyMode.Spec
public import Mathri.Complex.Asinh.Spec
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Complex.Asin.F64.Core
import Mathri.Complex.Asin.F64.Near
import Mathri.Complex.Sqrt.Sign64
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Complex.Asinh.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Real (atan2R)
open Mathri.Complex (asN asS)
open Mathri.Atan2.F64.AnyMode (nfF)
open Mathri.Complex.Asin.F64.AnyMode

private theorem casinh_side {x y : ℝ} {nx ny : Bool} (a1 : 0 < x → nx = false)
    (a2 : x < 0 → nx = true) (b1 : 0 < y → ny = false) (b2 : y < 0 → ny = true) :
    (sideRe (casinhC ⟨x, y⟩) x nx).re =
      (if nx then -Real.arsinh (asS y x) else Real.arsinh (asS y x)) ∧
    (sideRe (casinhC ⟨x, y⟩) x nx).im =
      if ny then -atan2R |y| (asN y x) else atan2R |y| (asN y x) := by
  obtain ⟨q1, q2⟩ := casinhC_parts x y
  obtain ⟨p1, p2, p3, p4⟩ := casinC_parts y (-x)
  obtain ⟨s1, s2⟩ := sideRe_eq (w := casinhC ⟨x, y⟩)
    (fun h => by rw [q1]; exact neg_nonneg.2 (p4 (neg_neg_of_pos h)).le)
    (fun h => by rw [q1]; exact neg_nonpos.2 (p3 (neg_pos.2 h)).le) a1 a2
  rw [s1, s2, q1, q2, abs_neg, p1, p2, Mathri.Complex.asS_neg, Mathri.Complex.asN_neg]
  exact ⟨rfl, Mathri.Complex.Asin.atan2R_sgn (Mathri.Complex.asN_nonneg y x) b1 b2⟩

private theorem cacosh_side {x y : ℝ} {ny : Bool} (b1 : 0 < y → ny = false)
    (b2 : y < 0 → ny = true) :
    (sideIm (cacoshC ⟨x, y⟩) y ny).re = Real.arsinh (asS x y) ∧
    (sideIm (cacoshC ⟨x, y⟩) y ny).im =
      if ny then -atan2R (asN x y) x else atan2R (asN x y) x := by
  obtain ⟨p1, p2, p3, p4⟩ := cacoshC_parts x y
  obtain ⟨s1, s2⟩ := sideIm_eq (w := cacoshC ⟨x, y⟩) p3 p4 b1 b2
  rw [s1, s2, p1, p2, Mathri.Complex.Asin.acR_eq]
  exact ⟨rfl, rfl⟩

private theorem sinh_any {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x y : Binary64) :
    Partial (sinhAlt.runM m x y) x y
      (sideRe (casinhC (c64 (x, y))) (val x) (neg64 x)) := by
  have e : sinhAlt.runM m x y =
      ((sinhE.evalM m pool0 (.cons y (.cons x .nil))).1,
        (sinhE.evalM m pool0 (.cons y (.cons x .nil))).2.1) := rfl
  have s : sinhE.evalM m pool0 (.cons y (.cons x .nil)) =
      if okP m (abs64F y) (abs64F x) then
        (sg64 x (redV m (abs64F y) (abs64F x)).2,
          sg64 y (nfF m (abs64F y) (redV m (abs64F y) (abs64F x)).1), ())
      else (nansE : Exp [.f64, .f64, .f64, .f64] _).evalM m pool0
        (.cons (abs64F x) (.cons (abs64F y) (.cons y (.cons x .nil)))) := by
    unfold sinhE
    rw [withRedE_evalM m _ _ _ x y (abs64F y) (abs64F x) rfl rfl]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    simp only [pairE, Exp.evalM, sgE64_evalM, atan2E_evalM, Env.get]
  rw [e, s]
  by_cases ok : okP m (abs64F y) (abs64F x) = true
  swap
  · rw [ite_eq_right ok]; exact .inl (nans_evalM m _)
  rw [ite_eq_left ok]
  obtain ⟨fy, fx, lx, ci, fi, h⟩ := atan_im hm ok
  rcases h with h | ⟨s0, fw, cw⟩
  · exact .inr (.inl (nan_sg h))
  have vx := (abs64F_spec fx).2
  have vy := (abs64F_spec fy).2
  have yne : val y ≠ 0 := fun z => s0 (by rw [vy, z, abs_zero])
  have xne : val x ≠ 0 := fun z => by
    rw [vx, z, abs_zero] at lx; exact absurd lx (not_le.2 (by positivity))
  refine .inr (.inr ⟨fx, fy, xne, yne, ?_⟩)
  obtain ⟨n1, n2⟩ := neg64_val fx
  obtain ⟨n3, n4⟩ := neg64_val fy
  obtain ⟨s1, s2⟩ := casinh_side n1 n2 n3 n4
  rw [vx, vy, Mathri.Complex.Asin.asN_absy, Mathri.Complex.Asin.asN_abs] at cw
  rw [vx, vy, Mathri.Complex.Asin.asS_absy, Mathri.Complex.Asin.asS_abs] at ci
  unfold CClose64 c64
  rw [s1, s2]
  dsimp only
  exact ⟨close64_sg fi ci, close64_sg fw cw⟩

private theorem cosh_any {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x y : Binary64) :
    Partial (coshAlt.runM m x y) x y
      (sideIm (cacoshC (c64 (x, y))) (val y) (neg64 y)) := by
  have e : coshAlt.runM m x y =
      ((coshE.evalM m pool0 (.cons y (.cons x .nil))).1,
        (coshE.evalM m pool0 (.cons y (.cons x .nil))).2.1) := rfl
  have s : coshE.evalM m pool0 (.cons y (.cons x .nil)) =
      if okP m (abs64F x) (abs64F y) then
        ((redV m (abs64F x) (abs64F y)).2,
          sg64 y (nfF m (redV m (abs64F x) (abs64F y)).1 x), ())
      else (nansE : Exp [.f64, .f64, .f64, .f64] _).evalM m pool0
        (.cons (abs64F y) (.cons (abs64F x) (.cons y (.cons x .nil)))) := by
    unfold coshE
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
  · exact .inr (.inl (nan_sg h))
  have yne : val y ≠ 0 := fun z => by
    rw [vy, z, abs_zero] at ly; exact absurd ly (not_le.2 (by positivity))
  refine .inr (.inr ⟨fx, fy, xne, yne, ?_⟩)
  have py : 0 < val (abs64F y) := lt_of_lt_of_le (by positivity) ly
  have N0 : 0 < asN (val (abs64F x)) (val (abs64F y)) :=
    py.trans_le (Mathri.Complex.Asin.le_asN py.le)
  obtain ⟨a, b⟩ := ac_spec N0 xne kn.err
  have cw := done fw hw a b
  obtain ⟨n3, n4⟩ := neg64_val fy
  obtain ⟨s1, s2⟩ := cacosh_side (x := val x) n3 n4
  rw [vx, vy, Mathri.Complex.Asin.asN_absy, Mathri.Complex.Asin.asN_abs] at cw
  rw [vx, vy, Mathri.Complex.Asin.asS_absy, Mathri.Complex.Asin.asS_abs] at ci
  unfold CClose64 c64
  rw [s1, s2]
  exact ⟨ci, close64_sg fw cw⟩

/-- The four parts exchanged are a `casin`'s. -/
private theorem casinhEnds_orElse {g h : Binary64 → Binary64 → Binary64 × Binary64}
    (n : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0) → orElse h g x y = g x y)
    (e : CasinhEnds64 g) : CasinhEnds64 (orElse h g) :=
  casinEnds_orElse (g := fun y x => ((g x y).2, (g x y).1))
    (h := fun y x => ((h x y).2, (h x y).1)) (fun y x c => by
      have m := n x y (fun d => c ⟨d.2.1, d.1, d.2.2.2, d.2.2.1⟩)
      have e : orElse (fun y x => ((h x y).2, (h x y).1)) (fun y x => ((g x y).2, (g x y).1)) y x =
          ((orElse h g x y).2, (orElse h g x y).1) := by
        unfold orElse
        dsimp only
        rw [Bool.or_comm]
        split_ifs <;> rfl
      rw [e, m]) e |> fun r => by
    have f : (fun y x => ((orElse h g x y).2, (orElse h g x y).1)) =
        orElse (fun y x => ((h x y).2, (h x y).1)) (fun y x => ((g x y).2, (g x y).1)) := by
      funext y x
      unfold orElse
      dsimp only
      rw [Bool.or_comm]
      split_ifs <;> rfl
    unfold CasinhEnds64
    rw [f]
    exact r

private theorem cacoshEnds_orElse {g h : Binary64 → Binary64 → Binary64 × Binary64}
    (n : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0) → orElse h g x y = g x y)
    (e : CacoshEnds64 g) : CacoshEnds64 (orElse h g) := by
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

/-- **`casinh` in the directed modes.** -/
theorem sinh_ok {g : Binary64 → Binary64 → Binary64 × Binary64} (h : CasinhSpec64 g 4) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    CasinhSpec64 (orElse (sinhAlt.runM m) g) 4 :=
  ⟨fun x y fx fy => orElse_close (sinh_any hm x y) (h.1 x y fx fy),
    casinhEnds_orElse (fun _ _ => orElse_ends (sinh_any hm)) h.2⟩

/-- **`cacosh` in the directed modes.** -/
theorem cosh_ok {g : Binary64 → Binary64 → Binary64 × Binary64} (h : CacoshSpec64 g 4) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    CacoshSpec64 (orElse (coshAlt.runM m) g) 4 :=
  ⟨fun x y fx fy => orElse_close (cosh_any hm x y) (h.1 x y fx fy),
    cacoshEnds_orElse (fun _ _ => orElse_ends (cosh_any hm)) h.2⟩

end Mathri.Complex.Asinh.F64.AnyMode
