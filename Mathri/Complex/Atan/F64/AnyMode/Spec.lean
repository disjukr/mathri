/-
`catan_pe4` in the directed modes: `atan (x + iy)` is `atanh (y + ix)` with the parts exchanged, so
the partial program on `catanh`'s kernel decides within 16 ulp (`atan_any`), and with
round-to-nearest's program behind it keeps the promise (`atan_ok`).
-/
module

public import Mathri.Complex.Atanh.F64.AnyMode.Spec
public import Mathri.Complex.Atan.Spec
import Mathri.Complex.Atanh.F64.AnyMode.Bounds
import Mathri.Complex.Sqrt.Sign
import Mathri.Complex.Sqrt.Sign64
import Mathri.Complex.Asin.F64.Special
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Atan.F64.AnyMode

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Asin.F64.AnyMode (pool0 nansE Partial orElse_ends orElse_close sgE64_evalM
  nan_sg nans_evalM inf_not_fin)
open Mathri.Complex.Atanh.F64.AnyMode (atanE atanAlt redV okQ okQ_spec red_spec withRedE_evalM)
open Mathri.Complex.Atanh (atanhC reA qA ang)

private theorem atan_any {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x y : Binary64) : Partial (atanAlt.runM m x y) x y (Complex.arctan (c64 (x, y))) := by
  have e : atanAlt.runM m x y =
      ((atanE.evalM m pool0 (.cons y (.cons x .nil))).1,
        (atanE.evalM m pool0 (.cons y (.cons x .nil))).2.1) := rfl
  have s : atanE.evalM m pool0 (.cons y (.cons x .nil)) =
      if okQ m (abs64F y) (abs64F x) then
        (sg64 x (redV m (abs64F y) (abs64F x)).2,
          sg64 y (redV m (abs64F y) (abs64F x)).1, ())
      else (nansE : Exp [.f64, .f64, .f64, .f64] _).evalM m pool0
        (.cons (abs64F x) (.cons (abs64F y) (.cons y (.cons x .nil)))) := by
    unfold atanE
    rw [withRedE_evalM m _ _ _ x y (abs64F y) (abs64F x) rfl rfl]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    simp only [pairE, Exp.evalM, sgE64_evalM, Env.get]
  rw [e, s]
  by_cases ok : okQ m (abs64F y) (abs64F x) = true
  swap
  · rw [ite_eq_right ok]; exact .inl (nans_evalM m _)
  rw [ite_eq_left ok]
  obtain ⟨fy, fx, y0, h1, lx⟩ := okQ_spec ok
  have fX := (abs64F_spec fy).1
  have fY := (abs64F_spec fx).1
  have vx := (abs64F_spec fx).2
  have vy := (abs64F_spec fy).2
  obtain ⟨⟨fr, cr⟩, ci⟩ := red_spec hm fX y0.le h1 fY lx
  rcases ci with h | ⟨fi, ci⟩
  · exact .inl (nan_sg h)
  have yne : val y ≠ 0 := fun z => by rw [vy, z, abs_zero] at y0; exact lt_irrefl _ y0
  have xne : val x ≠ 0 := fun z => by
    rw [vx, z, abs_zero] at lx; exact absurd lx (not_le.2 (by positivity))
  refine .inr (.inr ⟨fx, fy, xne, yne, ?_⟩)
  obtain ⟨n1, n2⟩ := neg64_val fx
  obtain ⟨n3, n4⟩ := neg64_val fy
  rw [vy] at cr ci h1
  rw [vx] at cr ci
  have cut : ¬ (1 ≤ |val y| ∧ val x = 0) := fun h => xne h.2
  have rex : (Complex.arctan ⟨val x, val y⟩).re =
      (if neg64 x then -(ang ((1 - |val y|) * (1 + |val y|) - |val x| ^ 2) (2 * |val x|) / 2)
        else ang ((1 - |val y|) * (1 + |val y|) - |val x| ^ 2) (2 * |val x|) / 2) := by
    rw [arctan_re cut, sq_abs]
    rcases lt_or_gt_of_ne xne with c | c
    · rw [Atanh.atanhC_im_neg c, abs_of_neg c, n2 c]; rfl
    · rw [Atanh.atanhC_im c, abs_of_pos c, n1 c]; rfl
  have imy : (Complex.arctan ⟨val x, val y⟩).im =
      (if neg64 y then -reA |val y| |val x| else reA |val y| |val x|) := by
    have q : reA (val y) (val x) = reA |val y| |val x| := by
      unfold reA qA; rw [abs_abs, sq_abs]
    rw [arctan_im, Atanh.atanhC_re (fun h => xne h.2), q]
    rcases lt_or_gt_of_ne yne with c | c
    · rw [ite_eq_left c, n4 c, neg_one_mul]; rfl
    · rw [ite_eq_right (not_lt.2 c.le), n3 c, one_mul]; rfl
  unfold CClose64 c64
  rw [rex, imy]
  dsimp only
  exact ⟨close64_sg fi ci, close64_sg fr cr⟩

/-- **`catan` in the directed modes.** -/
theorem atan_ok {g : Binary64 → Binary64 → Binary64 × Binary64} (h : Spec64 g 4) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) : Spec64 (orElse (atanAlt.runM m) g) 4 := by
  have n : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0) →
      orElse (atanAlt.runM m) g x y = g x y := fun _ _ => orElse_ends (atan_any hm)
  refine ⟨fun x y fx fy c => orElse_close (atan_any hm x y) (h.main x y fx fy c),
    fun x y fx fy a z => ?_, fun x y fx fy a z => ?_, fun x y fx fy a z => ?_,
    fun x y fy z => ?_, fun x y i => ?_, fun x y i j k => ?_⟩
  · rw [n x y (fun c => c.2.2.1 z)]; exact h.cut x y fx fy a z
  · rw [n x y (fun c => c.2.2.1 z)]; exact h.pole x y fx fy a z
  · rw [n x y (fun c => c.2.2.1 z)]; exact h.zeroRe x y fx fy a z
  · rw [n x y (fun c => c.2.2.2 z)]; exact h.zeroIm x y fy z
  · rw [n x y (fun c => by
      rcases i with i | i
      · exact inf_not_fin i c.1
      · exact inf_not_fin i c.2.1)]
    exact h.inf x y i
  · rw [n x y (fun c => by
      rcases k with a | a
      · exact not_fin_nan64 a c.1
      · exact not_fin_nan64 a c.2.1)]
    exact h.nan x y i j k

end Mathri.Complex.Atan.F64.AnyMode
