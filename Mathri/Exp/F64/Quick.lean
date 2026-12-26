/-
The trivial results of the binary64 `exp`: for `|x| < 2^-54` it is `1`, and from `|x| = 746` up it overflows or
underflows, by the one operation of `Mathri.Exp2.quickVal64` (`Mathri.IR.Exp.quick`). The programs run their
bodies in round-to-nearest only, where the value is the correctly rounded result.
-/
module

public import Mathri.Exp2.F64.Quick
public import Mathri.Exp.Promise
import Mathri.Exp.F64.TinyRest
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word of `2^-54`, and that of `746`: from it up, `e^x` overflows or underflows. -/
def wQSe : ℕ := 0x3c90000000000000
def wQBe : ℕ := 0x4087500000000000

/-- The trivial results of `exp`, with FMA and without. -/
def expQuick (f : Bool) : Quick [.f64] .f64 := ⟨F64.quickCond wQSe wQBe, quickVal64 f wQSe⟩

/-- **The trivial results keep the promise of `exp`** at every `x` they take, correctly rounded. -/
theorem expQuick_at (f : Bool) {pool : ℕ → Binary32} {x y : Binary64}
    (h : (expQuick f).cond.evalP pool (.cons x .nil) = true)
    (hy : y = (expQuick f).val.evalP pool (.cons x .nil)) :
    Fin64 x ∧ (val x < 1024 * Real.log 2 → Fin64 y ∧
        val y = FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt (Real.exp (val x))) ∧
      (1024 * Real.log 2 ≤ val x → y = inf64) ∧ (val x ≤ -1075 * Real.log 2 → y = zero64) := by
  have hB : wordAbs wQBe = 746 := by unfold wordAbs wQBe; norm_num
  have hS : wordAbs wQSe = 1 / 2 ^ 54 := by unfold wordAbs wQSe; norm_num
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hL := Mathri.Real.log2_pos
  obtain ⟨hx, h⟩ := quickVal64_spec f (S := wQSe) (B := wQBe) (by decide) (by decide) (by decide) hS.le h
  change y = (quickVal64 f wQSe).evalP pool (.cons x .nil) at hy
  rw [← hy, hB, hS] at h
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv := abs_lt.1 h1
    have hq : (1 / 2 ^ 54 : ℝ) ≤ 1 / 2 := by norm_num
    refine ⟨fun _ => ⟨h2, ?_⟩, fun hc => ?_, fun hc => ?_⟩
    · rw [h3]; exact (tinyCR_exp h1).2 ▸ wOne64_spec.2.symm
    · norm_num at l1; linarith only [hv.2, hc, l1, hq]
    · norm_num at l1; linarith only [hv.1, hc, l1, hq]
  · norm_num at l1 l2
    refine ⟨fun hc => ?_, fun _ => h2, fun hc => ?_⟩
    · linarith only [h1, hc, l2]
    · linarith only [h1, hc, l1]
  · norm_num at l1 l2
    have hr : FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt (Real.exp (val x)) = 0 := by
      rw [Mathri.Real.exp_eq_two_rpow]
      refine roundAt_two_rpow_m1075 ?_
      rw [div_le_iff₀ hL]
      linarith only [h1, l2]
    refine ⟨fun _ => ?_, fun hc => ?_, fun _ => h2⟩
    · rw [h2, hr]; exact zero64_spec
    · linarith only [h1, hc, l1]

/-- **A program of `exp` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem expQuick_sound {f g : Fn1D} {fm : Bool} (hq : f.QuickOr g (expQuick fm)) :
    ∀ {a : Acc}, Acc.cr.le a → exp.promise f a → exp.promise g a := by
  have key : ∀ x : Binary64, g.run x = f.run x ∨
      Fin64 x ∧ (val x < 1024 * Real.log 2 → Fin64 (g.run x) ∧ val (g.run x) =
        FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt (Real.exp (val x))) ∧
        (1024 * Real.log 2 ≤ val x → g.run x = inf64) ∧ (val x ≤ -1075 * Real.log 2 → g.run x = zero64) := by
    intro x
    have h := hq .nearest x
    rw [Fn1D.runM_nearest, Fn1D.runM_nearest, Exp.evalM_nearest, Exp.evalM_nearest] at h
    exact h.imp id fun ⟨hc, e⟩ => expQuick_at fm hc e
  have ends : ExpSpecEnds64 f.run → ExpSpecEnds64 g.run := by
    intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases key x with e | ⟨-, h⟩
      · rw [e]; exact h1 x hx hv
      · exact h.2.1 hv
    · rcases key x with e | ⟨-, h⟩
      · rw [e]; exact h2 x hx hv
      · exact h.2.2 hv
    · rcases key x with e | ⟨h, -⟩
      · rw [e]; exact h3 x hx
      · exact absurd h (nan_not_fin hx)
    · exact (key inf64).elim (·.trans h4) fun h => absurd h.1 (by decide)
    · exact (key ninf64).elim (·.trans h5) fun h => absurd h.1 (by decide)
  intro a ha h
  cases a with
  | cr =>
    refine ⟨fun x hx hv => ?_, ends h.2⟩
    rcases key x with e | ⟨-, hr⟩
    · rw [e]; exact h.1 x hx hv
    · exact hr.1 hv
  | p n =>
    refine ⟨fun x hx hv => ?_, ends h.2⟩
    rcases key x with e | ⟨-, hr⟩
    · rw [e]; exact h.1 x hx hv
    · exact F64.close_of_rn (hr.1 hv) ha

end Mathri.Exp
