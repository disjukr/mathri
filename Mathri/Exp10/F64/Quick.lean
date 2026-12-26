/-
The trivial results of the binary64 `exp10`: for `|x| < 2^-56` it is `1`, and from `|x| = 324` up it overflows
or underflows, by the one operation of `Mathri.Exp2.quickVal64` (`Mathri.IR.Exp.quick`). The programs run
their bodies in round-to-nearest only, where the value is the correctly rounded result.
-/
module

public import Mathri.Exp2.F64.Quick
public import Mathri.Exp10.Promise
import Mathri.Exp10.Real
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word of `2^-56`, and that of `324`: from it up, `10^x` overflows or underflows. -/
def wQS10 : ℕ := 0x3c70000000000000
def wQB10 : ℕ := 0x4074400000000000

/-- The trivial results of `exp10`, with FMA and without. -/
def exp10Quick (f : Bool) : Quick [.f64] .f64 := ⟨F64.quickCond wQS10 wQB10, quickVal64 f wQS10⟩

/-- **The trivial results keep the promise of `exp10`** at every `x` they take, correctly rounded. -/
theorem exp10Quick_at (f : Bool) {pool : ℕ → Binary32} {x y : Binary64}
    (h : (exp10Quick f).cond.evalP pool (.cons x .nil) = true)
    (hy : y = (exp10Quick f).val.evalP pool (.cons x .nil)) :
    Fin64 x ∧ (val x * Real.log 10 < 1024 * Real.log 2 → Fin64 y ∧
        val y = FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt ((10 : ℝ) ^ val x)) ∧
      (1024 * Real.log 2 ≤ val x * Real.log 10 → y = inf64) ∧
      (val x * Real.log 10 ≤ -1075 * Real.log 2 → y = zero64) := by
  have hB : wordAbs wQB10 = 324 := by unfold wordAbs wQB10; norm_num
  have hS : wordAbs wQS10 = 1 / 2 ^ 56 := by unfold wordAbs wQS10; norm_num
  have hSt : wordAbs wQS10 ≤ 1 / 2 ^ 54 := by rw [hS]; norm_num
  obtain ⟨r1, r2⟩ := log2_10_mem
  obtain ⟨hx, h⟩ := quickVal64_spec f (S := wQS10) (B := wQB10) (by decide) (by decide) (by decide) hSt h
  change y = (quickVal64 f wQS10).evalP pool (.cons x .nil) at hy
  rw [← hy, hB, hS] at h
  refine ⟨hx, ?_⟩
  rw [le_mul_log10_iff, mul_log10_le_iff]
  have hlt : val x * Real.log 10 < 1024 * Real.log 2 ↔ val x * (Real.log 10 / Real.log 2) < 1024 := by
    rw [← not_le, ← not_le, le_mul_log10_iff]
  rw [hlt]
  -- the tiny `x` are below `2^-56`, the far ones from `324` up
  have hr0 : 0 < Real.log 10 / Real.log 2 := by linarith only [r1]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hL : |val x * Real.log 10| < 1 / 2 ^ 54 := by
      have h4 : Real.log 10 ≤ 3 := by
        have := ln10_mem.2; unfold ln10Hi at this; push_cast at this; norm_num at this ⊢; linarith only [this]
      rw [abs_mul, abs_of_pos log10_pos]
      nlinarith only [h1, h4, abs_nonneg (val x), log10_pos]
    have hv := abs_lt.1 h1
    have hb : |val x * (Real.log 10 / Real.log 2)| < 1 := by
      rw [abs_mul, abs_of_pos hr0]
      have hq : (1 / 2 ^ 54 : ℝ) ≤ 1 / 4 := by norm_num
      nlinarith only [h1, r2, hr0, abs_nonneg (val x), hq]
    have hb' := abs_lt.1 hb
    refine ⟨fun _ => ⟨h2, ?_⟩, fun hc => ?_, fun hc => ?_⟩
    · rw [h3, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), mul_comm (Real.log 10)]
      exact (tinyCR_exp hL).2 ▸ wOne64_spec.2.symm
    · linarith only [hb'.2, hc]
    · linarith only [hb'.1, hc]
  · have hb : 1075 < val x * (Real.log 10 / Real.log 2) := by
      have := mul_le_mul h1 r1.le (by norm_num) (le_trans (by norm_num) h1)
      norm_num at this ⊢; linarith only [this]
    refine ⟨fun hc => ?_, fun _ => h2, fun hc => ?_⟩
    · linarith only [hb, hc]
    · linarith only [hb, hc]
  · have hb : val x * (Real.log 10 / Real.log 2) < -1075 := by
      have := mul_le_mul (le_neg.2 h1) r1.le (by norm_num) (le_trans (by norm_num) (le_neg.2 h1))
      rw [neg_mul] at this
      norm_num at this ⊢; linarith only [this]
    have hr : FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt ((10 : ℝ) ^ val x) = 0 := by
      rw [exp10_eq_two_rpow]
      exact roundAt_two_rpow_m1075 hb.le
    refine ⟨fun _ => ?_, fun hc => ?_, fun _ => h2⟩
    · rw [h2, hr]; exact zero64_spec
    · linarith only [hb, hc]

/-- **A program of `exp10` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem exp10Quick_sound {f g : Fn1D} {fm : Bool} (hq : f.QuickOr g (exp10Quick fm)) :
    ∀ {a : Acc}, Acc.cr.le a → exp10.promise f a → exp10.promise g a := by
  have key : ∀ x : Binary64, g.run x = f.run x ∨
      Fin64 x ∧ (val x * Real.log 10 < 1024 * Real.log 2 → Fin64 (g.run x) ∧ val (g.run x) =
        FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt ((10 : ℝ) ^ val x)) ∧
        (1024 * Real.log 2 ≤ val x * Real.log 10 → g.run x = inf64) ∧
        (val x * Real.log 10 ≤ -1075 * Real.log 2 → g.run x = zero64) := by
    intro x
    have h := hq .nearest x
    rw [Fn1D.runM_nearest, Fn1D.runM_nearest, Exp.evalM_nearest, Exp.evalM_nearest] at h
    exact h.imp id fun ⟨hc, e⟩ => exp10Quick_at fm hc e
  have ends : Exp10SpecEnds64 f.run → Exp10SpecEnds64 g.run := by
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

end Mathri.Exp10
