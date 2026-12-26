/-
The trivial results of `exp2f`: for `|x| < 2^-26` it is `rnd(1 + x)`, and from `|x| = 160` up it overflows or
underflows. The three are one rounding of a number that selects choose, so that a program's slow path has no
branch that inputs of every magnitude make unpredictable (`Mathri.IR.Exp.quick`). In every rounding mode the
result is the correctly rounded one, whatever the program around it promises.
-/
module

public import Mathri.F32.Quick
public import Mathri.Exp2.Promise
public import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.CR.Tiny
import Mathri.Exp2.F32.Spec
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (inf32 ninf32 zero32)

/-- `rnd` of `1 + x`, `2^200 + 0` or `2^-200 + 0`: selects choose the two terms, never the sum. -/
def quickVal : Exp [.f32] .f32 :=
  .rnd (.add64 (.ite (F32.smallE wCPNear) (.f64 wOne64) (.ite F32.posE (.f64 wCPBig) (.f64 wCPTiny)))
    (.ite (F32.smallE wCPNear) (.ext (v# 0)) (.f64 0)))

private theorem big_add (m : Mode) : add64M m (f64w wCPBig) (f64w 0) = f64w wCPBig := by
  cases m <;> float_decide [add64M, f64w, wCPBig]

private theorem tiny_add (m : Mode) : add64M m (f64w wCPTiny) (f64w 0) = f64w wCPTiny := by
  cases m <;> float_decide [add64M, f64w, wCPTiny]

/-- The trivial results of `exp2f`: `|x| < 2^-26`, and `160 ≤ |x| < ∞`. -/
def exp2fQuick : Quick [.f32] .f32 := ⟨F32.quickCond wCPNear 0x43200000, quickVal⟩

/-- **The trivial results are correctly rounded** in every rounding mode. -/
theorem exp2fQuick_isRound (m : Mode) {pool : ℕ → Binary32} {x : Binary32}
    (h : exp2fQuick.cond.evalM m pool (.cons x .nil) = true) :
    F32.Fin32 x ∧ F32.IsRound m ((2 : ℝ) ^ F32.val x) (exp2fQuick.val.evalM m pool (.cons x .nil)) := by
  obtain ⟨hx, h⟩ := F32.quickCond_spec (S := wCPNear) (B := 0x43200000) (by decide) (by decide) (by decide) h
  have hsm := F32.smallE_iff m pool x (S := wCPNear) (by decide)
  have hpos := F32.posE_iff m pool x
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : exp2fQuick.val.evalM m pool (.cons x .nil) = rndM m (add64M m (f64w wOne64) (extM m x)) :=
      congrArg (rndM m) (congrArg₂ (add64M m) (ite_eq_left (hsm.2 h1)) (ite_eq_left (hsm.2 h1)))
    rw [e]
    exact e2CP_tiny m hx (h2.trans_eq (by unfold F32.wordAbs32 wCPNear; norm_num))
  · have hB : F32.wordAbs32 0x43200000 = 160 := by unfold F32.wordAbs32; norm_num
    rw [hB] at h2
    have hn : ¬ (F32.smallE wCPNear).evalM m pool (.cons x .nil) = true := fun h => by
      have := hsm.1 h
      have : wCPNear < 0x43200000 := by decide
      omega
    have hsgn := F32.val_word_sign x hx
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · have e : exp2fQuick.val.evalM m pool (.cons x .nil) = rndM m (f64w wCPBig) :=
        congrArg (rndM m) ((congrArg₂ (add64M m) ((ite_eq_right hn).trans (ite_eq_left (hpos.2 hs)))
          (ite_eq_right hn)).trans (big_add m))
      rw [abs_of_nonneg (hsgn.1 hs)] at h2
      rw [e]
      refine e2CP_big m ?_
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e]
      exact Mathri.Real.two_rpow_le (by push_cast; linarith only [h2])
    · have e : exp2fQuick.val.evalM m pool (.cons x .nil) = rndM m (f64w wCPTiny) :=
        congrArg (rndM m) ((congrArg₂ (add64M m) ((ite_eq_right hn).trans (ite_eq_right (mt hpos.1 hs)))
          (ite_eq_right hn)).trans (tiny_add m))
      rw [abs_of_nonpos (hsgn.2.1 (not_lt.1 hs))] at h2
      rw [e]
      refine e2CP_under m (Mathri.Real.two_rpow_pos _) ?_
      rw [← Mathri.Real.two_rpow_int]
      exact Mathri.Real.two_rpow_lt (by push_cast; linarith only [h2])

/-- **A program of `exp2f` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem exp2fQuick_sound {f g : Fn1} (hq : f.QuickOr g exp2fQuick) :
    ∀ {a : Acc}, Acc.cr.le a → exp2f.promise f a → exp2f.promise g a := by
  have key : ∀ x : Binary32, g.run x = f.run x ∨
      F32.Fin32 x ∧ F32.IsRound .nearest ((2 : ℝ) ^ F32.val x) (g.run x) := by
    intro x
    have h := hq .nearest x
    rw [Fn1.runM_nearest, Fn1.runM_nearest] at h
    refine h.imp id fun ⟨hc, e⟩ => ?_
    rw [e]
    exact exp2fQuick_isRound .nearest hc
  have ends : Exp2SpecEnds32 f.run → Exp2SpecEnds32 g.run := by
    intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases key x with e | ⟨-, h⟩
      · rw [e]; exact h1 x hx hv
      · exact (exp2CR_at hx h).2.1 hv
    · rcases key x with e | ⟨-, h⟩
      · rw [e]; exact h2 x hx hv
      · exact (exp2CR_at hx h).2.2 hv
    · rcases key x with e | ⟨h, -⟩
      · rw [e]; exact h3 x hx
      · exact absurd h (F32.nan_not_fin hx)
    · exact (key inf32).elim (·.trans h4) fun h => absurd h.1 (by decide)
    · exact (key ninf32).elim (·.trans h5) fun h => absurd h.1 (by decide)
  intro a ha h
  cases a with
  | cr =>
    refine ⟨fun x hx hv => ?_, ends h.2⟩
    rcases key x with e | ⟨-, hr⟩
    · rw [e]; exact h.1 x hx hv
    · exact (exp2CR_at hx hr).1 hv
  | p n =>
    refine ⟨fun x hx hv => ?_, ends h.2⟩
    rcases key x with e | ⟨-, hr⟩
    · rw [e]; exact h.1 x hx hv
    · exact F32.close_of_rn ((exp2CR_at hx hr).1 hv) ha

/-- A program correctly rounded in the mode `m` stays so. -/
theorem exp2fQuick_RM {f g : Fn1} (hq : f.QuickOr g exp2fQuick) {m : Mode} (h : Exp2Spec32RM m (f.runM m)) :
    Exp2Spec32RM m (g.runM m) := by
  have key : ∀ x : Binary32, g.runM m x = f.runM m x ∨
      F32.Fin32 x ∧ F32.IsRound m ((2 : ℝ) ^ F32.val x) (g.runM m x) := by
    intro x
    refine (hq m x).imp id fun ⟨hc, e⟩ => ?_
    rw [e]
    exact exp2fQuick_isRound m hc
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact (key x).elim (fun e => e ▸ h.1 x hx) (·.2)
  · exact (key x).elim (fun e => e ▸ h.2.1 x hx) fun h => absurd h.1 (F32.nan_not_fin hx)
  · exact (key inf32).elim (·.trans h.2.2.1) fun h => absurd h.1 (by decide)
  · exact (key ninf32).elim (·.trans h.2.2.2) fun h => absurd h.1 (by decide)

end Mathri.Exp2
