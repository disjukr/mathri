/-
The trivial results of `expf`: for `|x| < 2^-26` it is `rnd(1 + x)`, and from `|x| = 104` up it overflows or
underflows. The three are one rounding of a number that selects choose, so that a program's slow path has no
branch that inputs of every magnitude make unpredictable (`Mathri.IR.Exp.quick`). In every rounding mode the
result is the correctly rounded one, whatever the program around it promises.
-/
module

public import Mathri.F32.Quick
public import Mathri.Exp.Promise
public import Mathri.Exp.F32.CR.Spec
public import Mathri.Exp2.F32.CR.Fn
import Mathri.Exp.F32.CR.Tiny
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)

/-- `rnd` of `1 + x`, `2^200 + 0` or `2^-200 + 0`: selects choose the two terms, never the sum. -/
def quickVal : Exp [.f32] .f32 :=
  .rnd (.add64 (.ite (F32.smallE wCPNear) (.f64 wOne64) (.ite F32.posE (.f64 wCPBig) (.f64 wCPTiny)))
    (.ite (F32.smallE wCPNear) (.ext (v# 0)) (.f64 0)))

private theorem big_add (m : Mode) : add64M m (f64w wCPBig) (f64w 0) = f64w wCPBig := by
  cases m <;> float_decide [add64M, f64w, wCPBig]

private theorem tiny_add (m : Mode) : add64M m (f64w wCPTiny) (f64w 0) = f64w wCPTiny := by
  cases m <;> float_decide [add64M, f64w, wCPTiny]

/-- The trivial results of `expf`: `|x| < 2^-26`, and `104 ≤ |x| < ∞`. -/
def expfQuick : Quick [.f32] .f32 := ⟨F32.quickCond wCPNear 0x42d00000, quickVal⟩

/-- **The trivial results are correctly rounded** in every rounding mode. -/
theorem expfQuick_isRound (m : Mode) {pool : ℕ → Binary32} {x : Binary32}
    (h : expfQuick.cond.evalM m pool (.cons x .nil) = true) :
    F32.Fin32 x ∧ F32.IsRound m (Real.exp (F32.val x)) (expfQuick.val.evalM m pool (.cons x .nil)) := by
  obtain ⟨hx, h⟩ := F32.quickCond_spec (S := wCPNear) (B := 0x42d00000) (by decide) (by decide) (by decide) h
  have hsm := F32.smallE_iff m pool x (S := wCPNear) (by decide)
  have hpos := F32.posE_iff m pool x
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : expfQuick.val.evalM m pool (.cons x .nil) = rndM m (add64M m (f64w wOne64) (extM m x)) :=
      congrArg (rndM m) (congrArg₂ (add64M m) (ite_eq_left (hsm.2 h1)) (ite_eq_left (hsm.2 h1)))
    rw [e]
    exact efCP_tiny m hx (h2.trans_eq (by unfold F32.wordAbs32 wCPNear; norm_num))
  · have hB : F32.wordAbs32 0x42d00000 = 104 := by unfold F32.wordAbs32; norm_num
    rw [hB] at h2
    have hn : ¬ (F32.smallE wCPNear).evalM m pool (.cons x .nil) = true := fun h => by
      have := hsm.1 h
      have : wCPNear < 0x42d00000 := by decide
      omega
    have hsgn := F32.val_word_sign x hx
    have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · have e : expfQuick.val.evalM m pool (.cons x .nil) = rndM m (f64w wCPBig) :=
        congrArg (rndM m) ((congrArg₂ (add64M m) ((ite_eq_right hn).trans (ite_eq_left (hpos.2 hs)))
          (ite_eq_right hn)).trans (big_add m))
      rw [abs_of_nonneg (hsgn.1 hs)] at h2
      rw [e]
      refine e2CP_big m ?_
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e, Mathri.Real.exp_eq_two_rpow]
      refine Mathri.Real.two_rpow_le ?_
      rw [le_div_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [h2, hl]
    · have e : expfQuick.val.evalM m pool (.cons x .nil) = rndM m (f64w wCPTiny) :=
        congrArg (rndM m) ((congrArg₂ (add64M m) ((ite_eq_right hn).trans (ite_eq_right (mt hpos.1 hs)))
          (ite_eq_right hn)).trans (tiny_add m))
      rw [abs_of_nonpos (hsgn.2.1 (not_lt.1 hs))] at h2
      rw [e]
      refine e2CP_under m (Real.exp_pos _) ?_
      rw [← Mathri.Real.two_rpow_int, Mathri.Real.exp_eq_two_rpow]
      refine Mathri.Real.two_rpow_lt ?_
      rw [div_lt_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [h2, hl]

/-- `x < 128·log 2` for a binary32 is `x/log 2 ≤ 128 - 2^-17`. -/
private theorem lt128 {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < 128 * Real.log 2) :
    F32.val x / Real.log 2 ≤ 128 - 1 / 2 ^ 17 := by
  refine ef_hi hx ?_
  rw [wHiE_spec.2]
  have := log2_hi
  have : 128 * (Mathri.Real.ln2Hi : ℝ) ≤ 11629080 / 2 ^ 17 := by unfold Mathri.Real.ln2Hi; norm_num
  linarith

/-- What the family asks of one result that rounds `e^x` to nearest. -/
theorem expfCR_at {x y : Binary32} (hx : F32.Fin32 x)
    (hr : F32.IsRound .nearest (Real.exp (F32.val x)) y) :
    (F32.val x < 128 * Real.log 2 → F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt (Real.exp (F32.val x))) ∧
      (128 * Real.log 2 ≤ F32.val x → y = inf32) ∧ (F32.val x ≤ -150 * Real.log 2 → y = zero32) := by
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun hlt => ?_, fun hge => ?_, fun hle => ?_⟩
  · have hB := Mathri.Real.exp_eq_two_rpow (F32.val x)
    have hv := e2_range (y := Real.exp (F32.val x)) (lt128 hx hlt)
      (by rw [hB]; simpa using (Mathri.Real.two_rpow_pos (F32.val x / Real.log 2)).le)
    rw [abs_of_pos (Real.exp_pos _)] at hv
    have h1 : Model.roundAt F32.fmt (Real.exp (F32.val x)) .nearest ≤ F32.maxR :=
      hM ▸ Model.roundAt_mono F32.fmt hv _
    have h0 : 0 ≤ Model.roundAt F32.fmt (Real.exp (F32.val x)) .nearest :=
      hz ▸ Model.roundAt_mono F32.fmt (Real.exp_pos _).le _
    unfold F32.IsRound at hr
    rw [ite_eq_left (by rw [abs_of_nonneg h0]; exact h1)] at hr
    exact ⟨hr.1, hr.2.1⟩
  · have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
      Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
    have hv : (2 : ℝ) ^ 128 ≤ Real.exp (F32.val x) := by
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e, Mathri.Real.exp_eq_two_rpow]
      refine Mathri.Real.two_rpow_le ?_
      rw [le_div_iff₀ Mathri.Real.log2_pos]; push_cast; exact hge
    have hr' : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt (Real.exp (F32.val x)) .nearest :=
      hg ▸ Model.roundAt_mono F32.fmt hv _
    unfold F32.IsRound at hr
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; linarith only [hr', hmax]),
      ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
    exact hr
  · unfold F32.IsRound at hr
    rw [roundAt_exp_tiny hle] at hr
    rw [ite_eq_left (by rw [abs_zero, F32.maxR, F32.posMax_eq]; positivity)] at hr
    obtain ⟨hf, hv0, hs⟩ := hr
    have hs' : F32.signBit y = false := by
      have := (hs rfl).not.2 (not_lt.2 (Real.exp_pos _).le)
      simpa using this
    have hw := F32.word_zero hf (hv0.trans (by rfl))
    unfold F32.signBit at hs'
    simp only [decide_eq_false_iff_not, not_le] at hs'
    have hb : ExecFloat.Binary.toNatBits y = 0 := by omega
    rw [← ExecFloat.Binary.ofNatBits_toNatBits y, hb]; rfl

/-- **A program of `expf` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem expfQuick_sound {f g : Fn1} (hq : f.QuickOr g expfQuick) :
    ∀ {a : Acc}, Acc.cr.le a → expf.promise f a → expf.promise g a := by
  have key : ∀ x : Binary32, g.run x = f.run x ∨
      F32.Fin32 x ∧ F32.IsRound .nearest (Real.exp (F32.val x)) (g.run x) := by
    intro x
    have h := hq .nearest x
    rw [Fn1.runM_nearest, Fn1.runM_nearest] at h
    refine h.imp id fun ⟨hc, e⟩ => ?_
    rw [e]
    exact expfQuick_isRound .nearest hc
  have ends : ExpSpecEnds32 f.run → ExpSpecEnds32 g.run := by
    intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases key x with e | ⟨-, h⟩
      · rw [e]; exact h1 x hx hv
      · exact (expfCR_at hx h).2.1 hv
    · rcases key x with e | ⟨-, h⟩
      · rw [e]; exact h2 x hx hv
      · exact (expfCR_at hx h).2.2 hv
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
    · exact (expfCR_at hx hr).1 hv
  | p n =>
    refine ⟨fun x hx hv => ?_, ends h.2⟩
    rcases key x with e | ⟨-, hr⟩
    · rw [e]; exact h.1 x hx hv
    · exact F32.close_of_rn ((expfCR_at hx hr).1 hv) ha

/-- A program correctly rounded in the mode `m` stays so. -/
theorem expfQuick_RM {f g : Fn1} (hq : f.QuickOr g expfQuick) {m : Mode} (h : ExpSpec32RM m (f.runM m)) :
    ExpSpec32RM m (g.runM m) := by
  have key : ∀ x : Binary32, g.runM m x = f.runM m x ∨
      F32.Fin32 x ∧ F32.IsRound m (Real.exp (F32.val x)) (g.runM m x) := by
    intro x
    refine (hq m x).imp id fun ⟨hc, e⟩ => ?_
    rw [e]
    exact expfQuick_isRound m hc
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact (key x).elim (fun e => e ▸ h.1 x hx) (·.2)
  · exact (key x).elim (fun e => e ▸ h.2.1 x hx) fun h => absurd h.1 (F32.nan_not_fin hx)
  · exact (key inf32).elim (·.trans h.2.2.1) fun h => absurd h.1 (by decide)
  · exact (key ninf32).elim (·.trans h.2.2.2) fun h => absurd h.1 (by decide)

end Mathri.Exp
