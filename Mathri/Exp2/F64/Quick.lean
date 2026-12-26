/-
The trivial results of the binary64 `exp2`, `exp` and `exp10`: for a tiny `x` the result is `1`, and from a
word `B` of `|x|` up it overflows or underflows. The three are one operation on operands that selects choose,
so that a program's slow path has no branch that inputs of every magnitude make unpredictable
(`Mathri.IR.Exp.quick`). The value is `fma(x, 1, 1)`, `2^600·2^600` or `2^-600·2^-600`; without FMA,
`(x + 1)·1`, `(2^600 + 0)·2^600` or `(2^-600 + 0)·2^-600`. Here are the value, what it is on the inputs of
`Mathri.F64.quickCond` in round-to-nearest, where these programs run their bodies, and `exp2` itself.
-/
module

public import Mathri.F64.Quick
public import Mathri.Exp2.Promise
public import Mathri.Exp2.F64.Rest
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of `2^600` and `2^-600`: their squares overflow and underflow. -/
def wQBig : ℕ := 0x6570000000000000
def wQTiny : ℕ := 0x1a70000000000000

/-- `2^600` for a nonnegative `x`, `2^-600` for a negative one. -/
def quickFar : Exp [.f64] .f64 := .ite F64.posE (.f64 wQBig) (.f64 wQTiny)

/-- `smallE` under the binding of the far power. -/
def quickSmall (S : ℕ) : Exp [.f64, .f64] .bool := (F64.smallE S).rename fun v => .succ v

/-- The value of a trivial result: `x` or the far power `t`, by the size of `|x|` against the word `S`; with
FMA (`f`) or without. Selects choose the operands, never the result. -/
def quickVal64 (f : Bool) (S : ℕ) : Exp [.f64] .f64 :=
  .let_ "t" quickFar
    (match f with
    | true => .fma64 (.ite (quickSmall S) (v# 1) (v# 0)) (.ite (quickSmall S) (.f64 wOne64) (v# 0))
        (.ite (quickSmall S) (.f64 wOne64) (.f64 0))
    | false => .mul64 (.add64 (.ite (quickSmall S) (v# 1) (v# 0)) (.ite (quickSmall S) (.f64 wOne64) (.f64 0)))
        (.ite (quickSmall S) (.f64 wOne64) (v# 0)))

/-- The value from the two tests. -/
private theorem quickVal64_eval (f : Bool) (S : ℕ) (pool : ℕ → Binary32) (x : Binary64) {s p : Bool}
    (hs : (F64.smallE S).evalP pool (.cons x .nil) = s) (hp : F64.posE.evalP pool (.cons x .nil) = p) :
    (quickVal64 f S).evalP pool (.cons x .nil) =
      (let t := if p = true then d64 wQBig else d64 wQTiny
       let a := if s = true then x else t
       let b := if s = true then d64 wOne64 else t
       let c := if s = true then d64 wOne64 else d64 0
       match f with
       | true => ExecFloat.Binary.fma a b c
       | false => (a + c) * b) := by
  subst hs hp; cases f <;> rfl

private theorem big_fma : ExecFloat.Binary.fma (d64 wQBig) (d64 wQBig) (d64 0) = inf64 := by decide +kernel
private theorem tiny_fma : ExecFloat.Binary.fma (d64 wQTiny) (d64 wQTiny) (d64 0) = zero64 := by
  decide +kernel
private theorem big_mul : (d64 wQBig + d64 0) * d64 wQBig = inf64 := by decide +kernel
private theorem tiny_mul : (d64 wQTiny + d64 0) * d64 wQTiny = zero64 := by decide +kernel

/-- `1`, from a tiny `v`. -/
private theorem small_fma {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 54) :
    Fin64 (ExecFloat.Binary.fma x (d64 wOne64) (d64 wOne64)) ∧
      val (ExecFloat.Binary.fma x (d64 wOne64) (d64 wOne64)) = 1 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hb := abs_lt.1 h
  have hr : |val x * val (d64 wOne64) + val (d64 wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, mul_one, abs_le]
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hq : (1 / 2 ^ 54 : ℝ) ≤ 1 / 2 := by norm_num
    generalize (2 : ℝ) ^ (1023 : ℤ) = M at this ⊢
    constructor <;> linarith only [hb.1, hb.2, this, hq]
  have hf := fma_fin hx f1 f1 hr
  refine ⟨hf, ?_⟩
  rw [fma_val hf, v1, mul_one]
  exact round_one (by norm_num at hb ⊢; linarith only [hb.1]) (by norm_num at hb ⊢; linarith only [hb.2])

private theorem small_mul {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 54) :
    Fin64 ((x + d64 wOne64) * d64 wOne64) ∧ val ((x + d64 wOne64) * d64 wOne64) = 1 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hb := abs_lt.1 h
  have h2 : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr : |val x + val (d64 wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_le]
    have hq : (1 / 2 ^ 54 : ℝ) ≤ 1 / 2 := by norm_num
    generalize (2 : ℝ) ^ (1023 : ℤ) = M at h2 ⊢
    constructor <;> linarith only [hb.1, hb.2, h2, hq]
  have hs := add_fin hx f1 hr
  have vs : val (x + d64 wOne64) = 1 := by
    rw [add_val hs, v1]
    exact round_one (by norm_num at hb ⊢; linarith only [hb.1]) (by norm_num at hb ⊢; linarith only [hb.2])
  have hp : |val (x + d64 wOne64) * val (d64 wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vs, v1, mul_one, abs_one]; exact le_trans one_le_two h2
  have hm := mul_fin hs f1 hp
  refine ⟨hm, ?_⟩
  rw [mul_val hm, vs, v1, mul_one]
  exact round_one (by norm_num) (by norm_num)

/-- **What the value is** on the inputs of `quickCond S B`, with `S` at most that of `2^-54`: `1` for a
tiny `x`, `+∞` or `+0` from `B` up in magnitude. -/
theorem quickVal64_spec (f : Bool) {S B : ℕ} (hS : 2 ^ 52 ≤ S) (hSB : S < B) (hB : B < 0x7ff0000000000000)
    (hSt : wordAbs S ≤ 1 / 2 ^ 54) {pool : ℕ → Binary32} {x : Binary64}
    (h : (F64.quickCond S B).evalP pool (.cons x .nil) = true) :
    Fin64 x ∧
      ((|val x| < wordAbs S ∧ Fin64 ((quickVal64 f S).evalP pool (.cons x .nil)) ∧
          val ((quickVal64 f S).evalP pool (.cons x .nil)) = 1) ∨
        (wordAbs B ≤ val x ∧ (quickVal64 f S).evalP pool (.cons x .nil) = inf64) ∨
        (val x ≤ -wordAbs B ∧ (quickVal64 f S).evalP pool (.cons x .nil) = zero64)) := by
  rw [← Exp.evalM_nearest] at h
  obtain ⟨hx, h⟩ := F64.quickCond_spec hS hSB hB h
  have hS' : S < 2 ^ 63 := lt_trans hSB (lt_trans hB (by norm_num))
  have hsm := F64.smallE_iff .nearest pool x hS'
  have hpos := F64.posE_iff .nearest pool x
  rw [Exp.evalM_nearest] at hsm hpos
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv : |val x| < 1 / 2 ^ 54 := h2.trans_le hSt
    have hs := hsm.2 h1
    refine .inl ⟨h2, ?_⟩
    rw [quickVal64_eval f S pool x hs rfl]
    cases f
    · exact small_mul hx hv
    · exact small_fma hx hv
  · have hs : (F64.smallE S).evalP pool (.cons x .nil) = false := by
      rw [← Bool.not_eq_true]
      intro h
      have := hsm.1 h
      omega
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans hS (le_trans hSB.le h1)
    have hsgn := sign_word hx h0
    have hw := toNatBits_lt64 x
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hp' := hpos.2 hp
      rw [abs_of_pos (hsgn.1 hp)] at h2
      refine .inr (.inl ⟨h2, ?_⟩)
      rw [quickVal64_eval f S pool x hs hp']
      cases f
      · exact big_mul
      · exact big_fma
    · have hp' : F64.posE.evalP pool (.cons x .nil) = false := by
        rw [← Bool.not_eq_true]; exact mt hpos.1 hp
      rw [abs_of_neg (hsgn.2 (by omega))] at h2
      refine .inr (.inr ⟨by linarith only [h2], ?_⟩)
      rw [quickVal64_eval f S pool x hs hp']
      cases f
      · exact tiny_mul
      · exact tiny_fma

/-! ## `exp2` -/

/-- The word of `2^-54`, and that of `1075`: from it up, `2^x` overflows or underflows. -/
def wQS2 : ℕ := 0x3c90000000000000
def wQB2 : ℕ := 0x4090cc0000000000

/-- The trivial results of `exp2`, with FMA and without. -/
def exp2Quick (f : Bool) : Quick [.f64] .f64 := ⟨F64.quickCond wQS2 wQB2, quickVal64 f wQS2⟩

/-- **The trivial results keep the promise of `exp2`** at every `x` they take, correctly rounded. -/
theorem exp2Quick_at (f : Bool) {pool : ℕ → Binary32} {x y : Binary64}
    (h : (exp2Quick f).cond.evalP pool (.cons x .nil) = true)
    (hy : y = (exp2Quick f).val.evalP pool (.cons x .nil)) :
    Fin64 x ∧ (val x < 1024 → Fin64 y ∧ val y = FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt
        ((2 : ℝ) ^ val x)) ∧ (1024 ≤ val x → y = inf64) ∧ (val x ≤ -1075 → y = zero64) := by
  have hB : wordAbs wQB2 = 1075 := by unfold wordAbs wQB2; norm_num
  have hS : wordAbs wQS2 = 1 / 2 ^ 54 := by unfold wordAbs wQS2; norm_num
  obtain ⟨hx, h⟩ := quickVal64_spec f (S := wQS2) (B := wQB2) (by decide) (by decide) (by decide) hS.le h
  change y = (quickVal64 f wQS2).evalP pool (.cons x .nil) at hy
  rw [← hy, hB, hS] at h
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv := abs_lt.1 h1
    refine ⟨fun _ => ⟨h2, ?_⟩, fun hc => ?_, fun hc => ?_⟩
    · rw [h3, Mathri.Real.two_rpow_eq]
      have hL : |val x * Real.log 2| < 1 / 2 ^ 54 := by
        have l1 := Real.log_two_gt_d9
        have l2 := Real.log_two_lt_d9
        rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
        nlinarith only [h1, l1, l2, abs_nonneg (val x)]
      exact (tinyCR_exp hL).2 ▸ wOne64_spec.2.symm
    · norm_num at hv; linarith only [hv.2, hc]
    · norm_num at hv; linarith only [hv.1, hc]
  · refine ⟨fun hc => ?_, fun _ => h2, fun hc => ?_⟩
    · linarith only [h1, hc]
    · linarith only [h1, hc]
  · have hr : FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt ((2 : ℝ) ^ val x) = 0 :=
      roundAt_two_rpow_m1075 (by linarith only [h1])
    refine ⟨fun _ => ?_, fun hc => ?_, fun _ => h2⟩
    · rw [h2, hr]; exact zero64_spec
    · linarith only [h1, hc]

/-- **A program of `exp2` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem exp2Quick_sound {f g : Fn1D} {fm : Bool} (hq : f.QuickOr g (exp2Quick fm)) :
    ∀ {a : Acc}, Acc.cr.le a → exp2.promise f a → exp2.promise g a := by
  have key : ∀ x : Binary64, g.run x = f.run x ∨
      Fin64 x ∧ (val x < 1024 → Fin64 (g.run x) ∧ val (g.run x) =
        FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt ((2 : ℝ) ^ val x)) ∧
        (1024 ≤ val x → g.run x = inf64) ∧ (val x ≤ -1075 → g.run x = zero64) := by
    intro x
    have h := hq .nearest x
    rw [Fn1D.runM_nearest, Fn1D.runM_nearest, Exp.evalM_nearest, Exp.evalM_nearest] at h
    exact h.imp id fun ⟨hc, e⟩ => exp2Quick_at fm hc e
  have ends : Exp2SpecEnds64 f.run → Exp2SpecEnds64 g.run := by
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

end Mathri.Exp2
