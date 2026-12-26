/-
The trivial results of the binary64 `expm1`, by one addition on operands that selects choose, so that a
program's slow path has no branch that inputs of every magnitude make unpredictable (`Mathri.IR.Exp.quick`),
in round-to-nearest, where these programs run:

* `|x| < 2^-55`: `x + (-0)`, which is `x`;
* `x ≤ -38`: `-1 + 2^-60`, which rounds to `-1`;
* `x ≥ 710`: `MAX + MAX = +∞`.

The underflow flag is raised on `x` (`Flag.underflow`), as the slow paths do.
-/
module

public import Mathri.F64.Quick
public import Mathri.F64.Mode
public import Mathri.Expm1.Promise
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Exp2.F64.Rest
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Expm1

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of `2^-55`, `38`, `710`, the largest finite value, `-1`, `-0` and `2^-60`. -/
def wTinyT : Nat := 0x3c80000000000000
def wNegT : Nat := 0x4043000000000000
def wPosT : Nat := 0x4086300000000000
def wMaxT : Nat := 0x7fefffffffffffff
def wNOneT : Nat := 0xbff0000000000000
def wNZeroT : Nat := 0x8000000000000000
def wEpsT : Nat := 0x3c30000000000000

/-- `x` is finite, `|x| < 2^-55` or `38 ≤ |x|`, and `x` is not in `[38, 710)`. -/
def expm1Cond : Exp [.f64] .bool :=
  .ult (.or
      (.ite (.ult (.isub (.bits64 (v# 0)) (.word (.ofNat 64 wNegT))) (.word (.ofNat 64 (wPosT - wNegT))))
        (.word 1#32) (.word 0#32))
      (.or (.ite (.ult (.isub F64.axE (.word (.ofNat 64 wTinyT))) (.word (.ofNat 64 (wNegT - wTinyT))))
          (.word 1#32) (.word 0#32))
        (.ite (.ult F64.axE (.word 0x7ff0000000000000#64)) (.word 0#32) (.word 1#32))))
    (.word 1#32)

/-- `x + (-0)` for a small `x`, `-1 + 2^-60` or `MAX + MAX` for a large one. -/
def expm1Val : Exp [.f64] .f64 :=
  .flag .underflow (v# 0) <|
    .add64 (.ite (F64.smallE wTinyT) (v# 0) (.ite F64.posE (.f64 wMaxT) (.f64 wNOneT)))
      (.ite (F64.smallE wTinyT) (.f64 wNZeroT) (.ite F64.posE (.f64 wMaxT) (.f64 wEpsT)))

/-- The trivial results of `expm1`. -/
def expm1Quick : Quick [.f64] .f64 := ⟨expm1Cond, expm1Val⟩

private theorem or_words (a b c : Bool) :
    (BitVec.toNat ((if a = true then 1#32 else 0#32) ||| ((if b = true then 1#32 else 0#32) |||
      (if c = true then 0#32 else 1#32))) < (1#32).toNat) ↔ a = false ∧ b = false ∧ c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- What `expm1Cond` says of `x`. -/
private theorem cond_spec {pool : ℕ → Binary32} {x : Binary64}
    (h : expm1Cond.evalM .nearest pool (.cons x .nil) = true) :
    Fin64 x ∧ (|val x| < 1 / 2 ^ 55 ∨ (¬ |val x| < 1 / 2 ^ 55) ∧
      ((ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ 710 ≤ val x) ∨
        (¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ val x ≤ -38))) := by
  have ha := F64.axE_toNat .nearest pool x
  have hw := toNatBits_lt64 x
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    word64_toNat x
  have h' := (or_words _ _ _).1 (of_decide_eq_true h)
  obtain ⟨h1, h2, h3⟩ := h'
  have h1 : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 64 wNegT).toNat <
      (BitVec.ofNat 64 (wPosT - wNegT)).toNat := of_decide_eq_false h1
  have h2 : ¬ (F64.axE.evalM .nearest pool (.cons x .nil) - BitVec.ofNat 64 wTinyT).toNat <
      (BitVec.ofNat 64 (wNegT - wTinyT)).toNat := of_decide_eq_false h2
  have h3 : BitVec.toNat (F64.axE.evalM .nearest pool (.cons x .nil)) <
      (0x7ff0000000000000#64).toNat := of_decide_eq_true h3
  have e1 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  rw [BitVec.toNat_sub, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
  rw [ha, e1] at h3
  unfold wNegT wPosT at h1
  unfold wTinyT wNegT at h2
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hx, ?_⟩
  have wt : wordAbs wTinyT = 1 / 2 ^ 55 := by unfold wordAbs wTinyT; norm_num
  have wn : wordAbs wNegT = 38 := by unfold wordAbs wNegT; norm_num
  have wp : wordAbs wPosT = 710 := by unfold wordAbs wPosT; norm_num
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyT
  · exact .inl (((word_cmp hx (c := wTinyT) (by decide)).1 hs).trans_eq wt)
  · unfold wTinyT at hs
    have hn : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wNegT := by unfold wNegT; omega
    have h38 := F64.word_ge hx (c := wNegT) (by decide) hn
    rw [wn] at h38
    refine .inr ⟨fun hc => ?_, ?_⟩
    · have : (1 : ℝ) / 2 ^ 55 ≤ 1 := by norm_num
      linarith only [hc, h38, this]
    have hsgn := F64.val_word_sign x hx
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hp7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wPosT := by
        unfold wPosT; unfold wNegT at hn; omega
      have h710 := F64.word_ge hx (c := wPosT) (by decide) hp7
      rw [wp, abs_of_nonneg (hsgn.1 hp)] at h710
      exact .inl ⟨hp, h710⟩
    · rw [abs_of_nonpos (hsgn.2.1 (not_lt.1 hp))] at h38
      exact .inr ⟨hp, by linarith only [h38]⟩

private abbrev valN (pool : ℕ → Binary32) (x : Binary64) : Binary64 :=
  expm1Quick.val.evalM .nearest pool (.cons x .nil)

private theorem max_max : d64 wMaxT + d64 wMaxT = inf64 := by
  float_decide [d64, wMaxT, inf64]

private theorem neg_eps : d64 wNOneT + d64 wEpsT = mone64 := by
  float_decide [d64, wNOneT, wEpsT, mone64]

private theorem val_nzero : Fin64 (d64 wNZeroT) ∧ val (d64 wNZeroT) = 0 := by
  have := of_decodes (w := wNZeroT) (q := 0) (by decide +kernel)
  exact_mod_cast this

private theorem val_mone : Fin64 mone64 ∧ val mone64 = -1 := by
  have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact_mod_cast this

private theorem expm1Quick_val {pool : ℕ → Binary32} {x : Binary64}
    (h : expm1Quick.cond.evalM .nearest pool (.cons x .nil) = true) :
    Fin64 x ∧ (|val x| < 1 / 2 ^ 55 ∧ valN pool x = x + d64 wNZeroT ∨
      710 ≤ val x ∧ valN pool x = inf64 ∨ val x ≤ -38 ∧ valN pool x = mone64) := by
  obtain ⟨hx, h⟩ := cond_spec h
  have hsm := F64.smallE_iff .nearest pool x (S := wTinyT) (by decide)
  have hpos := F64.posE_iff .nearest pool x
  have wt : wordAbs wTinyT = 1 / 2 ^ 55 := by unfold wordAbs wTinyT; norm_num
  have iff : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyT ↔ |val x| < 1 / 2 ^ 55 := by
    obtain ⟨c1, c2, c3⟩ := word_cmp hx (c := wTinyT) (by decide)
    rw [← wt]
    refine ⟨c1, fun hl => ?_⟩
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) wTinyT with h | h | h
    · exact h
    · exact absurd (c2 h) hl.ne
    · exact absurd (c3 h) (not_lt.2 hl.le)
  refine ⟨hx, ?_⟩
  rcases h with a | ⟨a, h⟩
  · refine .inl ⟨a, ?_⟩
    have hc := hsm.2 (iff.2 a)
    exact congrArg₂ (add64M .nearest) (ite_eq_left hc) (ite_eq_left hc)
  · have hn : ¬ (F64.smallE wTinyT).evalM .nearest pool (.cons x .nil) = true :=
      fun h => a (iff.1 (hsm.1 h))
    rcases h with ⟨hp, v⟩ | ⟨hp, v⟩
    · refine .inr (.inl ⟨v, ?_⟩)
      exact (congrArg₂ (add64M .nearest) ((ite_eq_right hn).trans (ite_eq_left (hpos.2 hp)))
        ((ite_eq_right hn).trans (ite_eq_left (hpos.2 hp)))).trans max_max
    · refine .inr (.inr ⟨v, ?_⟩)
      exact (congrArg₂ (add64M .nearest) ((ite_eq_right hn).trans (ite_eq_right (mt hpos.1 hp)))
        ((ite_eq_right hn).trans (ite_eq_right (mt hpos.1 hp)))).trans neg_eps

private theorem rn_expm1_tiny {x : ℝ} (hg : OnGrid x) (h : |x| < 1 / 2 ^ 55) :
    Model.roundAt fmt (Real.exp x - 1) = x := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, Real.exp_zero, sub_self, roundAt_of_onGrid onGrid_zero]
  refine Mathri.Atan.fk_rn_tiny hg h0 ?_
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := x) (h.le.trans (by norm_num))
  have a0 := abs_nonneg x
  have h2 : x ^ 2 ≤ |x| / 2 ^ 55 := by
    have := mul_le_mul_of_nonneg_left h.le a0
    calc x ^ 2 = |x| * |x| := by rw [← sq_abs]; ring
      _ ≤ |x| * (1 / 2 ^ 55) := this
      _ = |x| / 2 ^ 55 := by ring
  have h3 : |x| / 2 ^ 55 ≤ 3 / 4 * (|x| / 2 ^ 54) := by
    have e : |x| / 2 ^ 55 = 1 / 2 * (|x| / 2 ^ 54) := by ring
    have : (0 : ℝ) ≤ |x| / 2 ^ 54 := by positivity
    linarith only [e, this]
  exact h1.trans (h2.trans h3)

private theorem rn_expm1_neg {x : ℝ} (h : x ≤ -38) : Model.roundAt fmt (Real.exp x - 1) = -1 := by
  have he : Real.exp x < 1 / 2 ^ 54 := by
    have h1 : (2 : ℝ) ^ 54 < Real.exp 38 := by
      have hl := Real.log_two_lt_d9
      have : Real.exp ((54 : ℕ) * Real.log 2) < Real.exp 38 :=
        Real.exp_lt_exp.2 (by push_cast; linarith only [hl])
      rwa [Real.exp_nat_mul, Real.exp_log two_pos] at this
    have h2 := Real.exp_le_exp.2 h
    rw [Real.exp_neg] at h2
    refine h2.trans_lt ?_
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) h1
  have hp := Real.exp_pos x
  have h1 : Model.roundAt fmt (1 - Real.exp x) = 1 := by
    refine Mathri.Exp2.round_one (by linarith only [he]) ?_
    have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
    linarith only [hp, this]
  have e := Model.roundAt_neg fmt (1 - Real.exp x)
  rw [neg_sub] at e
  rw [e]
  exact congrArg Neg.neg h1

private theorem hi_lt : 1024 * Real.log 2 < 710 := by
  have := Real.log_two_lt_d9; linarith only [this]

/-- The values of `expm1` that `expm1Quick` returns. -/
private theorem cases_val {pool : ℕ → Binary32} {x : Binary64}
    (hc : expm1Quick.cond.evalM .nearest pool (.cons x .nil) = true) :
    (val x < 1024 * Real.log 2 → Fin64 (valN pool x) ∧
        val (valN pool x) = Model.roundAt fmt (Real.exp (val x) - 1)) ∧
      (1024 * Real.log 2 ≤ val x → valN pool x = inf64) ∧
      (val x = 0 → valN pool x = x) := by
  have hl := hi_lt
  have hl0 : (0 : ℝ) < 1024 * Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  obtain ⟨hx, h⟩ := expm1Quick_val hc
  rcases h with ⟨a, v⟩ | ⟨a, v⟩ | ⟨a, v⟩
  · have a' := abs_lt.1 a
    have one : (1 : ℝ) / 2 ^ 55 ≤ 1 := by norm_num
    have f : Fin64 (x + d64 wNZeroT) := by
      have two : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      refine add_fin hx val_nzero.1 (le_trans ?_ two)
      rw [val_nzero.2, add_zero]
      exact a.le.trans one
    have ev : val (x + d64 wNZeroT) = val x := by
      rw [add_val f, val_nzero.2, add_zero, roundAt_of_onGrid (onGrid_val hx)]
    refine ⟨fun _ => ?_, fun hv => ?_, fun h0 => ?_⟩
    · rw [v]
      exact ⟨f, ev.trans (rn_expm1_tiny (onGrid_val hx) a).symm⟩
    · have : (1 : ℝ) < 1024 * Real.log 2 := by
        have := Real.log_two_gt_d9; linarith only [this]
      linarith only [hv, a'.2, one, this]
    · rw [v]
      have h0' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
        by_contra hc
        exact (F64.val_word_sign x hx).2.2.1 hc h0
      have hw := toNatBits_lt64 x
      have e := ExecFloat.Binary.ofNatBits_toNatBits x
      rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega)
        with h | h <;> rw [h] at e <;> rw [← e] <;> float_decide [d64, wNZeroT]
  · refine ⟨fun h => ?_, fun _ => v, fun h0 => ?_⟩
    · linarith only [h, a, hl]
    · linarith only [h0, a]
  · refine ⟨fun _ => ?_, fun h => ?_, fun h0 => ?_⟩
    · rw [v]
      exact ⟨val_mone.1, val_mone.2.trans (rn_expm1_neg a).symm⟩
    · linarith only [h, a, hl0]
    · linarith only [h0, a]

/-- **A program of `expm1` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem expm1Quick_sound {f g : Fn1D} (hq : f.QuickOr g expm1Quick) :
    ∀ {a : Acc}, Acc.cr.le a → expm1.promise f a → expm1.promise g a := by
  have key : ∀ x : Binary64, g.run x = f.run x ∨
      expm1Quick.cond.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ∧
        g.run x = valN (fun w => ExecFloat.Binary.ofNatBits w) x := by
    intro x
    have h := hq .nearest x
    rwa [Fn1D.runM_nearest, Fn1D.runM_nearest] at h
  have nf : ¬ Fin64 inf64 ∧ ¬ Fin64 ninf64 := by decide
  have ends : Expm1Ends64 f.run → Expm1Ends64 g.run := by
    intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun x hx hv => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
    · rcases key x with e | ⟨hc, e⟩
      · rw [e]; exact h1 x hx hv
      · rw [e]; exact (cases_val hc).2.1 hv
    · rcases key x with e | ⟨hc, -⟩
      · rw [e]; exact h2 x hx
      · exact absurd (expm1Quick_val hc).1 (F64.nan_not_fin hx)
    · exact (key inf64).elim (·.trans h3) fun h => absurd (expm1Quick_val h.1).1 nf.1
    · exact (key ninf64).elim (·.trans h4) fun h => absurd (expm1Quick_val h.1).1 nf.2
    · rcases key x with e | ⟨hc, e⟩
      · rw [e]; exact h5 x hx h0
      · rw [e]; exact (cases_val hc).2.2 h0
  intro a ha h
  cases a with
  | cr =>
    refine ⟨fun x hx hl => ?_, ends h.2⟩
    rcases key x with e | ⟨hc, e⟩
    · rw [e]; exact h.1 x hx hl
    · rw [e]; exact (cases_val hc).1 hl
  | p n =>
    refine ⟨fun x hx hl => ?_, ends h.2⟩
    rcases key x with e | ⟨hc, e⟩
    · rw [e]; exact h.1 x hx hl
    · rw [e]; exact F64.close_of_rn ((cases_val hc).1 hl) ha

end Mathri.Expm1
