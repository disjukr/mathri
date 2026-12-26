/-
The trivial results of the binary64 `cosh`, `sinh` and `tanh`, each by one operation on operands that selects
choose, so that a program's slow path has no branch that inputs of every magnitude make unpredictable
(`Mathri.IR.Exp.quick`), in round-to-nearest, where these programs run:

* `cosh x`: `1 + x` for `|x| < 2^-54` (it rounds to `1`), and `MAX + MAX = +∞` from `|x| = 711` up;
* `sinh x`: `x · 1` for `|x| < 2^-26`, and `±MAX · MAX = ±∞` from `|x| = 711` up;
* `tanh x`: `x` itself for `|x| < 2^-27`, and `±1` from `|x| = 20` up.

`sinh` and `tanh` also raise the underflow flag on `x` (`Flag.underflow`), as their slow paths do.
-/
module

public import Mathri.F64.Quick
public import Mathri.F64.Mode
public import Mathri.Sinh.Promise
public import Mathri.Real.Sinh
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Exp2.F64.Rest
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Interval
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.Tanh
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.SinhSpec

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of `2^-54`, `2^-27`, `2^-26`, `20` and `711`. -/
def wCoshTinyQ : Nat := 0x3c90000000000000
def wTanhTinyQ : Nat := 0x3e40000000000000
def wSinhTinyQ : Nat := 0x3e50000000000000
def wTanhBigQ : Nat := 0x4034000000000000
def wOvfQ : Nat := 0x4086380000000000
/-- The words of the largest finite value and of its negative. -/
def wMaxQ : Nat := 0x7fefffffffffffff
def wNMaxQ : Nat := 0xffefffffffffffff

/-- `1 + x` for a small `x`, `MAX + MAX` for a large one. -/
def coshVal : Exp [.f64] .f64 :=
  .add64 (.ite (F64.smallE wCoshTinyQ) (.f64 wOne64) (.f64 wMaxQ))
    (.ite (F64.smallE wCoshTinyQ) (v# 0) (.f64 wMaxQ))

/-- `x · 1` for a small `x`, `±MAX · MAX` for a large one. -/
def sinhVal : Exp [.f64] .f64 :=
  .flag .underflow (v# 0) <|
    .mul64 (.ite (F64.smallE wSinhTinyQ) (v# 0) (.ite F64.posE (.f64 wMaxQ) (.f64 wNMaxQ)))
      (.ite (F64.smallE wSinhTinyQ) (.f64 wOne64) (.f64 wMaxQ))

/-- `x` for a small `x`, `±1` for a large one. -/
def tanhVal : Exp [.f64] .f64 :=
  .flag .underflow (v# 0) <|
    .ofBits64 (.ite (F64.smallE wTanhTinyQ) (.bits64 (v# 0))
      (.or (.and (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (.word 0x3ff0000000000000#64)))

/-- The trivial results of `cosh`: `|x| < 2^-54`, and `711 ≤ |x| < ∞`. -/
def coshQuick : Quick [.f64] .f64 := ⟨F64.quickCond wCoshTinyQ wOvfQ, coshVal⟩

/-- The trivial results of `sinh`: `|x| < 2^-26`, and `711 ≤ |x| < ∞`. -/
def sinhQuick : Quick [.f64] .f64 := ⟨F64.quickCond wSinhTinyQ wOvfQ, sinhVal⟩

/-- The trivial results of `tanh`: `|x| < 2^-27`, and `20 ≤ |x| < ∞`. -/
def tanhQuick : Quick [.f64] .f64 := ⟨F64.quickCond wTanhTinyQ wTanhBigQ, tanhVal⟩

/-! ## Constants -/

private theorem max_max : d64 wMaxQ + d64 wMaxQ = inf64 := by
  float_decide [d64, wMaxQ, inf64]

private theorem mul_max : d64 wMaxQ * d64 wMaxQ = inf64 := by
  float_decide [d64, wMaxQ, inf64]

private theorem mul_nmax : d64 wNMaxQ * d64 wMaxQ = ninf64 := by
  float_decide [d64, wMaxQ, wNMaxQ, ninf64]

private theorem wa_coshTiny : wordAbs wCoshTinyQ = 1 / 2 ^ 54 := by unfold wordAbs wCoshTinyQ; norm_num
private theorem wa_tanhTiny : wordAbs wTanhTinyQ = 1 / 2 ^ 27 := by unfold wordAbs wTanhTinyQ; norm_num
private theorem wa_sinhTiny : wordAbs wSinhTinyQ = 1 / 2 ^ 26 := by unfold wordAbs wSinhTinyQ; norm_num
private theorem wa_tanhBig : wordAbs wTanhBigQ = 20 := by unfold wordAbs wTanhBigQ; norm_num

/-! ## Real values -/

private theorem rn_cosh_tiny {t : ℝ} (h : |t| < 1 / 2 ^ 54) :
    Model.roundAt fmt (Real.cosh t) = 1 ∧ Model.roundAt fmt (1 + t) = 1 := by
  have h' := abs_lt.1 h
  have h1 : |t| ≤ 1 := h.le.trans (by norm_num)
  have hc0 := Real.one_le_cosh t
  have hc : Real.cosh t - 1 < 1 / 2 ^ 53 := by
    have e1 := Real.abs_exp_sub_one_le h1
    have e2 := Real.abs_exp_sub_one_le (x := -t) (by rwa [abs_neg])
    rw [abs_neg] at e2
    have e1 := abs_le.1 e1
    have e2 := abs_le.1 e2
    have ea := Real.abs_exp_sub_one_sub_id_le h1
    have eb := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg])
    have ea := abs_le.1 ea
    have eb := abs_le.1 eb
    have ht2 : t ^ 2 < 1 / 2 ^ 54 := by nlinarith only [h'.1, h'.2]
    have hn : (-t) ^ 2 = t ^ 2 := by ring
    rw [Real.cosh_eq]
    linarith only [ea.2, eb.2, ht2, hn]
  exact ⟨Mathri.Exp2.round_one (by linarith only [hc0]) hc,
    Mathri.Exp2.round_one (by linarith only [h'.1]) (by
      have : (1 : ℝ) / 2 ^ 54 < 1 / 2 ^ 53 := by norm_num
      linarith only [h'.2, this])⟩

private theorem cosh_big {t : ℝ} (h : wordAbs wOvfQ ≤ |t|) : (2 : ℝ) ^ 1024 ≤ Real.cosh t ∧
    (2 : ℝ) ^ 1024 ≤ Real.sinh |t| := by
  have h711 : (711 : ℝ) ≤ |t| := by
    have e : wordAbs wOvfQ = 711 := by unfold wordAbs wOvfQ; norm_num
    rwa [e] at h
  have he : (2 : ℝ) ^ 1025 + 2 ≤ Real.exp |t| := by
    have hl := Real.log_two_lt_d9
    have h1 : (2 : ℝ) ^ 1025 * (3 / 2) ≤ Real.exp 711 := by
      have e2 : Real.exp 711 = 2 ^ 1025 * Real.exp (711 - (1025 : ℕ) * Real.log 2) := by
        have e : Real.exp ((1025 : ℕ) * Real.log 2) = 2 ^ 1025 := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]
        rw [← e, ← Real.exp_add]; congr 1; ring
      have := Real.add_one_le_exp (711 - (1025 : ℕ) * Real.log 2)
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by push_cast at this ⊢; linarith only [this, hl]) (by positivity)
    have h2 : (4 : ℝ) ≤ 2 ^ 1025 := le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 := Real.exp_le_exp.2 h711
    generalize (2 : ℝ) ^ 1025 = K at h1 h2 ⊢
    linarith only [h1, h2, h3]
  have hm : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
  have hp := Real.exp_pos (-|t|)
  have e : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := pow_succ' 2 1024
  rw [e] at he
  refine ⟨?_, ?_⟩
  · rw [← Real.cosh_abs, Real.cosh_eq]
    generalize (2 : ℝ) ^ 1024 = K at he ⊢
    linarith only [he, hp]
  · rw [Real.sinh_eq]
    generalize (2 : ℝ) ^ 1024 = K at he ⊢
    linarith only [he, hm]

private theorem tanh_big_one {t : ℝ} (h : 20 ≤ t) : Model.roundAt fmt (Real.tanh t) = 1 := by
  have hlt : Real.tanh t < 1 := Real.tanh_lt_one t
  have he : (2 : ℝ) ^ 56 ≤ Real.exp t ^ 2 := by
    have h1 : (2 : ℝ) ^ 28 ≤ Real.exp 20 := by
      have hl := Real.log_two_lt_d9
      have : Real.exp ((28 : ℕ) * Real.log 2) ≤ Real.exp 20 :=
        Real.exp_le_exp.2 (by push_cast; linarith only [hl])
      rwa [Real.exp_nat_mul, Real.exp_log two_pos] at this
    have h2 := h1.trans (Real.exp_le_exp.2 h)
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rwa [← pow_mul] at h3
  have hgt : 1 - 1 / 2 ^ 55 ≤ Real.tanh t := by
    have hx := Real.exp_pos t
    have e : Real.tanh t = 1 - 2 / (Real.exp t ^ 2 + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      field_simp
      ring
    rw [e]
    have : 2 / (Real.exp t ^ 2 + 1) ≤ 2 / 2 ^ 56 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [he])
    have e2 : (2 : ℝ) / 2 ^ 56 = 1 / 2 ^ 55 := by norm_num
    linarith only [this, e2]
  refine Mathri.Exp2.round_one ?_ ?_
  · have : (1 : ℝ) / 2 ^ 55 < 1 / 2 ^ 54 := by norm_num
    linarith only [hgt, this]
  · have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
    linarith only [hlt, this]

private theorem rn_sinh_tiny {x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (h : |x| < 1 / 2 ^ 26) :
    Model.roundAt fmt (Real.sinh x) = x := by
  refine Mathri.Atan.fk_rn_tiny hg hx0 ?_
  have h1 := sinh_sub_small (abs_nonneg x) h
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 ⊢
    exact h1
  · rw [abs_of_nonpos hx, Real.sinh_neg] at h1
    rw [abs_of_nonpos hx]
    rwa [show Real.sinh x - x = -(-Real.sinh x - -x) by ring, abs_neg]

private theorem rn_tanh_tiny {x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (h : |x| < 1 / 2 ^ 27) :
    Model.roundAt fmt (Real.tanh x) = x := by
  refine Mathri.Atan.fk_rn_tiny hg hx0 ?_
  have h1 := Mathri.Sinh.tanh_tiny (x := x) (h.le.trans (by norm_num))
  have a0 := abs_nonneg x
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 54 := by
    have := pow_le_pow_left₀ a0 h.le 2
    have e : (1 / 2 ^ 27 : ℝ) ^ 2 = 1 / 2 ^ 54 := by norm_num
    rwa [e] at this
  have h3 : |x| ^ 3 ≤ |x| / 2 ^ 54 := by
    have := mul_le_mul_of_nonneg_left h2 a0
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ ≤ |x| * (1 / 2 ^ 54) := this
      _ = |x| / 2 ^ 54 := by ring
  have h4 : (0 : ℝ) ≤ |x| / 2 ^ 54 := by positivity
  linarith only [h1, h3, h4]

/-! ## The values -/

/-- What `q.val` gives where `q.cond` holds, in round-to-nearest. -/
private abbrev valN (q : Quick [.f64] .f64) (pool : ℕ → Binary32) (x : Binary64) : Binary64 :=
  q.val.evalM .nearest pool (.cons x .nil)

private theorem coshQuick_val {pool : ℕ → Binary32} {x : Binary64}
    (h : coshQuick.cond.evalM .nearest pool (.cons x .nil) = true) :
    Fin64 x ∧ (|val x| < 1 / 2 ^ 54 ∧ valN coshQuick pool x = d64 wOne64 + x ∨
      wordAbs wOvfQ ≤ |val x| ∧ valN coshQuick pool x = inf64) := by
  obtain ⟨hx, h⟩ := F64.quickCond_spec (S := wCoshTinyQ) (B := wOvfQ) (by decide) (by decide) (by decide) h
  have hsm := F64.smallE_iff .nearest pool x (S := wCoshTinyQ) (by decide)
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h2.trans_eq wa_coshTiny, ?_⟩
    exact congrArg₂ (add64M .nearest) (ite_eq_left (hsm.2 h1)) (ite_eq_left (hsm.2 h1))
  · have hn : ¬ (F64.smallE wCoshTinyQ).evalM .nearest pool (.cons x .nil) = true := fun h => by
      have := hsm.1 h
      have : wCoshTinyQ < wOvfQ := by decide
      omega
    refine .inr ⟨h2, ?_⟩
    exact (congrArg₂ (add64M .nearest) (ite_eq_right hn) (ite_eq_right hn)).trans max_max

private theorem sinhQuick_val {pool : ℕ → Binary32} {x : Binary64}
    (h : sinhQuick.cond.evalM .nearest pool (.cons x .nil) = true) :
    Fin64 x ∧ (|val x| < 1 / 2 ^ 26 ∧ valN sinhQuick pool x = x * d64 wOne64 ∨
      wordAbs wOvfQ ≤ |val x| ∧ (0 ≤ val x ∧ valN sinhQuick pool x = inf64 ∨
        val x ≤ 0 ∧ valN sinhQuick pool x = ninf64)) := by
  obtain ⟨hx, h⟩ := F64.quickCond_spec (S := wSinhTinyQ) (B := wOvfQ) (by decide) (by decide) (by decide) h
  have hsm := F64.smallE_iff .nearest pool x (S := wSinhTinyQ) (by decide)
  have hpos := F64.posE_iff .nearest pool x
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h2.trans_eq wa_sinhTiny, ?_⟩
    exact congrArg₂ (mul64M .nearest) (ite_eq_left (hsm.2 h1)) (ite_eq_left (hsm.2 h1))
  · have hn : ¬ (F64.smallE wSinhTinyQ).evalM .nearest pool (.cons x .nil) = true := fun h => by
      have := hsm.1 h
      have : wSinhTinyQ < wOvfQ := by decide
      omega
    have hsgn := F64.val_word_sign x hx
    refine .inr ⟨h2, ?_⟩
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · refine .inl ⟨hsgn.1 hs, ?_⟩
      exact (congrArg₂ (mul64M .nearest) ((ite_eq_right hn).trans (ite_eq_left (hpos.2 hs)))
        (ite_eq_right hn)).trans mul_max
    · refine .inr ⟨hsgn.2.1 (not_lt.1 hs), ?_⟩
      exact (congrArg₂ (mul64M .nearest) ((ite_eq_right hn).trans (ite_eq_right (mt hpos.1 hs)))
        (ite_eq_right hn)).trans mul_nmax

/-- The word of `±1`, of the sign of `x`. -/
private def oneW (x : Binary64) : BitVec 64 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) ||| 0x3ff0000000000000#64

private theorem tanhQuick_val {pool : ℕ → Binary32} {x : Binary64}
    (h : tanhQuick.cond.evalM .nearest pool (.cons x .nil) = true) :
    Fin64 x ∧ (|val x| < 1 / 2 ^ 27 ∧ valN tanhQuick pool x = x ∨
      20 ≤ |val x| ∧ (0 ≤ val x ∧ valN tanhQuick pool x = one64 ∨
        val x ≤ 0 ∧ valN tanhQuick pool x = none64)) := by
  obtain ⟨hx, h⟩ := F64.quickCond_spec (S := wTanhTinyQ) (B := wTanhBigQ) (by decide) (by decide) (by decide) h
  have hsm := F64.smallE_iff .nearest pool x (S := wTanhTinyQ) (by decide)
  refine ⟨hx, ?_⟩
  have hw := toNatBits_lt64 x
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h2.trans_eq wa_tanhTiny, ?_⟩
    have e : valN tanhQuick pool x = ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat :=
      congrArg (fun w : BitVec 64 => (ExecFloat.Binary.ofNatBits w.toNat : Binary64)) (ite_eq_left (hsm.2 h1))
    rw [e, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
  · have hn : ¬ (F64.smallE wTanhTinyQ).evalM .nearest pool (.cons x .nil) = true := fun h => by
      have := hsm.1 h
      have : wTanhTinyQ < wTanhBigQ := by decide
      omega
    have hsgn := F64.val_word_sign x hx
    refine .inr ⟨wa_tanhBig ▸ h2, ?_⟩
    have e : valN tanhQuick pool x = ExecFloat.Binary.ofNatBits (oneW x).toNat :=
      congrArg (fun w : BitVec 64 => (ExecFloat.Binary.ofNatBits w.toNat : Binary64)) (ite_eq_right hn)
    have hm : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
      have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
        word64_toNat x
      have hb : ∀ w : BitVec 64, w &&& 0x8000000000000000#64 =
          if w.toNat < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := fun w => by
        have hw := w.isLt
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow,
          Nat.testBit_eq_decide_div_mod_eq]
        split
        · rename_i h
          rw [Nat.div_eq_of_lt h]; rfl
        · rw [show w.toNat / 2 ^ 63 = 1 by omega]; rfl
      rw [hb, ht]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · refine .inl ⟨hsgn.1 hs, e.trans ?_⟩
      rw [oneW, hm, ite_eq_left hs]; rfl
    · refine .inr ⟨hsgn.2.1 (not_lt.1 hs), e.trans ?_⟩
      rw [oneW, hm, ite_eq_right hs]; rfl

/-! ## The promises -/

/-- `g` returns what `f` does, or the value of `q` on a finite input that `q` takes, in round-to-nearest. -/
private theorem key {f g : Fn1D} {q : Quick [.f64] .f64} (hq : f.QuickOr g q) (x : Binary64) :
    g.run x = f.run x ∨ q.cond.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ∧
      g.run x = valN q (fun w => ExecFloat.Binary.ofNatBits w) x := by
  have h := hq .nearest x
  rwa [Fn1D.runM_nearest, Fn1D.runM_nearest] at h

private theorem special_not_fin : ¬ Fin64 inf64 ∧ ¬ Fin64 ninf64 := by decide

private theorem one_add_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 54) :
    Fin64 (d64 wOne64 + x) ∧ val (d64 wOne64 + x) = Model.roundAt fmt (Real.cosh (val x)) := by
  have h1 := wOne64_spec
  have h' := abs_lt.1 h
  have f : Fin64 (d64 wOne64 + x) := by
    have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    refine add_fin h1.1 hx (le_trans (b := (2 : ℝ)) ?_ two)
    rw [h1.2, abs_le]
    have : (1 : ℝ) / 2 ^ 54 ≤ 1 := by norm_num
    constructor <;> linarith only [h'.1, h'.2, this]
  refine ⟨f, ?_⟩
  rw [add_val f, h1.2, (rn_cosh_tiny h).2, (rn_cosh_tiny h).1]

private theorem cosh_tiny_lt {t : ℝ} (h : |t| < 1 / 2 ^ 54) : Real.cosh t < 2 ^ 1024 := by
  have h2 : Real.cosh t ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.2 (by rw [abs_one]; exact h.le.trans (by norm_num))
  have h3 : Real.cosh 1 < 2 := by
    rw [Real.cosh_eq]
    have a := Real.exp_one_lt_d9
    have b : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith only [a, b]
  have two : (2 : ℝ) ≤ 2 ^ 1024 := le_self_pow₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ 1024 = K at two ⊢
  linarith only [h2, h3, two]

/-- **The trivial results of `cosh` are correctly rounded**, or `+∞` past the range. -/
private theorem coshQuick_cr {f g : Fn1D} (hq : f.QuickOr g coshQuick) (h : CoshSpec64CR f.run) :
    CoshSpec64CR g.run := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hl => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases key hq x with e | ⟨hc, e⟩
    · rw [e]; exact hm x hx hl
    · rw [e]
      rcases (coshQuick_val hc).2 with ⟨a, v⟩ | ⟨a, -⟩
      · rw [v]; exact one_add_tiny hx a
      · exact absurd (cosh_big a).1 (not_le.2 hl)
  · rcases key hq x with e | ⟨hc, e⟩
    · rw [e]; exact h1 x hx hv
    · rw [e]
      rcases (coshQuick_val hc).2 with ⟨a, -⟩ | ⟨-, v⟩
      · exact absurd hv (not_le.2 (cosh_tiny_lt a))
      · exact v
  · rcases key hq x with e | ⟨hc, -⟩
    · rw [e]; exact h2 x hx
    · exact absurd (coshQuick_val hc).1 (F64.nan_not_fin hx)
  · exact (key hq inf64).elim (·.trans h3) fun h => absurd (coshQuick_val h.1).1 special_not_fin.1
  · exact (key hq ninf64).elim (·.trans h4) fun h => absurd (coshQuick_val h.1).1 special_not_fin.2

/-- **A program of `cosh` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem coshQuick_sound {f g : Fn1D} (hq : f.QuickOr g coshQuick) :
    ∀ {a : Acc}, Acc.cr.le a → cosh.promise f a → cosh.promise g a := by
  intro a ha h
  cases a with
  | cr => exact coshQuick_cr hq h
  | p n =>
    -- the old promise is kept where the program is the old one, correct rounding covers the rest
    obtain ⟨hm, h1, h2, h3, h4⟩ := (h : CoshSpec64 f.run n)
    have c : ∀ x : Binary64, g.run x = f.run x ∨
        coshQuick.cond.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ∧
          g.run x = valN coshQuick (fun w => ExecFloat.Binary.ofNatBits w) x := key hq
    refine ⟨fun x hx hl => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases c x with e | ⟨hc, e⟩
      · rw [e]; exact hm x hx hl
      · rw [e]
        rcases (coshQuick_val hc).2 with ⟨a, v⟩ | ⟨a, -⟩
        · rw [v]; exact F64.close_of_rn (one_add_tiny hx a) ha
        · exact absurd (cosh_big a).1 (not_le.2 hl)
    · rcases c x with e | ⟨hc, e⟩
      · rw [e]; exact h1 x hx hv
      · rw [e]
        rcases (coshQuick_val hc).2 with ⟨a, -⟩ | ⟨-, v⟩
        · exact absurd hv (not_le.2 (cosh_tiny_lt a))
        · exact v
    · rcases c x with e | ⟨hc, -⟩
      · rw [e]; exact h2 x hx
      · exact absurd (coshQuick_val hc).1 (F64.nan_not_fin hx)
    · exact (c inf64).elim (·.trans h3) fun h => absurd (coshQuick_val h.1).1 special_not_fin.1
    · exact (c ninf64).elim (·.trans h4) fun h => absurd (coshQuick_val h.1).1 special_not_fin.2

private theorem mul_one_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1) :
    Fin64 (x * d64 wOne64) ∧ val (x * d64 wOne64) = val x := by
  have h1 := wOne64_spec
  have f : Fin64 (x * d64 wOne64) := by
    refine mul_fin hx h1.1 ?_
    rw [h1.2, mul_one]
    exact h.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  refine ⟨f, ?_⟩
  rw [mul_val f, h1.2, mul_one, roundAt_of_onGrid (onGrid_val hx)]

private theorem zero_word {x : Binary64} (hx : Fin64 x) (h : val x = 0) : x = d64 0 ∨ x = d64 (2 ^ 63) := by
  have h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra hc
    exact (F64.val_word_sign x hx).2.2.1 hc h
  have hw := toNatBits_lt64 x
  have e := ExecFloat.Binary.ofNatBits_toNatBits x
  rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega) with h | h
  · rw [h] at e; exact .inl e.symm
  · rw [h] at e; exact .inr e.symm

private theorem mul_one_zero {x : Binary64} (hx : Fin64 x) (h : val x = 0) : x * d64 wOne64 = x := by
  rcases zero_word hx h with rfl | rfl <;> float_decide [d64, wOne64]

private theorem sinh_one_lt : Real.sinh 1 < 2 := by
  rw [Real.sinh_eq]
  have a := Real.exp_one_lt_d9
  have b := Real.exp_pos (-1)
  linarith only [a, b]

private theorem abs_sinh_tiny_lt {t : ℝ} (h : |t| < 1 / 2 ^ 26) : |Real.sinh t| < 2 ^ 1024 := by
  have h1 : |Real.sinh t| ≤ Real.sinh 1 := by
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (h.le.trans (by norm_num))
  have two : (2 : ℝ) ≤ 2 ^ 1024 := le_self_pow₀ (by norm_num) (by norm_num)
  have h2 := sinh_one_lt
  generalize (2 : ℝ) ^ 1024 = K at two ⊢
  linarith only [h1, h2, two]

/-- The values of `sinh` that `sinhQuick` returns, in the four places of the promise. -/
private theorem sinh_cases {pool : ℕ → Binary32} {x : Binary64}
    (hc : sinhQuick.cond.evalM .nearest pool (.cons x .nil) = true) :
    (|Real.sinh (val x)| < 2 ^ 1024 → Fin64 (valN sinhQuick pool x) ∧
        val (valN sinhQuick pool x) = Model.roundAt fmt (Real.sinh (val x))) ∧
      (2 ^ 1024 ≤ Real.sinh (val x) → valN sinhQuick pool x = inf64) ∧
      (Real.sinh (val x) ≤ -2 ^ 1024 → valN sinhQuick pool x = ninf64) ∧
      (val x = 0 → valN sinhQuick pool x = x) := by
  have two : (2 : ℝ) ≤ 2 ^ 1024 := le_self_pow₀ (by norm_num) (by norm_num)
  obtain ⟨hx, h⟩ := sinhQuick_val hc
  rcases h with ⟨a, v⟩ | ⟨a, h⟩
  · have ab := abs_lt.1 (abs_sinh_tiny_lt a)
    have h1 : |Real.sinh (val x)| < 2 := by
      have : |Real.sinh (val x)| ≤ Real.sinh 1 := by
        rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (a.le.trans (by norm_num))
      exact this.trans_lt sinh_one_lt
    have h1 := abs_lt.1 h1
    refine ⟨fun _ => ?_, fun hv => by linarith only [hv, two, h1.2],
      fun hv => by linarith only [hv, two, h1.1], fun h0 => v.trans (mul_one_zero hx h0)⟩
    rw [v]
    have m := mul_one_tiny hx (a.le.trans (by norm_num))
    refine ⟨m.1, ?_⟩
    rcases eq_or_ne (val x) 0 with h0 | h0
    · rw [m.2, h0, Real.sinh_zero, roundAt_of_onGrid onGrid_zero]
    · rw [m.2, rn_sinh_tiny (onGrid_val hx) h0 a]
  · have b := (cosh_big a).2
    have pos : (0 : ℝ) < 2 ^ 1024 := by positivity
    rcases h with ⟨hs, v⟩ | ⟨hs, v⟩
    · rw [abs_of_nonneg hs] at b
      refine ⟨fun hl => absurd (le_abs_self (Real.sinh (val x))) (not_le.2 (hl.trans_le b)), fun _ => v,
        fun hv => by linarith only [hv, b, pos], fun h0 => by
          rw [h0, Real.sinh_zero] at b; exact absurd b (not_le.2 pos)⟩
    · rw [abs_of_nonpos hs, Real.sinh_neg] at b
      refine ⟨fun hl => absurd (neg_le_abs (Real.sinh (val x))) (not_le.2 (hl.trans_le b)),
        fun hv => by linarith only [hv, b, pos], fun _ => v, fun h0 => by
          rw [h0, Real.sinh_zero, neg_zero] at b; exact absurd b (not_le.2 pos)⟩

/-- **A program of `sinh` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem sinhQuick_sound {f g : Fn1D} (hq : f.QuickOr g sinhQuick) :
    ∀ {a : Acc}, Acc.cr.le a → sinh.promise f a → sinh.promise g a := by
  have ends : SinhEnds64 f.run → SinhEnds64 g.run := by
    intro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · rcases key hq x with e | ⟨hc, e⟩
      · rw [e]; exact h1 x hx hv
      · rw [e]; exact (sinh_cases hc).2.1 hv
    · rcases key hq x with e | ⟨hc, e⟩
      · rw [e]; exact h2 x hx hv
      · rw [e]; exact (sinh_cases hc).2.2.1 hv
    · exact (key hq inf64).elim (·.trans h3) fun h => absurd (sinhQuick_val h.1).1 special_not_fin.1
    · exact (key hq ninf64).elim (·.trans h4) fun h => absurd (sinhQuick_val h.1).1 special_not_fin.2
    · rcases key hq x with e | ⟨hc, -⟩
      · rw [e]; exact h5 x hx
      · exact absurd (sinhQuick_val hc).1 (F64.nan_not_fin hx)
    · rcases key hq x with e | ⟨hc, e⟩
      · rw [e]; exact h6 x hx h0
      · rw [e]; exact (sinh_cases hc).2.2.2 h0
  intro a ha h
  cases a with
  | cr =>
    refine ⟨fun x hx hl => ?_, ends h.2⟩
    rcases key hq x with e | ⟨hc, e⟩
    · rw [e]; exact h.1 x hx hl
    · rw [e]; exact (sinh_cases hc).1 hl
  | p n =>
    refine ⟨fun x hx hl => ?_, ends h.2⟩
    rcases key hq x with e | ⟨hc, e⟩
    · rw [e]; exact h.1 x hx hl
    · rw [e]; exact F64.close_of_rn ((sinh_cases hc).1 hl) ha

/-- The values of `tanh` that `tanhQuick` returns. -/
private theorem tanh_cases {pool : ℕ → Binary32} {x : Binary64}
    (hc : tanhQuick.cond.evalM .nearest pool (.cons x .nil) = true) :
    (Fin64 (valN tanhQuick pool x) ∧
        val (valN tanhQuick pool x) = Model.roundAt fmt (Real.tanh (val x))) ∧
      (val x = 0 → valN tanhQuick pool x = x) := by
  obtain ⟨hx, h⟩ := tanhQuick_val hc
  rcases h with ⟨a, v⟩ | ⟨a, h⟩
  · refine ⟨?_, fun _ => v⟩
    rw [v]
    refine ⟨hx, ?_⟩
    rcases eq_or_ne (val x) 0 with h0 | h0
    · rw [h0, Real.tanh_zero, roundAt_of_onGrid onGrid_zero]
    · rw [rn_tanh_tiny (onGrid_val hx) h0 a]
  · have z : val x ≠ 0 := fun h0 => by rw [h0, abs_zero] at a; linarith only [a]
    refine ⟨?_, fun h0 => absurd h0 z⟩
    have o := wOne64_spec
    rcases h with ⟨hs, v⟩ | ⟨hs, v⟩
    · rw [abs_of_nonneg hs] at a
      have o1 : Fin64 one64 ∧ val one64 = 1 := o
      rw [v]
      exact ⟨o1.1, o1.2.trans (tanh_big_one a).symm⟩
    · rw [abs_of_nonpos hs] at a
      have en : -(d64 wOne64) = none64 := by
        float_decide [d64, wOne64, none64]
      have o1 : Fin64 none64 ∧ val none64 = -1 := by
        rw [← en]
        exact ⟨neg_fin o.1, by rw [val_neg o.1, o.2]⟩
      rw [v]
      refine ⟨o1.1, o1.2.trans ?_⟩
      have h := tanh_big_one a
      rw [Real.tanh_neg] at h
      have e := Model.roundAt_neg fmt (-Real.tanh (val x))
      rw [neg_neg] at e
      rw [e]
      exact congrArg Neg.neg h.symm

/-- **A program of `tanh` keeps its promise** with the trivial results in front of its slow path, at any
accuracy from correct rounding down. -/
theorem tanhQuick_sound {f g : Fn1D} (hq : f.QuickOr g tanhQuick) :
    ∀ {a : Acc}, Acc.cr.le a → tanh.promise f a → tanh.promise g a := by
  have ends : TanhEnds64 f.run → TanhEnds64 g.run := by
    intro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · exact (key hq inf64).elim (·.trans h1) fun h => absurd (tanhQuick_val h.1).1 special_not_fin.1
    · exact (key hq ninf64).elim (·.trans h2) fun h => absurd (tanhQuick_val h.1).1 special_not_fin.2
    · rcases key hq x with e | ⟨hc, -⟩
      · rw [e]; exact h3 x hx
      · exact absurd (tanhQuick_val hc).1 (F64.nan_not_fin hx)
    · rcases key hq x with e | ⟨hc, e⟩
      · rw [e]; exact h4 x hx h0
      · rw [e]; exact (tanh_cases hc).2 h0
  intro a ha h
  cases a with
  | cr =>
    refine ⟨fun x hx => ?_, ends h.2⟩
    rcases key hq x with e | ⟨hc, e⟩
    · rw [e]; exact h.1 x hx
    · rw [e]; exact (tanh_cases hc).1
  | p n =>
    refine ⟨fun x hx => ?_, ends h.2⟩
    rcases key hq x with e | ⟨hc, e⟩
    · rw [e]; exact h.1 x hx
    · rw [e]; exact F64.close_of_rn (tanh_cases hc).1 ha

end Mathri.Sinh
