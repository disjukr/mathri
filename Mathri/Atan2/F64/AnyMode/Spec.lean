/-
The binary64 `atan2` of every rounding mode (`Mathri.Atan2.F64.AnyMode.Fn`) on finite nonzero `y`,
`x`: `aoF` is within an ulp of `atan2(y, x)` in the directed modes, `aoCR` is it rounded in the
mode,
and both are NaN where the program does not decide.
-/
module

public import Mathri.Atan2.F64.AnyMode.Fn
public import Mathri.Real.Atan2
public import Mathri.F64.ModeOut
import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.ModeDiv
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Special
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open _root_.Real

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Words -/

private theorem wv_lo : wordVal aoWlo = 1 / 2 ^ 890 := by
  unfold wordVal aoWlo wordAbs; norm_num

private theorem wv_ker : wordVal aoWker = 1 / 2 ^ 500 := by
  unfold wordVal aoWker wordAbs; norm_num

private theorem wv_one : wordVal (0x3ff0000000000000#64).toNat = 1 := by
  unfold wordVal wordAbs; norm_num

private theorem wv_min : wordVal 1 = 1 / 2 ^ 1074 := by
  unfold wordVal; norm_num

private theorem wv_iff (a c : ℕ) : a < c ↔ wordVal a < wordVal c := by
  refine ⟨wordVal_lt, fun h => ?_⟩
  by_contra hc
  exact absurd (wordVal_le (not_lt.1 hc)) (not_le.2 h)

private theorem ao_word {n : ℕ} (hn : n < 0x7ff0000000000000) :
    Fin64 (d64 n) ∧ val (d64 n) = wordVal n := by
  have f : Fin64 (d64 n) := fin_of_word hn
  have e : ExecFloat.Binary.toNatBits (d64 n) = n := bits_lt64 n (by omega)
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [e]; omega), e]

/-- The word of `|x|`, for a finite `x`. -/
private theorem ao_abs {x : Binary64} (hx : Fin64 x) :
    (absW x).toNat < 0x7ff0000000000000 ∧ |val x| = wordVal (absW x).toNat := by
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  rw [sp64_absW]
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  refine ⟨h1, ?_⟩
  obtain ⟨f, v⟩ := ao_word h1
  have v0 : 0 ≤ wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    have e0 : wordVal 0 = 0 := by unfold wordVal; norm_num
    exact e0 ▸ wordVal_le (Nat.zero_le _)
  have key : d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = x ∨
      d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = -x := by
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · left
      rw [Nat.mod_eq_of_lt h]
      exact ExecFloat.Binary.ofNatBits_toNatBits x
    · right
      have e : (absW x).toNat = ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ^^^
          0x8000000000000000#64).toNat := by
        have m := sp64_sign_mask _ hw
        rw [ite_eq_right h] at m
        have : absW x = (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ^^^
            0x8000000000000000#64 := by
          have key : ∀ w : BitVec 64,
              w &&& 0x7fffffffffffffff#64 = w ^^^ (w &&& 0x8000000000000000#64) := fun w => by
            rw [show (0x7fffffffffffffff#64) = ~~~(0x8000000000000000#64) by decide]
            ext i hi
            simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]
            generalize (0x8000000000000000#64)[i] = b
            cases w[i] <;> cases b <;> rfl
          change (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = _
          rw [key, m]
        rw [this]
      rw [← sp64_absW, e]
      exact sp64_xor_neg x
  rcases key with k | k
  · rw [k] at v f; rw [v, abs_of_nonneg v0]
  · rw [k] at v
    have : val x = -wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← v, val_neg hx, neg_neg]
    rw [this, abs_neg, abs_of_nonneg v0]

/-- A finite nonzero operand. -/
theorem ao_ok {x : Binary64} (h : aoOk x = true) :
    Fin64 x ∧ val x ≠ 0 ∧ 1 ≤ (absW x).toNat ∧ (absW x).toNat < 0x7ff0000000000000 ∧
      |val x| = wordVal (absW x).toNat := by
  unfold aoOk at h
  have h' := of_decide_eq_true h
  rw [show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl, BitVec.toNat_sub,
    show (1#64).toNat = 1 from rfl] at h'
  have hw := (absW x).isLt
  have h1 : 1 ≤ (absW x).toNat := by
    by_contra c
    rw [show (absW x).toNat = 0 by omega] at h'
    norm_num at h'
  have h2 : (absW x).toNat < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := by
    have e := sp64_absW x
    exact (fin_iff_word64 x).2 (by omega)
  obtain ⟨-, v⟩ := ao_abs fx
  have p : 0 < wordVal (absW x).toNat := by
    have m := wordVal_le h1
    rw [wv_min] at m
    exact lt_of_lt_of_le (by positivity) m
  exact ⟨fx, abs_pos.1 (by rw [v]; exact p), h1, h2, v⟩

/-! ## The quotient and the arctangent -/

private theorem ao_one : OnGrid 1 := by
  have h := onGrid_of_int 1 0 (by decide) (by decide)
  rwa [zpow_zero, mul_one, Int.cast_one] at h

private theorem ao_eta : 2 * η ≤ 1 / 2 ^ 1073 := by unfold η; norm_num

/-- `arctan Q` for `0 ≤ Q ≤ 1`. -/
private theorem ao_atan {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) :
    Q / 2 ≤ arctan Q ∧ arctan Q ≤ Q ∧ arctan Q ≤ π / 4 ∧ Q - arctan Q ≤ Q ^ 3 := by
  have low := Mathri.Real.div_one_add_sq_le_arctan h0
  have sq : Q ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have p : (0 : ℝ) < 1 + Q ^ 2 := by positivity
  have a : Q / 2 ≤ Q / (1 + Q ^ 2) := div_le_div_of_nonneg_left h0 p (by linarith only [sq])
  have b : Q - Q ^ 3 ≤ Q / (1 + Q ^ 2) := by
    rw [le_div_iff₀ p]
    have : (Q - Q ^ 3) * (1 + Q ^ 2) = Q - Q ^ 5 := by ring
    rw [this]
    linarith only [pow_nonneg h0 5]
  have up : arctan Q ≤ Q := by
    have := Mathri.Real.abs_arctan_le Q
    rwa [abs_of_nonneg h0, abs_of_nonneg (arctan_nonneg.2 h0)] at this
  have q4 : arctan Q ≤ π / 4 := by
    have := arctan_strictMono.monotone h1
    rwa [arctan_one] at this
  exact ⟨a.trans low, up, q4, by linarith only [b, low]⟩

/-- `q + ql` of the quotient, for a quotient that is taken. -/
private theorem ao_quot (m : Mode) {n d : Binary64} (fn : Fin64 n) (fd : Fin64 d)
    (n0 : 1 / 2 ^ 890 ≤ val n) (nd : val n ≤ val d) (q0 : 1 / 2 ^ 890 ≤ val (aoQ m n d).1) :
    Fin64 (aoQ m n d).1 ∧ Fin64 (aoQ m n d).2 ∧ 1 / 2 ^ 891 ≤ val n / val d ∧
      |val (aoQ m n d).1 + val (aoQ m n d).2 - val n / val d| ≤ val n / val d / 2 ^ 99 ∧
      |val (aoQ m n d).2| ≤ val n / val d / 2 ^ 50 ∧
      |val (aoQ m n d).1 - val n / val d| ≤ val n / val d / 2 ^ 50 ∧
      val (aoQ m n d).1 ≤ 1 := by
  have np : 0 < val n := lt_of_lt_of_le (by positivity) n0
  have dp : 0 < val d := lt_of_lt_of_le np nd
  have Qp : 0 < val n / val d := div_pos np dp
  have Q1 : val n / val d ≤ 1 := (div_le_one₀ dp).2 nd
  have big : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 1000 = 2 ^ (1000 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (one_le_pow₀ (by norm_num)) big
  have r1 : |val n / val d| ≤ 2 ^ (1023 : ℤ) := by rw [abs_of_pos Qp]; exact Q1.trans big1
  obtain ⟨fq, vq⟩ := divM_spec m fn fd dp.ne' r1
  unfold aoQ at q0 ⊢
  dsimp only at q0 ⊢
  have q1 : val (ExecFloat.Binary.div n d m) ≤ 1 := by
    rw [vq]
    exact (roundAtM_between m onGrid_zero ao_one Qp.le Q1).2
  have eq : |val (ExecFloat.Binary.div n d m) - val n / val d| ≤
      2 * u * (val n / val d) + 2 * η := by
    have := roundAtM_err m (val n / val d)
    rwa [← vq, abs_of_pos Qp] at this
  generalize ExecFloat.Binary.div n d m = q at fq eq q0 q1 ⊢
  have eta := ao_eta
  have eta0 : (0 : ℝ) ≤ η := by unfold η; positivity
  have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [u53] at eq
  have Qlo : 1 / 2 ^ 891 ≤ val n / val d := by
    have a := (abs_le.1 eq).2
    have : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 1000 := by norm_num
    have t : (1 : ℝ) / 2 ^ 890 = 2 * (1 / 2 ^ 891) := by norm_num
    have s : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 891 / 4 := by norm_num
    linarith only [a, this, eta, q0, t, s, Qp]
  have etaQ : 2 * η ≤ val n / val d / 2 ^ 150 := by
    have : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 891 / 2 ^ 150 := by norm_num
    exact eta.trans (this.trans (by gcongr))
  have eq2 : |val q - val n / val d| ≤ val n / val d / 2 ^ 51 := by
    linarith only [eq, etaQ, Qp]
  generalize hQ : val n / val d = Q at Qp Q1 Qlo eq2 etaQ
  have nQ : val n = Q * val d := by rw [← hQ]; exact (div_mul_cancel₀ _ dp.ne').symm
  have rem : val (-q) * val d + val n = (Q - val q) * val d := by
    rw [val_neg fq, nQ]; ring
  have dmax : val d ≤ 2 ^ (1024 : ℕ) := by
    have := abs_lt_of_word fd (T := 2047) (by norm_num)
      (by have := (fin_iff_word64 d).1 fd; omega)
    refine le_trans (le_abs_self _) (this.le.trans ?_)
    rw [show (2 : ℝ) ^ (1024 : ℕ) = 2 ^ (1024 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have aq : |Q - val q| ≤ Q / 2 ^ 51 := by rw [abs_sub_comm]; exact eq2
  have brem : |val (-q) * val d + val n| ≤ 2 ^ (1000 : ℕ) := by
    rw [rem, abs_mul, abs_of_pos dp]
    have h1 := mul_le_mul_of_nonneg_right aq dp.le
    have h2 : Q * val d / 2 ^ 51 ≤ 2 ^ (1000 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul Q1 dmax dp.le zero_le_one).trans ?_
      rw [one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : Q / 2 ^ 51 * val d = Q * val d / 2 ^ 51 := by ring
    linarith only [h1, h2, h3]
  obtain ⟨fr, vr⟩ := fmaM_val m (neg_fin fq) fd fn (brem.trans big)
  have er := roundAtM_err m (val (-q) * val d + val n)
  rw [← vr, u53, rem] at er
  generalize ExecFloat.Binary.fma (-q) d n m = r at fr er ⊢
  -- `r/d`
  have etad : 2 * η / val d ≤ Q / 2 ^ 150 := by
    rw [div_le_iff₀ dp]
    have h1 : (1 : ℝ) / 2 ^ 1073 ≤ val n / 2 ^ 150 := by
      have : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 890 / 2 ^ 150 := by norm_num
      exact this.trans (by gcongr)
    have h2 : val n / 2 ^ 150 = Q / 2 ^ 150 * val d := by rw [nQ]; ring
    linarith only [eta, h1, h2]
  have er' : |val r / val d - (Q - val q)| ≤ Q / 2 ^ 101 := by
    have e : val r / val d - (Q - val q) = (val r - (Q - val q) * val d) / val d := by
      rw [sub_div, mul_div_cancel_right₀ _ dp.ne']
    rw [e, abs_div, abs_of_pos dp, div_le_iff₀ dp]
    refine er.trans ?_
    rw [abs_mul, abs_of_pos dp]
    have h1 := mul_le_mul_of_nonneg_right aq dp.le
    rw [div_le_iff₀ dp] at etad
    have h2 : 0 ≤ Q * val d := mul_nonneg Qp.le dp.le
    have h3 : Q / 2 ^ 51 * val d = Q * val d / 2 ^ 51 := by ring
    have h4 : Q / 2 ^ 150 * val d = Q * val d / 2 ^ 150 := by ring
    have h5 : Q / 2 ^ 101 * val d = Q * val d / 2 ^ 101 := by ring
    linarith only [h1, h2, h3, h4, h5, etad]
  have br : |val r / val d| ≤ Q / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (val r / val d) (Q - val q)
    linarith only [this, er', aq, Qp]
  have br1 : |val r / val d| ≤ 2 ^ (1023 : ℤ) :=
    br.trans (le_trans (by
      have : Q / 2 ^ 50 ≤ Q := div_le_self Qp.le (one_le_pow₀ (by norm_num))
      linarith only [this, Q1]) big1)
  obtain ⟨fl, el⟩ := divM_err m fr fd dp.ne' br1
  rw [u53] at el
  generalize ExecFloat.Binary.div r d m = l at fl el ⊢
  have el' : |val l - val r / val d| ≤ Q / 2 ^ 101 := by
    linarith only [el, br, etaQ, Qp]
  have a := abs_le.1 el'
  have b := abs_le.1 er'
  have c := abs_le.1 aq
  refine ⟨fq, fl, Qlo, ?_, ?_, ?_, q1⟩
  · rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, Qp]
  · rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, Qp]
  · exact eq2.trans (by linarith only [Qp])

/-- What `aoT` gives for a quotient `Q` that is taken. -/
private def aoGood (Q : ℝ) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - arctan Q| ≤ arctan Q * (65 / 64) / 2 ^ 63 ∧
    |val p.2| ≤ arctan Q * (65 / 64) / 2 ^ 16

private theorem ao_red (m : Mode) {n d : Binary64} (fn : Fin64 n) (fd : Fin64 d)
    (np : 0 < val n) (nd : val n ≤ val d) (small : val n < 1 / 2 ^ 890 → 1 ≤ val d) :
    ((aoQW m n d).toNat < aoWlo ∧ val n / val d ≤ 1 / 2 ^ 889 ∧
        aoT m n d = (d64 wZero64, d64 wZero64)) ∨
      (¬ (aoQW m n d).toNat < aoWlo ∧ 1 / 2 ^ 891 ≤ val n / val d ∧
        aoGood (val n / val d) (aoT m n d)) := by
  have dp : 0 < val d := lt_of_lt_of_le np nd
  have Qp : 0 < val n / val d := div_pos np dp
  have Q1 : val n / val d ≤ 1 := (div_le_one₀ dp).2 nd
  -- the word of `n`
  have wn := word_pos fn np
  have en : (bits64 n).toNat = ExecFloat.Binary.toNatBits n := sp64_bits n
  have vn : val n = wordVal (bits64 n).toNat := by
    rw [en]; exact val_eq_wordVal fn (by omega)
  have nlt : (bits64 n).toNat < aoWlo ↔ val n < 1 / 2 ^ 890 := by rw [wv_iff, wv_lo, ← vn]
  by_cases hn : (bits64 n).toNat < aoWlo
  · have e : aoQW m n d = 0#64 := by unfold aoQW; rw [ite_eq_left hn]
    have z : (aoQW m n d).toNat < aoWlo := by rw [e]; unfold aoWlo; norm_num
    refine .inl ⟨z, ?_, by unfold aoT; rw [ite_eq_left z]⟩
    have s := nlt.1 hn
    have d1 := small s
    refine (div_le_self np.le d1).trans (s.le.trans (by norm_num))
  · have n0 : 1 / 2 ^ 890 ≤ val n := not_lt.1 fun h => hn (nlt.2 h)
    have r1 : |val n / val d| ≤ 2 ^ (1023 : ℤ) := by
      rw [abs_of_pos Qp]; exact Q1.trans (one_le_zpow₀ (by norm_num) (by norm_num))
    obtain ⟨fq, vq⟩ := divM_spec m fn fd dp.ne' r1
    have q0 : 0 ≤ val (aoQ m n d).1 := by
      unfold aoQ; dsimp only
      rw [vq]
      exact (roundAtM_between m onGrid_zero ao_one Qp.le Q1).1
    have fq' : Fin64 (aoQ m n d).1 := fq
    have eqw : (aoQW m n d).toNat = (absW (aoQ m n d).1).toNat := by
      unfold aoQW; rw [ite_eq_right hn]
    have vw : val (aoQ m n d).1 = wordVal (aoQW m n d).toNat := by
      rw [eqw, ← (ao_abs fq').2, abs_of_nonneg q0]
    have qlt : (aoQW m n d).toNat < aoWlo ↔ val (aoQ m n d).1 < 1 / 2 ^ 890 := by
      rw [wv_iff, wv_lo, ← vw]
    have qker : (aoQW m n d).toNat < aoWker ↔ val (aoQ m n d).1 < 1 / 2 ^ 500 := by
      rw [wv_iff, wv_ker, ← vw]
    by_cases hq : (aoQW m n d).toNat < aoWlo
    · refine .inl ⟨hq, ?_, by unfold aoT; rw [ite_eq_left hq]⟩
      have s := qlt.1 hq
      have e : |val (aoQ m n d).1 - val n / val d| ≤
          2 * u * (val n / val d) + 2 * η := by
        have := roundAtM_err m (val n / val d)
        unfold aoQ; dsimp only
        rwa [← vq, abs_of_pos Qp] at this
      have eta := ao_eta
      rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at e
      have a := (abs_le.1 e).1
      have t : (1 : ℝ) / 2 ^ 889 = 2 * (1 / 2 ^ 890) := by norm_num
      have w : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 890 / 4 := by norm_num
      linarith only [a, s, eta, t, w, Qp]
    · have q1 : 1 / 2 ^ 890 ≤ val (aoQ m n d).1 := not_lt.1 fun h => hq (qlt.2 h)
      obtain ⟨-, fl, Qlo, esum, el, eq, qle⟩ := ao_quot m fn fd n0 nd q1
      refine .inr ⟨hq, Qlo, ?_⟩
      obtain ⟨T1, T2, T3, T4⟩ := ao_atan Qp.le Q1
      unfold aoT aoGood
      rw [ite_eq_right hq]
      generalize hQ : val n / val d = Q at Qp Q1 Qlo esum el eq T1 T2 T3 T4
      have T0 : 0 < arctan Q := lt_of_lt_of_le (by linarith only [Qp]) T1
      by_cases hk : (aoQW m n d).toNat < aoWker
      · rw [ite_eq_left hk]
        have s := qker.1 hk
        have c := abs_le.1 eq
        have Qs : Q ≤ 1 / 2 ^ 499 := by
          have t : (1 : ℝ) / 2 ^ 499 = 2 * (1 / 2 ^ 500) := by norm_num
          linarith only [c.1, s, t, Qp]
        have Q3 : Q ^ 3 ≤ Q / 2 ^ 99 := by
          have h : Q ^ 2 ≤ 1 / 2 ^ 99 :=
            (pow_le_pow_left₀ Qp.le Qs 2).trans (by norm_num)
          have := mul_le_mul_of_nonneg_left h Qp.le
          rw [pow_succ']; linarith only [this]
        have a := abs_le.1 esum
        refine ⟨fq', fl, ?_, ?_⟩
        · rw [abs_le]
          constructor <;> linarith only [a.1, a.2, T2, T4, Q3, T1, Qp]
        · linarith only [el, T1, Qp]
      · rw [ite_eq_right hk]
        have q500 : 1 / 2 ^ 500 ≤ val (aoQ m n d).1 := not_lt.1 fun h => hk (qker.2 h)
        have c := abs_le.1 eq
        have ql48 : |val (aoQ m n d).2| ≤ val (aoQ m n d).1 / 2 ^ 48 := by
          linarith only [el, c.1, Qp]
        obtain ⟨f1, f2, e1, e2⟩ := amK_spec m fq' fl q500 (lt_of_le_of_lt qle (by norm_num)) ql48
        generalize val (aoQ m n d).1 + val (aoQ m n d).2 = S at esum e1 e2
        have S0 : 0 ≤ S := by
          have a := (abs_le.1 esum).1
          linarith only [a, Qp]
        have dA : |arctan S - arctan Q| ≤ Q / 2 ^ 99 := by
          have h := Mathri.Real.abs_arctan_sub_le (a := S) (b := Q)
            (by have := mul_nonneg S0 Qp.le; linarith only [this])
          exact h.trans ((div_le_self (abs_nonneg _)
            (by have := mul_nonneg S0 Qp.le; linarith only [this])).trans esum)
        have a := abs_le.1 dA
        have b := abs_le.1 e1
        refine ⟨f1, f2, ?_, ?_⟩
        · rw [abs_le]
          constructor <;> linarith only [a.1, a.2, b.1, b.2, T1, Qp]
        · linarith only [e2, a.2, T1, Qp]

/-! ## The sum with the constant -/

/-- The constant of the case. -/
private noncomputable def aoC (sw neg : Bool) : ℝ :=
  if sw = true then π / 2 else if neg = true then π else 0

/-- The sign of `T` in the case. -/
private noncomputable def aoS (sw neg : Bool) : ℝ :=
  if sw = true then (if neg = true then 1 else -1) else (if neg = true then -1 else 1)

private theorem ao_sg (sw neg : Bool) {h : Binary64} (fh : Fin64 h) :
    Fin64 (aoSg sw neg h) ∧ val (aoSg sw neg h) = aoS sw neg * val h := by
  unfold aoSg aoS
  cases sw <;> cases neg <;> simp [val_neg fh] <;> first | exact fh | exact neg_fin fh

/-- `C ± T` as a double-double, `Th + Tl` close to `T`. -/
private theorem ao_comb (m : Mode) (sw neg : Bool) {th tl : Binary64} (ft : Fin64 th)
    (fl : Fin64 tl) {T e : ℝ} (T0 : 0 ≤ T) (T1 : T ≤ π / 4) (hh : |val th| ≤ 1)
    (hl : |val tl| ≤ T * (65 / 64) / 2 ^ 16) (et : |val th + val tl - T| ≤ e)
    (good : (e = T * (65 / 64) / 2 ^ 63 ∧ 1 / 2 ^ 892 ≤ T) ∨
      ((sw = true ∨ neg = true) ∧ e ≤ 1 / 2 ^ 200)) :
    Fin64 (aoComb m sw neg th tl).1 ∧ Fin64 (aoComb m sw neg th tl).2 ∧
      |val (aoComb m sw neg th tl).1 + val (aoComb m sw neg th tl).2 -
        (aoC sw neg + aoS sw neg * T)| ≤ 11 / 2 ^ 66 * (aoC sw neg + aoS sw neg * T) ∧
      |val (aoComb m sw neg th tl).2| ≤ (aoC sw neg + aoS sw neg * T) / 2 ^ 14 ∧
      1 / 2 ^ 892 ≤ aoC sw neg + aoS sw neg * T ∧ aoC sw neg + aoS sw neg * T ≤ 4 := by
  have pi3 := pi_gt_d2
  have pi4 := pi_lt_d2
  obtain ⟨fH, vH⟩ := ao_sg sw neg ft
  obtain ⟨fL, vL⟩ := ao_sg sw neg fl
  have aS : |aoS sw neg| = 1 := by unfold aoS; cases sw <;> cases neg <;> simp
  have aH : |val (aoSg sw neg th)| ≤ 1 := by rw [vH, abs_mul, aS, one_mul]; exact hh
  have aL : |val (aoSg sw neg tl)| ≤ 1 / 2 ^ 16 := by
    rw [vL, abs_mul, aS, one_mul]
    exact hl.trans (by linarith only [T1, pi4])
  have esg : |val (aoSg sw neg th) + val (aoSg sw neg tl) - aoS sw neg * T| ≤ e := by
    rw [vH, vL, ← mul_add, ← mul_sub, abs_mul, aS, one_mul]; exact et
  unfold aoComb
  by_cases hC : sw = true ∨ neg = true
  swap
  · have s0 : sw = false := by cases sw <;> simp_all
    have n0 : neg = false := by cases neg <;> simp_all
    subst s0 n0
    obtain ⟨eg, Tlo⟩ := good.resolve_right fun h => hC h.1
    have C0 : aoC false false = 0 := by simp [aoC]
    have S1 : aoS false false = 1 := by simp [aoS]
    have eH : aoSg false false th = th := by simp [aoSg]
    have eL : aoSg false false tl = tl := by simp [aoSg]
    have eCh : aoCh false false = d64 wZero64 := by simp [aoCh]
    have eCl : aoCl false false = d64 wZero64 := by simp [aoCl]
    rw [C0, S1, eH, eL, eCh, eCl, zero_add, one_mul]
    rw [eH] at aH
    rw [eL] at aL
    obtain ⟨f1, f2, v1, v2⟩ := ar_comb0 m ft fl (aH.trans (by norm_num)) (aL.trans (by norm_num))
    refine ⟨f1, f2, ?_, ?_, Tlo, by linarith only [T1, pi4]⟩
    · rw [v1, v2]; exact et.trans (by rw [eg]; linarith only [T0])
    · rw [v2]; exact hl.trans (by linarith only [T0])
  · have key : Fin64 (aoCh sw neg) ∧ Fin64 (aoCl sw neg) ∧ 3 / 2 ≤ val (aoCh sw neg) ∧
        val (aoCh sw neg) ≤ 4 ∧ |val (aoCl sw neg)| ≤ 1 / 2 ^ 50 ∧
        |val (aoCh sw neg) + val (aoCl sw neg) - aoC sw neg| ≤ 1 / 2 ^ 90 := by
      unfold aoCh aoCl aoC
      cases sw
      · cases neg
        · simp at hC
        · simpa using ar_pi
      · simpa using ar_pi2
    obtain ⟨fCh, fCl, c0, c1, cl, ec⟩ := key
    obtain ⟨f1, f2, es, el⟩ := ar_comb m fCh fCl fH fL c0 c1 cl aH aL
    have R0 : 78 / 100 ≤ aoC sw neg + aoS sw neg * T ∧ aoC sw neg + aoS sw neg * T ≤ 4 ∧
        T ≤ aoC sw neg + aoS sw neg * T := by
      unfold aoC aoS
      cases sw <;> cases neg <;> simp at hC ⊢ <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith only [pi3, pi4, T0, T1]
    obtain ⟨R1, R2, R3⟩ := R0
    generalize hR : aoC sw neg + aoS sw neg * T = R at R1 R2 R3 ⊢
    have eg : e ≤ R * (65 / 64) / 2 ^ 63 + 1 / 2 ^ 200 := by
      rcases good with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h]
        have : (0 : ℝ) ≤ 1 / 2 ^ 200 := by positivity
        linarith only [R3, this]
      · have : 0 ≤ R * (65 / 64) / 2 ^ 63 := by
          have : 0 ≤ R := by linarith only [R1]
          positivity
        linarith only [h, this]
    refine ⟨f1, f2, ?_, el.trans (by linarith only [R1]),
      le_trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 892 ≤ 78 / 100) R1) le_rfl, R2⟩
    have a := abs_le.1 es
    have b := abs_le.1 ec
    have c := abs_le.1 esg
    have tiny : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 80 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, eg, hR, tiny, R1]

/-! ## The function -/

/-- What `(h, l)` of `atan2` satisfies. -/
def aoBound (R : ℝ) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - R| ≤ 11 / 2 ^ 66 * |R| ∧ |val p.2| ≤ |R| / 2 ^ 14 ∧
    1 / 2 ^ 892 ≤ |R| ∧ |R| ≤ 4

theorem ao_hl (m : Mode) {y x : Binary64} (ox : aoOk x = true) (oy : aoOk y = true)
    (hb : (aoBad m y x).toNat < (1#64).toNat) :
    aoBound (atan2R (val y) (val x)) (aoHL m y x) := by
  obtain ⟨fx, x0, wx1, wx2, vx⟩ := ao_ok ox
  obtain ⟨fy, y0, wy1, wy2, vy⟩ := ao_ok oy
  -- the two words in order
  have ord : 1 ≤ (aoWn y x).toNat ∧ (aoWn y x).toNat ≤ (aoWd y x).toNat ∧
      (aoWd y x).toNat < 0x7ff0000000000000 := by
    unfold aoWn aoWd aoSw
    by_cases h : (absW x).toNat < (absW y).toNat
    · simp only [h, decide_true, ↓reduceIte]; exact ⟨wx1, h.le, wy2⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wy1, not_lt.1 h, wx2⟩
  obtain ⟨o1, o2, o3⟩ := ord
  obtain ⟨fwn, vwn⟩ := ao_word (lt_of_le_of_lt o2 o3)
  obtain ⟨fwd, vwd⟩ := ao_word o3
  have mono := wordVal_le o2
  have lo1 : 1 / 2 ^ 1074 ≤ wordVal (aoWn y x).toNat := by
    have := wordVal_le o1; rwa [wv_min] at this
  have lo2 : 1 / 2 ^ 1074 ≤ wordVal (aoWd y x).toNat := lo1.trans mono
  -- the scaled operands
  have scaled : ∃ K : ℝ, 0 < K ∧ Fin64 (aoN m y x) ∧ Fin64 (aoD m y x) ∧
      val (aoN m y x) = wordVal (aoWn y x).toNat * K ∧
      val (aoD m y x) = wordVal (aoWd y x).toNat * K ∧
      (wordVal (aoWn y x).toNat * K < 1 / 2 ^ 890 → 1 ≤ wordVal (aoWd y x).toNat * K) := by
    unfold aoN aoD aoScale
    by_cases h : (aoWd y x).toNat < (0x3ff0000000000000#64).toNat
    · have d1 : wordVal (aoWd y x).toNat < 1 := by
        have := wordVal_lt h; rwa [wv_one] at this
      obtain ⟨f6, v6⟩ := of_decodes (w := aoWsc) (q := 2 ^ 600) (by decide +kernel)
      push_cast at v6
      have big : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by
        rw [show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have one : ∀ {a : Binary64}, Fin64 a → 0 ≤ val a → val a < 1 →
          Fin64 (ExecFloat.Binary.mul a (d64 aoWsc) m) ∧
            val (ExecFloat.Binary.mul a (d64 aoWsc) m) = val a * 2 ^ 600 := by
        intro a fa a0 a1
        have p : (0 : ℝ) < 2 ^ 600 := by positivity
        have e : (d64 aoWsc) = (ExecFloat.Binary.ofNatBits aoWsc : Binary64) := rfl
        rw [e, ← v6]
        refine mulM_exact m fa f6 ?_ ?_
        · rw [v6, abs_of_nonneg (mul_nonneg a0 p.le)]
          exact (mul_le_of_le_one_left p.le a1.le).trans big
        · rw [v6]
          obtain ⟨k, j, ea, hk, hj⟩ := onGrid_val fa
          refine ⟨k, j + 600, ?_, hk, by omega⟩
          rw [ea, zpow_add₀ (by norm_num), show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast]
          ring
      have n1 : wordVal (aoWn y x).toNat < 1 := lt_of_le_of_lt mono d1
      obtain ⟨g1, w1⟩ := one fwn (by rw [vwn]; exact le_trans (by positivity) lo1) (by rwa [vwn])
      obtain ⟨g2, w2⟩ := one fwd (by rw [vwd]; exact le_trans (by positivity) lo2) (by rwa [vwd])
      rw [ite_eq_left h, ite_eq_left h]
      refine ⟨2 ^ 600, by positivity, g1, g2, by rw [w1, vwn], by rw [w2, vwd], fun c => ?_⟩
      exfalso
      have h1 := mul_le_mul_of_nonneg_right lo1 (show (0 : ℝ) ≤ 2 ^ 600 by positivity)
      have h2 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 1074 * 2 ^ 600 := by norm_num
      linarith only [c, h1, h2]
    · have d1 : 1 ≤ wordVal (aoWd y x).toNat := by
        have := wordVal_le (not_lt.1 h); rwa [wv_one] at this
      rw [ite_eq_right h, ite_eq_right h]
      refine ⟨1, one_pos, fwn, fwd, by rw [mul_one, vwn], by rw [mul_one, vwd], fun _ => ?_⟩
      rwa [mul_one]
  obtain ⟨K, K0, fn, fd, vn, vd, sm⟩ := scaled
  have np : 0 < val (aoN m y x) := by
    rw [vn]; exact mul_pos (lt_of_lt_of_le (by positivity) lo1) K0
  have nd : val (aoN m y x) ≤ val (aoD m y x) := by
    rw [vn, vd]; exact mul_le_mul_of_nonneg_right mono K0.le
  have red := ao_red m fn fd np nd (by rw [vn, vd]; exact sm)
  have eQ : val (aoN m y x) / val (aoD m y x) =
      wordVal (aoWn y x).toNat / wordVal (aoWd y x).toNat := by
    rw [vn, vd, mul_div_mul_right _ _ K0.ne']
  rw [eQ] at red
  generalize hQ : wordVal (aoWn y x).toNat / wordVal (aoWd y x).toNat = Q at red
  have Qp : 0 < Q := by
    rw [← hQ]
    exact div_pos (lt_of_lt_of_le (by positivity) lo1) (lt_of_lt_of_le (by positivity) lo2)
  have Q1 : Q ≤ 1 := by
    rw [← hQ]; exact (div_le_one₀ (lt_of_lt_of_le (by positivity) lo2)).2 mono
  obtain ⟨T1, T2, T3, -⟩ := ao_atan Qp.le Q1
  have T0 : 0 ≤ arctan Q := arctan_nonneg.2 Qp.le
  have T79 : arctan Q ≤ 79 / 100 := T3.trans (by linarith only [pi_lt_d2])
  -- the sum
  have comb : ∃ th tl : Binary64, aoT m (aoN m y x) (aoD m y x) = (th, tl) ∧ Fin64 th ∧
      Fin64 tl ∧ |val th| ≤ 1 ∧ |val tl| ≤ arctan Q * (65 / 64) / 2 ^ 16 ∧
      ∃ e : ℝ, |val th + val tl - arctan Q| ≤ e ∧
        ((e = arctan Q * (65 / 64) / 2 ^ 63 ∧ 1 / 2 ^ 892 ≤ arctan Q) ∨
          ((aoSw y x = true ∨ aoNeg x = true) ∧ e ≤ 1 / 2 ^ 200)) := by
    rcases red with ⟨q, Qs, eT⟩ | ⟨-, Qlo, good⟩
    · have C : aoSw y x = true ∨ aoNeg x = true := by
        unfold aoBad at hb
        rw [ite_eq_left q] at hb
        by_contra c
        rw [ite_eq_right (fun h => c (.inl h)), ite_eq_right (fun h => c (.inr h))] at hb
        exact absurd hb (lt_irrefl _)
      obtain ⟨fz, vz⟩ := sp64_zero64
      refine ⟨_, _, eT, fz, fz, by rw [vz]; norm_num, by rw [vz, abs_zero]; positivity,
        arctan Q, ?_, .inr ⟨C, ?_⟩⟩
      · rw [vz, add_zero, zero_sub, abs_neg, abs_of_nonneg T0]
      · exact T2.trans (Qs.trans (by norm_num))
    · obtain ⟨f1, f2, e1, e2⟩ := good
      have small : arctan Q * (65 / 64) / 2 ^ 16 ≤ 1 / 2 ^ 16 := by linarith only [T79]
      have bh : |val (aoT m (aoN m y x) (aoD m y x)).1| ≤ 1 := by
        have a := abs_le.1 e1
        have b := abs_le.1 (e2.trans small)
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, T0, T79]
      have T892 : 1 / 2 ^ 892 ≤ arctan Q := by
        have : (1 : ℝ) / 2 ^ 892 = 1 / 2 ^ 891 / 2 := by norm_num
        linarith only [this, Qlo, T1]
      exact ⟨_, _, rfl, f1, f2, bh, e2, _, e1, .inl ⟨rfl, T892⟩⟩
  obtain ⟨th, tl, eT, ft, fl, hh, hl, e, et, good⟩ := comb
  have K2 := ao_comb m (aoSw y x) (aoNeg x) ft fl T0 T3 hh hl et good
  have eK : aoK2 m y x = aoComb m (aoSw y x) (aoNeg x) th tl := by
    unfold aoK2; rw [eT]
  rw [← eK] at K2
  -- the angle
  have neg : aoNeg x = true ↔ ¬ 0 < val x := by
    have hs := val_word_sign x fx
    have hw := toNatBits_lt64 x
    unfold aoNeg
    rw [decide_eq_true_eq, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, sp64_bits]
    constructor
    · intro h; exact not_lt.2 (hs.2.1 (by omega))
    · intro h
      by_contra c
      exact h (lt_of_le_of_ne (hs.1 (by omega)) (Ne.symm x0))
  have angle : aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan Q =
      if 0 < val x then arctan (|val y| / |val x|) else π - arctan (|val y| / |val x|) := by
    have X : 0 < |val x| := abs_pos.2 x0
    have Y : 0 < |val y| := abs_pos.2 y0
    have q : Q = if aoSw y x = true then |val x| / |val y| else |val y| / |val x| := by
      rw [← hQ, vx, vy]
      unfold aoWn aoWd
      split_ifs <;> rfl
    have c : aoC (aoSw y x) (aoNeg x) + aoS (aoSw y x) (aoNeg x) * arctan Q =
        if aoNeg x = true then π - arctan (|val y| / |val x|)
        else arctan (|val y| / |val x|) := by
      rw [q]
      unfold aoC aoS
      cases aoSw y x
      · cases aoNeg x
        · simp
        · simp [sub_eq_add_neg]
      · have inv : arctan (|val y| / |val x|) = π / 2 - arctan (|val x| / |val y|) := by
          rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos Y X), one_div_div]
        cases aoNeg x
        · simp only [↓reduceIte, Bool.false_eq_true]; rw [inv]; ring
        · simp only [↓reduceIte]; rw [inv]; ring
    rw [c]
    by_cases h : 0 < val x
    · rw [ite_eq_left h, ite_eq_right (fun n => neg.1 n h)]
    · rw [ite_eq_right h, ite_eq_left (neg.2 h)]
  rw [angle] at K2
  obtain ⟨f1, f2, es, el, lo, up⟩ := K2
  have at2 := Mathri.Real.atan2R_abs y0 x0
  generalize (if 0 < val x then arctan (|val y| / |val x|)
    else π - arctan (|val y| / |val x|)) = R at at2 es el lo up
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) lo
  -- the sign of `y`
  have sg : ∀ {r : Binary64}, Fin64 r → Fin64 (a64Sgn r y) ∧
      val (a64Sgn r y) = (if 0 < val y then 1 else -1) * val r := by
    intro r fr
    have hs := val_word_sign y fy
    rw [sp64_sgn]
    by_cases h : ExecFloat.Binary.toNatBits y < 2 ^ 63
    · have p : 0 < val y := lt_of_le_of_ne (hs.1 h) (Ne.symm y0)
      rw [ite_eq_left h, ite_eq_left p, one_mul]; exact ⟨fr, rfl⟩
    · have p : ¬ 0 < val y := not_lt.2 (hs.2.1 (by omega))
      rw [ite_eq_right h, ite_eq_right p, neg_one_mul]; exact ⟨neg_fin fr, val_neg fr⟩
  obtain ⟨g1, v1⟩ := sg f1
  obtain ⟨g2, v2⟩ := sg f2
  unfold aoBound aoHL
  rw [at2]
  have as : |(if 0 < val y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  have aR : |(if 0 < val y then (1 : ℝ) else -1) * R| = R := by
    rw [abs_mul, as, one_mul, abs_of_pos R0]
  rw [aR]
  refine ⟨g1, g2, ?_, ?_, lo, up⟩
  · dsimp only
    rw [v1, v2, ← mul_add, ← mul_sub, abs_mul, as, one_mul]; exact es
  · dsimp only
    rw [v2, abs_mul, as, one_mul]; exact el

/-! ## The endings -/

private theorem ao_fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {R : ℝ}
    {p : Binary64 × Binary64} (h : aoBound R p) :
    Fin64 (fixDD m p.1 p.2) ∧ |val (fixDD m p.1 p.2) - R| ≤ ulp R := by
  obtain ⟨fh, fl, e, el, v0, v1⟩ := h
  have t1 := abs_sub_abs_le_abs_sub R (val p.1 + val p.2)
  have t2 := abs_sub_abs_le_abs_sub (val p.1 + val p.2) R
  have t3 := abs_add_le (val p.1) (val p.2)
  have t4 := abs_sub_abs_le_abs_sub (val p.1) (-val p.2)
  rw [abs_sub_comm] at t1
  rw [abs_neg, sub_neg_eq_add] at t4
  have R0 : 0 ≤ |R| := abs_nonneg _
  have hlo : |R| / 2 ≤ |val p.1| := by linarith only [t1, t3, e, el, R0]
  have hhi : |val p.1| ≤ |R| * 2 := by linarith only [t2, t4, e, el, R0]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 893 := by norm_num
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have half : (1 : ℝ) / 2 ^ 893 = 1 / 2 ^ 892 / 2 := by norm_num
  exact fixDD_faithful hm fh fl (small.trans (by linarith only [hlo, v0, half]))
    ((hhi.trans (by linarith only [v1])).trans big) (by linarith only [el, hlo, R0])
    (small.trans (le_trans (by norm_num) v0))
    (e.trans (mul_le_mul_of_nonneg_right (by norm_num) R0))

private theorem ao_ziv (m : Mode) {R : ℝ} {p : Binary64 × Binary64} (h : aoBound R p) :
    zivDD m (ExecFloat.Binary.ofNatBits wAoE) p.1 p.2 =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m R (zivDD m (ExecFloat.Binary.ofNatBits wAoE) p.1 p.2) := by
  obtain ⟨fh, fl, e, el, v0, v1⟩ := h
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wAoE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAoE : Binary64) = 1 / 2 ^ 62 := by
    have := of_decodes (w := wAoE) (q := 1 / 2 ^ 62) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  exact zivDD_spec m fh fl fE vE (by norm_num) (B := 11 / 2 ^ 66) (by norm_num) (by norm_num) e
    (el.trans (by linarith only [abs_nonneg R])) (le_trans (by norm_num) v0)
    (v1.trans (by norm_num))

private theorem ao_nan :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
      true := by decide

/-- **`atan2` in a directed mode**: NaN, or within an ulp on finite nonzero `y`, `x`. -/
theorem aoF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary64) :
    ExecFloat.Binary.isNaN (aoF m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (aoF m y x) ∧
        |val (aoF m y x) - atan2R (val y) (val x)| ≤ ulp (atan2R (val y) (val x))) := by
  unfold aoF aoG
  by_cases ox : aoOk x = true
  swap
  · rw [ite_eq_right ox]; exact .inl ao_nan
  by_cases oy : aoOk y = true
  swap
  · rw [ite_eq_left ox, ite_eq_right oy]; exact .inl ao_nan
  by_cases hb : (aoBad m y x).toNat < (1#64).toNat
  swap
  · rw [ite_eq_left ox, ite_eq_left oy, ite_eq_right hb]; exact .inl ao_nan
  rw [ite_eq_left ox, ite_eq_left oy, ite_eq_left hb]
  obtain ⟨fx, x0, -⟩ := ao_ok ox
  obtain ⟨fy, y0, -⟩ := ao_ok oy
  exact .inr ⟨fy, fx, y0, x0, ao_fix hm (ao_hl m ox oy hb)⟩

/-- **`atan2` rounded in the mode**, or NaN. -/
theorem aoCR_spec (m : Mode) (y x : Binary64) :
    ExecFloat.Binary.isNaN (aoCR m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ IsRound m (atan2R (val y) (val x)) (aoCR m y x)) := by
  unfold aoCR aoG
  dsimp only
  by_cases ox : aoOk x = true
  swap
  · rw [ite_eq_right ox]; exact .inl ao_nan
  by_cases oy : aoOk y = true
  swap
  · rw [ite_eq_left ox, ite_eq_right oy]; exact .inl ao_nan
  by_cases hb : (aoBad m y x).toNat < (1#64).toNat
  swap
  · rw [ite_eq_left ox, ite_eq_left oy, ite_eq_right hb]; exact .inl ao_nan
  rw [ite_eq_left ox, ite_eq_left oy, ite_eq_left hb]
  obtain ⟨fx, -⟩ := ao_ok ox
  obtain ⟨fy, -⟩ := ao_ok oy
  rcases ao_ziv m (ao_hl m ox oy hb) with h | h
  · exact .inl (by rw [h]; exact ao_nan)
  · exact .inr ⟨fy, fx, h⟩

end Mathri.Atan2.F64.AnyMode
