/-
`cotpif` as MathriIR and its correctness, in round-to-nearest, with FMA or without:

    |x| < 2^24    t = x - K, K the nearest integer    exact
                  t = 0 (an integer)                  ±∞, the sign that of x and the parity of K
                  otherwise                           the kernel (`Mathri.Special.Cotpi.F32.kV`), rounded once
    otherwise     ±∞ of x's sign (even integers); NaN for infinities and NaN

At `x = n + 1/2` the kernel is `+0/t`, whose sign is that of `t = ±1/2`; `K` is even there.
-/
module

public import Mathri.Special.Cotpi.F32.Ker
public import Mathri.Special.Cotpi.Red
public import Mathri.F32.Word
public import Mathri.F32.Cmp
public import Mathri.F64.Cvt
import Mathri.Complex.Err
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F64.Class
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Cotpi.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.F64 (extF rndF d64 Fin64 val)
open Mathri.Special.Cotpi.Data

set_option exponentiation.threshold 2000

/-- `|x|`'s word. -/
abbrev aw (x : Binary32) : BitVec 32 := wordOf x &&& 0x7fffffff#32

/-- The word of a binary64. -/
abbrev w64 (t : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)

/-- `±∞` with the sign bit of `s`. -/
abbrev infS (s : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (s &&& 0x80000000#32 ||| 0x7f800000#32).toNat

/-- The model. -/
noncomputable def cF (b : Bool) (x : Binary32) : Binary32 :=
  if (aw x).toNat < (0x4b800000#32).toNat then
    if w64 (tOf (extF x)) <<< 1 = 0#64 then
      infS (wordOf x ^^^ (w64 (kfOf (extF x))).setWidth 32 <<< 31)
    else rndF (kV b (tOf (extF x)))
  else if (aw x).toNat < (0x7f800000#32).toNat then infS (wordOf x) else ExecFloat.Binary.ofNatBits 0x7fc00000

/-- `±∞` in the program. -/
def infIR {Γ : List Ty} (s : Exp Γ .u32) : Exp Γ .f32 :=
  .ofBits (.or (.and s (.word 0x80000000#32)) (.word 0x7f800000#32))

/-- The program. -/
def cFn (b : Bool) (name : String) : Fn1 := ⟨name,
  .let_ "a" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (v# 0) (.word 0x4b800000#32)) true)
    (.note (.rem "|x| < 2^24: t = x - K exactly, K the nearest integer, whose parity is the low bit of kf.") <|
    .let_ "X" (.ext (v# 1)) <|
    .let_ "kf" (.add64 (v# 0) (.f64 wSh)) <|
    .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSh))) <|
    -- [t, kf, X, a, x]
    .note (.rem "cot(pi*t) = (1/4 - t^2)*Q(t^2)/t; a zero of the sign of t at t = +-1/2, where K is even.") <|
    .let_ "y" (.rnd (kIR b)) <|
    .note (.rem "The poles: infinity by the sign of x and the parity of K.") <|
    .let_ "p" (infIR (.xor (.bits (v# 5)) (.shl (.trunc (.bits64 (v# 2))) 31))) <|
    .ite (.eq (.shl (.bits64 (v# 2)) 1) (.word 0#64)) (v# 0) (v# 1))
    (.note (.rem "Even integers, infinities and NaN.") <|
    .ite (.ult (v# 0) (.word 0x7f800000#32)) (.flag .divByZero (.ofBits (.word 0#32)) (infIR (.bits (v# 1))))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))⟩

theorem cFn_run (b : Bool) (name : String) (x : Binary32) : (cFn b name).run x = cF b x := by
  unfold cFn cF Fn1.run Exp.eval infIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (if_congr Iff.rfl rfl (congrArg rndF (kIR_eval b _ _))) (if_congr Iff.rfl rfl rfl)

private theorem w64_toNat (t : Binary64) : (w64 t).toNat = ExecFloat.Binary.toNatBits t := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F64.toNatBits_lt64 t)

private theorem w24 : Mathri.F32.wordAbs32 0x4b800000 = 2 ^ 24 := by
  unfold Mathri.F32.wordAbs32; norm_num

private theorem top_or (n : ℕ) (hn : n < 2) :
    ((BitVec.ofNat 32 n) <<< 31 ||| 0x7f800000#32).toNat = 0x7f800000 + n * 2 ^ 31 := by
  interval_cases n <;> decide

private theorem sign_top (s : BitVec 32) : s &&& 0x80000000#32 = (BitVec.ofNat 32 (s.toNat / 2 ^ 31)) <<< 31 := by
  have h := s.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_and,
    show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases (by omega : s.toNat / 2 ^ 31 = 0 ∨ s.toNat / 2 ^ 31 = 1) with e | e <;> rw [e] <;> decide

private theorem infS_word (s : BitVec 32) :
    ExecFloat.Binary.toNatBits (infS s) = 0x7f800000 + s.toNat / 2 ^ 31 * 2 ^ 31 := by
  have h := s.isLt
  rw [F32.toNatBits_ofNatBits32 _ (BitVec.isLt _), sign_top, top_or _ (by omega)]

private theorem xor_top (u v : BitVec 32) : (u ^^^ v <<< 31).toNat / 2 ^ 31 = (u.toNat / 2 ^ 31 + v.toNat) % 2 := by
  have hu := u.isLt
  have e2 : (v <<< 31).toNat / 2 ^ 31 = v.toNat % 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, e2, Nat.add_mod]
  rcases (by omega : u.toNat / 2 ^ 31 = 0 ∨ u.toNat / 2 ^ 31 = 1) with a | a <;>
    rcases (by omega : v.toNat % 2 = 0 ∨ v.toNat % 2 = 1) with c | c <;> rw [a, c] <;> decide

/-- A binary32 is a number of 24 bits, and so is its distance to the nearest integer. -/
private theorem b24 {x : Binary32} (hx : F32.Fin32 x) {K : ℤ} (h : |F32.val x - K| ≤ 1 / 2) :
    B24 (F32.val x - K) := by
  by_cases h0 : K = 0
  · obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
    exact ⟨n, e, by rw [h0, Int.cast_zero, sub_zero]; exact hv, hn.le, he⟩
  have k1 : (1 : ℝ) ≤ |(K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  have d1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |F32.val x| := by
    have := abs_sub_abs_le_abs_sub (K : ℝ) (F32.val x)
    rw [abs_sub_comm] at this; norm_num; linarith only [this, k1, h]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) d1
  norm_num at hn
  have e2 : F32.val x - K = ((n - K * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by rw [hn]; push_cast; norm_num; ring
  refine ⟨_, _, e2, ?_, by norm_num⟩
  have : |((n - K * 2 ^ 24 : ℤ) : ℝ)| ≤ 2 ^ 24 := by
    rw [e2, abs_mul, abs_of_pos (F32.two_zpow_pos _)] at h; norm_num at h ⊢; linarith only [h]
  exact_mod_cast this

private theorem cot_shift (x : ℝ) (K : ℤ) : cotpiR (x - K) = cotpiR x := by
  unfold cotpiR
  rw [mul_sub, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, mul_comm Real.pi (K : ℝ), Real.cos_sub_int_mul_pi,
    Real.sin_sub_int_mul_pi, mul_div_mul_left _ _ (by
      rcases Int.even_or_odd K with h | h <;> simp [h.neg_one_zpow])]

private theorem ax_lt {x : Binary32} : (aw x).toNat < (0x4b800000#32).toNat ↔
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by
  rw [F32.ax_toNat]; rfl

/-- The word of `t` is that of a zero exactly when `t` is one. -/
private theorem tz {t : Binary64} (ft : Fin64 t) : w64 t <<< 1 = 0#64 ↔ val t = 0 := by
  have e : w64 t <<< 1 = 0#64 ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w64_toNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact ⟨fun h => (F64.zero_of_magword h).2, fun h => F64.word_zero ft h⟩

/-- The reduction of a binary32 below `2^24`. -/
private theorem reds {x : Binary32} (hx : F32.Fin32 x) (h : (aw x).toNat < (0x4b800000#32).toNat) :
    ∃ K : ℤ, |F32.val x - K| ≤ 1 / 2 ∧ (|F32.val x - K| = 1 / 2 → Even K) ∧
      (ExecFloat.Binary.toNatBits (kfOf (extF x)) : ℤ) % 2 = K % 2 ∧ Fin64 (tOf (extF x)) ∧
      val (tOf (extF x)) = F32.val x - K := by
  obtain ⟨fe, ve⟩ := F64.ext_spec hx
  have c := (F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)).1 (ax_lt.1 h)
  rw [w24] at c
  have := red_spec fe (by rw [ve]; exact c.le.trans (by norm_num))
  rwa [ve] at this

/-- From `2^24` up the finite numbers are even integers. -/
private theorem big_int {x : Binary32} (hx : F32.Fin32 x) (h : ¬ (aw x).toNat < (0x4b800000#32).toNat) :
    ∃ m : ℤ, F32.val x = 2 * m := by
  have c := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
  rw [w24] at c
  have a : (2 : ℝ) ^ (24 : ℤ) ≤ |F32.val x| := by
    rw [ax_lt] at h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact_mod_cast (c.2.2 h).le
    · exact_mod_cast (c.2.1 h.symm).ge
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 a
  exact ⟨n, by rw [hn]; norm_num; ring⟩

private theorem half_word (b : Bool) : ∀ t ∈ ([0x3fe0000000000000, 0xbfe0000000000000] : List ℕ),
    ExecFloat.Binary.toNatBits (rndF (kV b (d64 t))) = t / 2 ^ 63 * 2 ^ 31 := by
  cases b <;> decide +kernel

/-- `±1/2` by its word. -/
private theorem half_of {t : Binary64} :
    (val t = 1 / 2 → t = d64 0x3fe0000000000000) ∧ (val t = -(1 / 2) → t = d64 0xbfe0000000000000) := by
  have k : ∀ {u : Binary64}, val t = val u → val t ≠ 0 → t = u := fun h h0 =>
    Configured.Family.toModel_injective (Model.eq_of_toReal_eq_of_nonzero h h0)
  have p := (F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)).2
  have q := (F64.of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)).2
  push_cast at p q
  exact ⟨fun h => k (h.trans p.symm) (by rw [h]; norm_num), fun h => k (h.trans q.symm) (by rw [h]; norm_num)⟩

/-- **The program is within one ulp of `cot(πx)`**, with the poles and the zeros of `Spec32`. -/
theorem cFn_spec (b : Bool) (name : String) : Spec32 (cFn b name).run 0 := by
  rw [show (cFn b name).run = cF b from funext (cFn_run b name)]
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · unfold cF
    split_ifs with h1 h2 h3
    · obtain ⟨K, -, -, -, ft, vt⟩ := reds hx h1
      rw [tz ft, vt] at h2
      exact absurd (by push_cast; linarith only [h2]) (hn (2 * K))
    · obtain ⟨K, k1, -, -, ft, vt⟩ := reds hx h1
      rw [tz ft, vt] at h2
      have h12 : |F32.val x - K| < 1 / 2 := by
        refine lt_of_le_of_ne k1 fun h => ?_
        rcases abs_choice (F32.val x - K) with e | e <;> rw [e] at h
        · exact hn (2 * K + 1) (by push_cast; linarith only [h])
        · exact hn (2 * K - 1) (by push_cast; linarith only [h])
      obtain ⟨fk, ek⟩ := kV_err b ft (by rw [vt]; exact b24 hx k1) (by rw [vt]; exact h2) (by rw [vt]; exact h12)
      rw [vt, cot_shift] at ek
      exact Mathri.Complex.close32_rnd fk (ek.trans (le_add_of_nonneg_right (F64.two_zpow_pos _).le))
    · obtain ⟨m, hm⟩ := big_int hx h1
      exact absurd (by rw [hm]; push_cast; ring) (hn (4 * m))
    · have := F32.word_fin hx
      rw [F32.ax_toNat] at h3; exact absurd this h3
  · unfold cF
    split_ifs with h1 h2 h3
    · obtain ⟨K, k1, -, kw, ft, vt⟩ := reds hx h1
      rw [tz ft, vt, hn] at h2
      have : n = K := by exact_mod_cast sub_eq_zero.1 h2
      rw [infS_word, xor_top, F32.wordOf_toNat, BitVec.toNat_setWidth, w64_toNat]
      subst this
      have := F32.bits32_lt x
      omega
    · obtain ⟨K, k1, -, -, ft, vt⟩ := reds hx h1
      rw [tz ft, vt, hn] at h2
      rw [hn] at k1
      have k2 : |((n - K : ℤ) : ℝ)| < 1 := by push_cast; exact k1.trans_lt (by norm_num)
      have : |n - K| < 1 := by exact_mod_cast k2
      have : n = K := by rw [abs_lt] at this; omega
      exact absurd (by rw [this]; ring) h2
    · obtain ⟨m, hm⟩ := big_int hx h1
      have e : n = 2 * m := by rw [hn] at hm; exact_mod_cast hm
      rw [infS_word, F32.wordOf_toNat]
      have := F32.bits32_lt x
      omega
    · have := F32.word_fin hx
      rw [F32.ax_toNat] at h3; exact absurd this h3
  · unfold cF
    split_ifs with h1 h2 h3
    · obtain ⟨K, k1, -, kw, ft, vt⟩ := reds hx h1
      rw [tz ft, vt, hn] at h2
      have : ((2 * n + 1 : ℤ) : ℝ) = ((2 * K : ℤ) : ℝ) := by push_cast; linarith only [h2]
      have : 2 * n + 1 = 2 * K := by exact_mod_cast this
      omega
    · obtain ⟨K, k1, ke, -, ft, vt⟩ := reds hx h1
      rw [hn] at vt k1 ke
      have k2 : -1 ≤ ((n - K : ℤ) : ℝ) ∧ ((n - K : ℤ) : ℝ) ≤ 0 := by
        rw [abs_le] at k1; push_cast; constructor <;> linarith only [k1.1, k1.2]
      have k3 : -1 ≤ n - K ∧ n - K ≤ 0 := by exact_mod_cast k2
      rcases (by omega : n = K ∨ n = K - 1) with e | e
      · have v : val (tOf (extF x)) = 1 / 2 := by rw [vt, e]; ring
        have ev := ke (by rw [e]; norm_num)
        rw [half_of.1 v, half_word b _ (by simp)]
        obtain ⟨r, hr⟩ := ev
        have en : n.natAbs % 2 = 0 := by clear * - e hr; omega
        rw [en]; norm_num
      · have v : val (tOf (extF x)) = -(1 / 2) := by rw [vt, e]; push_cast; ring
        have ev := ke (by rw [e]; push_cast; rw [show (K : ℝ) - 1 + 1 / 2 - K = -(1 / 2) by ring]; norm_num)
        rw [half_of.2 v, half_word b _ (by simp)]
        obtain ⟨r, hr⟩ := ev
        have en : n.natAbs % 2 = 1 := by clear * - e hr; omega
        rw [en]; norm_num
    · obtain ⟨m, hm⟩ := big_int hx h1
      have : ((2 * n + 1 : ℤ) : ℝ) = ((4 * m : ℤ) : ℝ) := by push_cast; linarith only [hm, hn]
      have : 2 * n + 1 = 4 * m := by exact_mod_cast this
      omega
    · have := F32.word_fin hx
      rw [F32.ax_toNat] at h3; exact absurd this h3
  · have h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun h => hx (F32.fin_of_magword h)
    unfold cF
    rw [ite_eq_right (by rw [ax_lt]; omega), ite_eq_right (by rw [F32.ax_toNat]; exact h)]
    decide +kernel

end Mathri.Special.Cotpi.F32
