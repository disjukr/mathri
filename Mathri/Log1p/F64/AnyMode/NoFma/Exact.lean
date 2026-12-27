/-
The exact results of `log2p1_in` (`exactIR`): the test on `c` and `u` fires exactly where
`1 + x` is a power of two.
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.In
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.EndsX
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The exact results fire. -/
noncomputable def Fired (m : Mode) (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigC m x)) &&& 0x7fffffffffffffff#64 |||
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigU m x)) &&& 0x000fffffffffffff#64 |||
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wExactTop.toNat then 0#64 else 1#64))).toNat < (1#64).toNat

noncomputable instance (m : Mode) (x : Binary64) : Decidable (Fired m x) := by unfold Fired; infer_instance

private theorem or_zero (a b c : BitVec 64) : (a ||| (b ||| c)).toNat < (1#64).toNat ↔
    a = 0#64 ∧ b = 0#64 ∧ c = 0#64 := by
  rw [show (1#64).toNat = 1 from rfl, Nat.lt_one_iff, ← BitVec.or_eq_zero_iff, ← BitVec.or_eq_zero_iff]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩

private theorem fired_iff (m : Mode) (x : Binary64) : Fired m x ↔
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigC m x)) &&& 0x7fffffffffffffff#64 = 0#64 ∧
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigU m x)) &&& 0x000fffffffffffff#64 = 0#64 ∧
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wExactTop.toNat := by
  unfold Fired
  rw [or_zero]
  refine and_congr_right' (and_congr_right' ?_)
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

private theorem one_val {x : Binary64} (hx : Fin64 x) (h : |val x| < 2 ^ (54 : ℤ)) :
    Fin64 (bigOne x) ∧ val (bigOne x) = 1 := by
  have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wHuge.toNat := by
    rw [ax_toNat, show wHuge.toNat = 1923 * 2 ^ 52 from rfl]
    by_contra k
    have := le_abs_of_ax hx (T := 1923) (by norm_num) (by norm_num) (by omega)
    rw [show (((1923 : ℕ) : ℤ) - 1023) = 900 by norm_num] at this
    have q : (2 : ℝ) ^ (54 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, q, h]
  rw [bigOne, ite_eq_left c]
  exact wOne64_spec

/-- A representable `1 + x` is `u`. -/
private theorem u_exact (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 2 ^ (54 : ℤ))
    (g : OnGrid (1 + val x)) : val (bigU m x) = 1 + val x := by
  obtain ⟨fo, vo⟩ := one_val hx h
  have big : |val x + val (bigOne x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vo]
    refine (abs_add_le _ _).trans ?_
    have q : (2 : ℝ) ^ (54 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) := by
      have a : (2 : ℝ) ^ (54 : ℤ) ≤ 2 ^ (1022 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have b : (1 : ℝ) ≤ 2 ^ (1022 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      linarith only [a, b]
    rw [abs_one]; linarith only [q, h]
  rw [bigU, (addM_spec m hx fo big).2, vo, add_comm]
  exact roundAtM_of_onGrid m g

/-- **Where the test fires**, `u = 1 + x`. -/
theorem u_of_fired (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 2 ^ 8 ≤ |val x|) (hf : Fired m x) : val (bigU m x) = 1 + val x := by
  obtain ⟨hc, -, hX⟩ := (fired_iff m x).1 hf
  have big : |val x| < 2 ^ (54 : ℤ) := by
    rw [ax_toNat] at hX
    have := abs_lt_of_ax hx (T := 1077) (by norm_num)
      (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 from hX)
    rwa [show (((1077 : ℕ) : ℤ) - 1023) = 54 by norm_num] at this
  obtain ⟨fu, ul, -, fc, hd, hcd⟩ := big_uc m hx h1 h2
  have c0 : val (bigC m x) = 0 := by
    have : ExecFloat.Binary.toNatBits (bigC m x) % 2 ^ 63 = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [ax_toNat] at this
    exact (zero_of_magword this).2
  rcases lt_or_ge (1 + val x) (1 / 2 ^ 6) with s | s
  · -- `1 + x` is representable
    refine u_exact m hx big ?_
    have half : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      have : val x < -(1 / 2) := by
        have q : (1 : ℝ) / 2 ^ 6 < 1 / 2 := by norm_num
        linarith only [s, q]
      rw [abs_of_neg (this.trans (by norm_num))]; linarith only [this]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-1) half
    rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hn
    have e : 1 + val x = ((2 ^ 53 + n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
      push_cast; rw [add_mul, ← hn]; norm_num
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have p53 : (0 : ℝ) < 2 ^ (-53 : ℤ) := two_zpow_pos _
    have v : ((2 ^ 53 + n : ℤ) : ℝ) = (1 + val x) * 2 ^ 53 := by
      rw [e, mul_assoc, show (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 by norm_num, mul_one]
    have a : (0 : ℝ) < ((2 ^ 53 + n : ℤ) : ℝ) := by
      rw [v]; exact mul_pos (by linarith only [h1]) (by positivity)
    have b : ((2 ^ 53 + n : ℤ) : ℝ) < 2 ^ 53 := by
      rw [v]
      have := mul_lt_mul_of_pos_right s (show (0 : ℝ) < 2 ^ 53 by positivity)
      have q : (1 : ℝ) / 2 ^ 6 * 2 ^ 53 ≤ 2 ^ 53 := by norm_num
      exact this.trans_le q
    have a' : (0 : ℤ) < 2 ^ 53 + n := by exact_mod_cast a
    have b' : (2 : ℤ) ^ 53 + n < 2 ^ 53 := by exact_mod_cast b
    rw [abs_of_pos a']; exact b'
  · set u := val (bigU m x) with hu
    set d := 1 + val x - u with hdd
    have u0 : 0 < u := lt_of_lt_of_le (by positivity) ul
    rw [c0, zero_div, zero_sub, abs_neg] at hcd
    have small : |d / u| ≤ 1 / 2 ^ 145 := by
      have a := abs_nonneg (d / u)
      have p : (1 : ℝ) / 2 ^ 146 * 2 ^ 52 / (2 ^ 52 - 1) ≤ 1 / 2 ^ 145 := by norm_num
      linarith only [hcd, p, a, show (1 : ℝ) / 2 ^ 146 * 2 ^ 52 / (2 ^ 52 - 1) =
        1 / 2 ^ 146 * (2 ^ 52 / (2 ^ 52 - 1)) by ring,
        show (1 : ℝ) / 2 ^ 145 = 2 * (1 / 2 ^ 146) by norm_num]
    have du : |d| ≤ 1 / 2 ^ 145 * u := by
      rwa [abs_div, abs_of_pos u0, div_le_iff₀ u0] at small
    have ub : u ≤ 2 ^ 56 := by
      have a := le_abs_self (-d)
      rw [abs_neg] at a
      have x54 : val x ≤ 2 ^ (54 : ℤ) := (le_abs_self _).trans big.le
      rw [show (2 : ℝ) ^ (54 : ℤ) = 2 ^ 54 by norm_num] at x54
      have q : (1 : ℝ) / 2 ^ 145 * u ≤ u / 2 := by
        rw [div_eq_mul_one_div u 2, mul_comm u]
        exact mul_le_mul_of_nonneg_right (by norm_num) u0.le
      have : u ≤ 1 + val x + |d| := by linarith only [a, hdd]
      linarith only [this, du, q, x54]
    have d90 : |d| < 2 ^ (-60 : ℤ) := by
      refine du.trans_lt ?_
      refine (mul_le_mul_of_nonneg_left ub (by positivity)).trans_lt ?_
      norm_num
    have ux : (2 : ℝ) ^ (-7 : ℤ) ≤ |u| := by
      rw [abs_of_pos u0, show (2 : ℝ) ^ (-7 : ℤ) = 1 / 2 ^ 7 by norm_num]
      by_contra c
      rw [not_le] at c
      have q : (1 : ℝ) / 2 ^ 145 * u ≤ 1 / 2 ^ 8 := by
        have := mul_le_mul_of_nonneg_left c.le (show (0 : ℝ) ≤ 1 / 2 ^ 145 by positivity)
        exact this.trans (by norm_num)
      have a := le_abs_self d
      have n : (1 : ℝ) / 2 ^ 7 + 1 / 2 ^ 8 < 1 / 2 ^ 6 := by norm_num
      linarith only [a, du, q, c, s, hdd, n]
    have x8 : (2 : ℝ) ^ (-8 : ℤ) ≤ |val x| := by
      rwa [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 2 ^ 8 by norm_num]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-8) x8
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fu) (-7) ux
    rw [show (-8 : ℤ) - 52 = -60 by norm_num] at hn
    rw [show (-7 : ℤ) - 52 = -59 by norm_num, ← hu] at hk
    have p60 : (0 : ℝ) < 2 ^ (-60 : ℤ) := two_zpow_pos _
    have e : d = ((2 ^ 60 + n - 2 * k : ℤ) : ℝ) * 2 ^ (-60 : ℤ) := by
      have a : (2 : ℝ) ^ 60 * 2 ^ (-60 : ℤ) = 1 := by norm_num
      have b : (2 : ℝ) ^ (-59 : ℤ) = 2 * 2 ^ (-60 : ℤ) := by norm_num
      rw [hdd, hn, hk, b]; push_cast
      linear_combination -a
    have z : (2 ^ 60 + n - 2 * k : ℤ) = 0 := by
      rw [e, abs_mul, abs_of_pos p60] at d90
      have := (mul_lt_iff_lt_one_left p60).1 d90
      rw [← Int.cast_abs] at this
      have : |(2 ^ 60 + n - 2 * k : ℤ)| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.1 this
    rw [z, Int.cast_zero, zero_mul] at e
    linarith only [e, hdd]

/-- **The exact result** where the test fires: the exponent of `u = 1 + x`. -/
theorem fired_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 2 ^ 8 ≤ |val x|) (hf : Fired m x) :
    let r := ExecFloat.Binary.sub
      (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigU m x)) >>> 52))
      (d64 0x408ff80000000000) m
    EnclX r r (Real.log (1 + val x) / Real.log 2) := by
  intro r
  have eu := u_of_fired m hx h1 h2 hf
  obtain ⟨-, hz, -⟩ := (fired_iff m x).1 hf
  obtain ⟨fu, ul, -⟩ := big_uc m hx h1 h2
  have u0 : 0 < val (bigU m x) := lt_of_lt_of_le (by positivity) ul
  have hn : LnaNorm (bigU m x) := by
    rw [lna_norm_iff]
    have hw := toNatBits_lt64 (bigU m x)
    have pos : ExecFloat.Binary.toNatBits (bigU m x) < 2 ^ 63 := by
      by_contra k
      obtain ⟨-, s2, -, -⟩ := val_word_sign _ fu
      exact absurd (s2 (by omega)) (not_le.2 u0)
    have fw := word_fin fu
    refine ⟨?_, by omega⟩
    by_contra k
    have a := abs_val_lt_of_word (x := bigU m x) (by omega)
    rw [abs_of_pos u0] at a
    have q : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 53 := by
      rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_le_of_lt (q.trans ul) a) (lt_irrefl _)
  obtain ⟨E, -, -, vu, fr, vr⟩ := lna_pow2 m hn hz (c := 0x408ff80000000000) (C := 1023)
    (by decide +kernel) (by norm_num)
  have v : val r = Real.log (1 + val x) / Real.log 2 := by
    change val (ExecFloat.Binary.sub _ _ _) = _
    have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [vr, ← eu, vu, Real.log_zpow, mul_div_cancel_right₀ _ l2]
    push_cast; ring
  rw [← v]
  exact enclX_self fr

/-- **A power of two `1 + x` fires.** -/
theorem fired_of_pow2 (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h2 : 1 / 2 ^ 8 ≤ |val x|) (hp : Pow2 x) : Fired m x := by
  obtain ⟨n, hn⟩ := hp
  have big : |val x| < 2 ^ (54 : ℤ) := by
    by_contra c
    rw [not_lt] at c
    have pos : 0 < val x := by
      by_contra k
      rw [abs_of_nonpos (not_lt.1 k)] at c
      have : (1 : ℝ) ≤ 2 ^ (54 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      linarith only [c, this, h1]
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) 54 c
    rw [show (54 : ℤ) - 52 = 2 by norm_num] at hk
    have n1 : 0 < n := by
      have : (2 : ℝ) ^ (0 : ℤ) < 2 ^ n := by rw [zpow_zero, ← hn]; linarith only [pos]
      exact (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 this
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le n1.le
    have j1 : j ≠ 0 := by omega
    rw [hk, hj, zpow_natCast, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at hn
    have hz : 1 + k * 4 = (2 : ℤ) ^ j := by exact_mod_cast hn
    have ev : (2 : ℤ) ∣ 2 ^ j := dvd_pow_self 2 j1
    omega
  have g : OnGrid (1 + val x) := by
    rw [hn]
    have l : -1074 ≤ n := by
      have half : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 + val x := by
        have q : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-53 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        refine q.trans ?_
        rcases lt_or_ge (val x) (-(1 / 2)) with s | s
        · have h : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
            rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_neg (s.trans (by norm_num))]
            linarith only [s]
          obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-1) h
          rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hk
          have e : 1 + val x = ((2 ^ 53 + k : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
            push_cast; rw [add_mul, ← hk]; norm_num
          have p53 : (0 : ℝ) < 2 ^ (-53 : ℤ) := two_zpow_pos _
          have pos : 0 < 1 + val x := by linarith only [h1]
          rw [e] at pos ⊢
          have a : (0 : ℝ) < ((2 ^ 53 + k : ℤ) : ℝ) := (mul_pos_iff_of_pos_right p53).1 pos
          have a' : (0 : ℤ) < 2 ^ 53 + k := by exact_mod_cast a
          have b : (1 : ℝ) ≤ ((2 ^ 53 + k : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 a'
          exact le_mul_of_one_le_left p53.le b
        · have : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by norm_num
          exact this.trans (by linarith only [s])
      rw [hn] at half
      exact (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 half
    simpa using onGrid_of_int 1 n (by norm_num) l
  have eu : val (bigU m x) = 1 + val x := u_exact m hx big g
  have nb : -53 ≤ n ∧ n ≤ 55 := by
    obtain ⟨-, ul, -⟩ := big_uc m hx h1 h2
    rw [eu, hn, show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num] at ul
    refine ⟨(zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 ul, ?_⟩
    have : (2 : ℝ) ^ n ≤ 2 ^ (55 : ℤ) := by
      rw [← hn, show (2 : ℝ) ^ (55 : ℤ) = 2 ^ (54 : ℤ) * 2 by
        rw [show (55 : ℤ) = 54 + 1 by norm_num, zpow_add_one₀ (by norm_num)]]
      have a := (le_abs_self (val x)).trans big.le
      have b : (1 : ℝ) ≤ 2 ^ (54 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      linarith only [a, b]
    exact (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 this
  obtain ⟨fu, -⟩ := big_uc m hx h1 h2
  obtain ⟨fo, vo⟩ := one_val hx big
  refine (fired_iff m x).2 ⟨?_, ?_, ?_⟩
  · have c0 : val (bigC m x) = 0 ∧ Fin64 (bigC m x) := by
      obtain ⟨-, -, -, fc, -⟩ := big_uc m hx h1 h2
      refine ⟨?_, fc⟩
      have two : ∀ {r : ℝ}, |r| ≤ 2 ^ (900 : ℤ) → |r| ≤ 2 ^ (1023 : ℤ) := fun h =>
        h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have small : ∀ {r : ℝ}, |r| ≤ 2 ^ (54 : ℤ) + 1 → |r| ≤ 2 ^ (900 : ℤ) := fun h => by
        refine h.trans ?_
        have a : (2 : ℝ) ^ (54 : ℤ) ≤ 2 ^ (899 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have b : (1 : ℝ) ≤ 2 ^ (899 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
        rw [show (900 : ℤ) = 899 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
        linarith only [a, b]
      have b54 : (1 : ℝ) ≤ 2 ^ (54 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      unfold bigC
      split_ifs with s
      · have s1 : |val x| < 1 := by
          rw [ax_toNat] at s
          have := abs_lt_of_ax hx (T := 1023) (by norm_num)
            (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 from s)
          rwa [show (((1023 : ℕ) : ℤ) - 1023) = 0 by norm_num, zpow_zero] at this
        have e : val (bigU m x) - val (bigOne x) = val x := by rw [eu, vo]; ring
        have i := subM_spec m fu fo (two (small (by rw [e]; linarith only [s1, b54])))
        rw [e, roundAtM_of_onGrid m (onGrid_val hx)] at i
        have o := subM_spec m hx i.1 (two (small (by
          rw [i.2, sub_self, abs_zero]; linarith only [b54])))
        rw [o.2, i.2, sub_self]
        exact roundAtM_of_onGrid m (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))
      · have e : val (bigU m x) - val x = 1 := by rw [eu]; ring
        have i := subM_spec m fu hx (two (small (by rw [e, abs_one]; linarith only [b54])))
        rw [e, roundAtM_of_onGrid m (by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num))] at i
        have o := subM_spec m fo i.1 (two (small (by
          rw [vo, i.2, sub_self, abs_zero]; linarith only [b54])))
        rw [o.2, vo, i.2, sub_self]
        exact roundAtM_of_onGrid m (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNat, word_zero c0.2 c0.1]; rfl
  · set F : ℕ := (n + 1023).toNat with hF
    have hF' : (F : ℤ) = n + 1023 := by omega
    have w := val_ofNatBits_normal false F 0 (by omega) (by omega) (by norm_num)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at w
    have vw : val (ExecFloat.Binary.ofNatBits (F * 2 ^ 52) : Binary64) = 2 ^ n := by
      rw [w.2, one_mul, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    have same : bigU m x = ExecFloat.Binary.ofNatBits (F * 2 ^ 52) :=
      lna_eq_of_val (by rw [vw, eu, hn]) (by rw [vw]; exact (two_zpow_pos n).ne')
    have lt : F * 2 ^ 52 < 2 ^ 64 := by omega
    rw [same, toNatBits_ofNatBits_lt _ lt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
      show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_mod_left]
    rfl
  · rw [ax_toNat, show wExactTop.toNat = 1077 * 2 ^ 52 from rfl]
    by_contra c
    have := le_abs_of_ax hx (T := 1077) (by norm_num) (by norm_num) (by omega)
    rw [show (((1077 : ℕ) : ℤ) - 1023) = 54 by norm_num] at this
    linarith only [this, big]

end Mathri.Log1p.AnyMode.NoFma
