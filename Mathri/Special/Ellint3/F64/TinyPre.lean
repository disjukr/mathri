/-
The scaling of `tiny`: `ν = ν₁·4^q` with `1 ≤ |ν₁| < 4`, `φ·2^q`, and where that is `2^64` or more, that times `2^-s` in `[2^63, 2^64)`.
All of it is exact.
-/
module

public import Mathri.Special.CompEllint3.F64.Num
import Mathri.Special.F64.RootScale
import Mathri.F64.Bits
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW)
open Mathri.Special.RootFaithful (onGrid_scale_down onGrid_scale_up scale_exact)

set_option exponentiation.threshold 2000

/-- The exponent field. -/
def xf (x : Binary64) : BitVec 64 := (bw x >>> 52) &&& 0x7ff#64

/-- `2^(e - 1023)`. -/
def xp (e : BitVec 64) : Binary64 := ofW (e <<< 52)

theorem xp_ok {e : BitVec 64} (h0 : 1 ≤ e.toNat) (h1 : e.toNat ≤ 2046) : Fin64 (xp e) ∧ val (xp e) = 2 ^ ((e.toNat : ℤ) - 1023) := by
  have t : (e <<< 52).toNat = e.toNat * 2 ^ 52 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have K := val_ofNatBits_normal false e.toNat 0 (by omega) (by omega) (by norm_num)
  simp only [Bool.false_eq_true, ite_false, zero_add, add_zero, one_mul] at K
  unfold xp ofW
  rw [t]
  refine ⟨K.1, ?_⟩
  rw [K.2, show ((e.toNat : ℤ) - 1023) = 52 + ((e.toNat : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]; norm_num

/-- The field and the size. -/
theorem xf_ok {x : Binary64} (fx : Fin64 x) (h : 1 / 2 ^ 1000 ≤ |val x|) :
    1 ≤ (xf x).toNat ∧ (xf x).toNat ≤ 2046 ∧ (2 : ℝ) ^ (((xf x).toNat : ℤ) - 1023) ≤ |val x| ∧ |val x| < 2 ^ (((xf x).toNat : ℤ) - 1022) := by
  have hlt := toNatBits_lt64 x
  have hb := Mathri.Special.CompEllint3.F64.bw_toNat x
  have t : (xf x).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by
    unfold xf
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hb, show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have n0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra q
    have a := h.trans_lt (abs_val_lt_of_word (not_le.1 q))
    refine absurd a (not_lt.2 ?_)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f := (fin_iff_word64 x).1 fx
  have e : (ExecFloat.Binary.toNatBits x % 2 ^ 63) / 2 ^ 52 = (xf x).toNat := by rw [t]; omega
  have w := wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  have p := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le w.1
  have v : |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [val_word fx n0, abs_mul, abs_of_pos p]
    split_ifs <;> simp
  rw [e, ← v] at w
  exact ⟨by rw [t]; omega, by rw [t]; omega, w⟩

/-- `ν₁`, `φ` scaled, and what the result is to be multiplied by. -/
def tPre (n x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let q := (xf n - 1023#64) >>> 1
  let i := xp (1023#64 - q)
  let X := x * xp (1023#64 + q)
  let d := xp (1023#64 - (xf X - 1086#64))
  if X < d64 0x43f0000000000000 then (n * i * i, X, i) else (n * i * i, X * d, if d64 0 < n then i * d else i)

private theorem z_neg (q : ℕ) : (2 : ℝ) ^ (-(q : ℤ)) = 1 / 2 ^ q := by rw [zpow_neg, zpow_natCast, one_div]

private theorem z_big : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := zpow_natCast 2 1000

private theorem w64 : Fin64 (d64 0x43f0000000000000) ∧ val (d64 0x43f0000000000000) = 2 ^ 64 := by
  have K := val_ofNatBits_normal false 1087 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at K ⊢; exact K

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have t : ExecFloat.Binary.toNatBits (d64 0) = 0 := toNatBits_ofNatBits64 0 (by norm_num)
  have f : Fin64 (d64 0) := (fin_iff_word64 _).2 (by rw [t]; norm_num)
  exact ⟨f, (val_word_sign _ f).2.2.2 (by rw [t]; norm_num)⟩

/-- The exponent of `ν`. -/
private theorem pre_q {n : Binary64} (fn : Fin64 n) (hn : 1024 ≤ |val n|) :
    ∃ q : ℕ, q ≤ 511 ∧ ((xf n - 1023#64) >>> 1).toNat = q ∧ (4 : ℝ) ^ q ≤ |val n| ∧ |val n| < 4 * 4 ^ q := by
  obtain ⟨-, e1, e2, e3⟩ := xf_ok fn (le_trans (by norm_num) hn)
  have e0 : 1033 ≤ (xf n).toNat := by
    have : (2 : ℝ) ^ (10 : ℤ) < 2 ^ (((xf n).toNat : ℤ) - 1022) := lt_of_le_of_lt (by norm_num; exact hn) e3
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  refine ⟨((xf n).toNat - 1023) / 2, by omega, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, show (1023#64).toNat = 1023 from rfl]; omega
  · refine le_trans ?_ e2
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · refine lt_of_lt_of_le e3 ?_
    rw [← pow_succ', show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)

/-- `n·4^-q`. -/
private theorem pre_n {n i : Binary64} {q : ℕ} (fn : Fin64 n) (fi : Fin64 i) (vi : val i = 2 ^ (-(q : ℤ))) (q1 : q ≤ 511) (n1 : (4 : ℝ) ^ q ≤ |val n|)
    (n2 : |val n| < 4 * 4 ^ q) : Fin64 (n * i * i) ∧ val (n * i * i) = val n / 4 ^ q := by
  have P4 : (0 : ℝ) < 4 ^ q := by positivity
  have P2 : (0 : ℝ) < 2 ^ q := by positivity
  have P3 : (2 : ℝ) ^ q ≤ 2 ^ 511 := pow_le_pow_right₀ (by norm_num) q1
  have e4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  have z4 : (2 : ℝ) ^ ((2 * q : ℕ) : ℤ) = 4 ^ q := by rw [zpow_natCast, pow_mul]; norm_num
  have ab : ∀ v : ℝ, |v * (1 / 2 ^ q)| = |v| / 2 ^ q := fun v => by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ q), mul_one_div]
  obtain ⟨f1, v1⟩ := scale_exact fn fi vi (onGrid_scale_down (k := ((2 * q : ℕ) : ℤ)) (onGrid_val fn) (by rw [z4]; exact n1) (by push_cast; omega)) (by
    rw [z_neg, ab, div_le_iff₀ P2, z_big]
    refine n2.le.trans ?_
    rw [e4, show 4 * ((2 : ℝ) ^ q * 2 ^ q) = 4 * 2 ^ q * 2 ^ q by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left P3 (by norm_num)).trans (by norm_num)) P2.le)
  rw [z_neg] at v1
  have v1' : |val (n * i)| = |val n| / 2 ^ q := by rw [v1, ab]
  obtain ⟨f2, v2⟩ := scale_exact f1 fi vi (onGrid_scale_down (k := (q : ℤ)) (onGrid_val f1) (by
      rw [v1', zpow_natCast, le_div_iff₀ P2, ← e4]; exact n1) (by omega)) (by
    rw [z_neg, ab, v1', div_div, ← e4, div_le_iff₀ P4, z_big]
    exact n2.le.trans (mul_le_mul_of_nonneg_right (by norm_num) P4.le))
  exact ⟨f2, by rw [v2, v1, z_neg, e4]; field_simp⟩

/-- `X·2^-s`. -/
private theorem pre_s {X : Binary64} (fX : Fin64 X) (c : 2 ^ 64 ≤ val X) (h : val X ≤ 2 ^ 485) :
    ∃ s : ℕ, s ≤ 450 ∧ Fin64 (xp (1023#64 - (xf X - 1086#64))) ∧ val (xp (1023#64 - (xf X - 1086#64))) = 2 ^ (-(s : ℤ)) ∧
      Fin64 (X * xp (1023#64 - (xf X - 1086#64))) ∧ val (X * xp (1023#64 - (xf X - 1086#64))) = val X / 2 ^ s ∧ 2 ^ 63 ≤ val X / 2 ^ s ∧ val X / 2 ^ s ≤ 2 ^ 64 := by
  have Xp : 0 < val X := lt_of_lt_of_le (by positivity) c
  obtain ⟨-, g1, g2, g3⟩ := xf_ok fX (by rw [abs_of_pos Xp]; exact le_trans (by norm_num) c)
  rw [abs_of_pos Xp] at g2 g3
  have g0 : 1087 ≤ (xf X).toNat := by
    have : (2 : ℝ) ^ (64 : ℤ) < 2 ^ (((xf X).toNat : ℤ) - 1022) := lt_of_le_of_lt ((zpow_natCast 2 64).le.trans c) g3
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  have g4 : (xf X).toNat ≤ 1508 := by
    have : (2 : ℝ) ^ (((xf X).toNat : ℤ) - 1023) ≤ 2 ^ (485 : ℤ) := g2.trans (h.trans (zpow_natCast 2 485).symm.le)
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (xf X).toNat = 1086 + s := ⟨(xf X).toNat - 1086, by omega⟩
  have ts : (1023#64 - (xf X - 1086#64)).toNat = 1023 - s := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, show (1023#64).toNat = 1023 from rfl, show (1086#64).toNat = 1086 from rfl]; omega
  obtain ⟨fd, vd⟩ := xp_ok (e := 1023#64 - (xf X - 1086#64)) (by omega) (by omega)
  rw [ts, show (((1023 - s : ℕ) : ℤ) - 1023) = -(s : ℤ) by omega] at vd
  generalize xp (1023#64 - (xf X - 1086#64)) = d at *
  have S0 : (0 : ℝ) < 2 ^ s := by positivity
  rw [show (((xf X).toNat : ℤ) - 1023) = ((63 + s : ℕ) : ℤ) by omega, zpow_natCast, pow_add] at g2
  rw [show (((xf X).toNat : ℤ) - 1022) = ((64 + s : ℕ) : ℤ) by omega, zpow_natCast, pow_add] at g3
  have h1 : 2 ^ 63 ≤ val X / 2 ^ s := (le_div_iff₀ S0).2 g2
  have h2 : val X / 2 ^ s ≤ 2 ^ 64 := (div_le_iff₀ S0).2 g3.le
  obtain ⟨fY, vY⟩ := scale_exact fX fd vd (onGrid_scale_down (k := 0) (onGrid_val fX) (by
      rw [abs_of_pos Xp, zpow_zero]; exact le_trans (by norm_num) c) (by omega)) (by
    rw [z_neg, mul_one_div, abs_of_pos (by positivity), z_big]; exact h2.trans (by norm_num))
  rw [z_neg, mul_one_div] at vY
  exact ⟨s, by omega, fd, vd, fY, vY, h1, h2⟩

/-- **The scaling.** -/
theorem tPre_ok {n x : Binary64} (fn : Fin64 n) (fx : Fin64 x) (hn : 1024 ≤ |val n|) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) :
    ∃ q s : ℕ, q ≤ 511 ∧ s ≤ 450 ∧ Fin64 (tPre n x).1 ∧ Fin64 (tPre n x).2.1 ∧ Fin64 (tPre n x).2.2 ∧
      val (tPre n x).1 = val n / 4 ^ q ∧ 1 ≤ |val (tPre n x).1| ∧ |val (tPre n x).1| < 4 ∧
      val (tPre n x).2.1 = val x * 2 ^ q / 2 ^ s ∧ 1 / 2 ^ 30 ≤ val (tPre n x).2.1 ∧ val (tPre n x).2.1 ≤ 2 ^ 64 ∧ (s = 0 ∨ 2 ^ 63 ≤ val (tPre n x).2.1) ∧
      val (tPre n x).2.2 = if 0 < val n then 1 / 2 ^ q / 2 ^ s else 1 / 2 ^ q := by
  obtain ⟨q, q1, tq, n1, n2⟩ := pre_q fn hn
  unfold tPre
  dsimp only
  generalize (xf n - 1023#64) >>> 1 = Q at *
  have ti : (1023#64 - Q).toNat = 1023 - q := by rw [BitVec.toNat_sub, show (1023#64).toNat = 1023 from rfl, tq]; omega
  have tu : (1023#64 + Q).toNat = 1023 + q := by rw [BitVec.toNat_add, show (1023#64).toNat = 1023 from rfl, tq]; omega
  obtain ⟨fi, vi⟩ := xp_ok (e := 1023#64 - Q) (by omega) (by omega)
  obtain ⟨fu, vu⟩ := xp_ok (e := 1023#64 + Q) (by omega) (by omega)
  rw [ti, show (((1023 - q : ℕ) : ℤ) - 1023) = -(q : ℤ) by omega] at vi
  rw [tu, show (((1023 + q : ℕ) : ℤ) - 1023) = (q : ℤ) by omega] at vu
  have P4 : (0 : ℝ) < 4 ^ q := by positivity
  have P2 : (0 : ℝ) < 2 ^ q := by positivity
  have P1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have P3 : (2 : ℝ) ^ q ≤ 2 ^ 511 := pow_le_pow_right₀ (by norm_num) q1
  have e4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  obtain ⟨f2, v2⟩ := pre_n fn fi vi q1 n1 n2
  have b1 : 1 ≤ |val n / 4 ^ q| := by rw [abs_div, abs_of_pos P4, le_div_iff₀ P4, one_mul]; exact n1
  have b2 : |val n / 4 ^ q| < 4 := by rw [abs_div, abs_of_pos P4, div_lt_iff₀ P4]; exact n2
  have X1 : val x * 2 ^ q ≤ 2 ^ 485 := (mul_le_mul x1 P3 P2.le (by positivity)).trans (by norm_num)
  have X0 : 0 < val x * 2 ^ q := by positivity
  obtain ⟨fX, vX⟩ := scale_exact fx fu vu (onGrid_scale_up (onGrid_val fx) (by omega)) (by
    rw [zpow_natCast, abs_of_pos X0, z_big]; exact X1.trans (by norm_num))
  rw [zpow_natCast] at vX
  have X2 : 1 / 2 ^ 30 ≤ val x * 2 ^ q := by
    refine le_of_sq_le_sq ?_ X0.le
    have : |val n / 4 ^ q| * (val x * 2 ^ q) ^ 2 = |val n| * val x ^ 2 := by rw [abs_div, abs_of_pos P4, e4]; field_simp
    have k := mul_le_mul_of_nonneg_right b2.le (sq_nonneg (val x * 2 ^ q))
    norm_num at h ⊢; linarith only [h, this, k]
  generalize x * xp (1023#64 + Q) = X at *
  generalize xp (1023#64 - Q) = i at *
  by_cases c : X < d64 0x43f0000000000000
  · rw [ite_eq_left c]
    have c' := (lt_iff fX w64.1).1 c
    rw [w64.2] at c'
    refine ⟨q, 0, q1, by norm_num, f2, fX, fi, v2, by rw [v2]; exact b1, by rw [v2]; exact b2, by rw [vX]; simp, by rw [vX]; exact X2, c'.le, .inl rfl, ?_⟩
    rw [vi, z_neg]; simp
  · rw [ite_eq_right c]
    have c' : 2 ^ 64 ≤ val X := by have := mt (lt_iff fX w64.1).2 c; rw [w64.2] at this; exact not_lt.1 this
    obtain ⟨s, s1, fd, vd, fY, vY, h1, h2⟩ := pre_s fX c' (by rw [vX]; exact X1)
    generalize xp (1023#64 - (xf X - 1086#64)) = d at *
    have S0 : (0 : ℝ) < 2 ^ s := by positivity
    obtain ⟨fj, vj⟩ := scale_exact fi fd vd (onGrid_scale_down (k := -(q : ℤ)) (onGrid_val fi) (by
        rw [vi, abs_of_pos (by positivity)]) (by omega)) (by
      rw [vi, z_neg, z_neg, abs_of_pos (by positivity), z_big]
      exact (mul_le_mul (div_le_one_of_le₀ P1 P2.le) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) S0.le) (by positivity) zero_le_one).trans (by norm_num))
    have p0 : (d64 0 < n) ↔ 0 < val n := by rw [lt_iff w0.1 fn, w0.2]
    refine ⟨q, s, q1, s1, f2, fY, ?_, v2, by rw [v2]; exact b1, by rw [v2]; exact b2, by rw [vY, vX], by rw [vY]; exact le_trans (by norm_num) h1,
      by rw [vY]; exact h2, .inr (by rw [vY]; exact h1), ?_⟩
    · split_ifs
      · exact fj
      · exact fi
    · by_cases p : 0 < val n
      · rw [ite_eq_left p, ite_eq_left (p0.2 p), vj, vi, z_neg, z_neg]; ring
      · rw [ite_eq_right p, ite_eq_right (mt p0.1 p), vi, z_neg]

end Mathri.Special.Ellint3.F64
