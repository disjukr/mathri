/-
Outside the domain of the kernel of `tgamma` without FMA (`armIR`): below `2^-110`, but for a power
of two, `Γ(x) ∈ [1/x - 2, 1/x)` and both roundings of `1/x` are at least `2` away from `1/x`, so
`Γ(x)` rounds as `1/x` in every directed mode (`tiny_spec`); from `256` on, `Γ(x) ≥ 2^1024`
(`over_spec`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Fn
public import Mathri.Tgamma.Spec
public import Mathri.F64.Directed
public import Mathri.F64.Interval
import Mathri.Tgamma.F64.CR.Bounds
import Mathri.Real.GammaBounds
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Ovf
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.IR
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-! ## Roundings between the two roundings of `w` -/

private theorem rd_le (z : ℝ) : Model.roundAt fmt z .down ≤ z :=
  (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1

private theorem le_ru (z : ℝ) : z ≤ Model.roundAt fmt z .up :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1

private theorem le_rd {z G : ℝ} (hG : OnGrid G) (h : G ≤ z) : G ≤ Model.roundAt fmt z .down :=
  (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.2 G ((onGrid_iff _).2 hG) h

private theorem ru_le {z G : ℝ} (hG : OnGrid G) (h : z ≤ G) : Model.roundAt fmt z .up ≤ G :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.2 G ((onGrid_iff _).2 hG) h

private theorem rd_grid (z : ℝ) : OnGrid (Model.roundAt fmt z .down) :=
  (onGrid_iff _).1 (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1

private theorem ru_grid (z : ℝ) : OnGrid (Model.roundAt fmt z .up) :=
  (onGrid_iff _).1 (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1

/-- No binary64 lies strictly between the two roundings of `w`. -/
theorem no_grid_between {w f : ℝ} (hf : OnGrid f) (h1 : Model.roundAt fmt w .down < f)
    (h2 : f < Model.roundAt fmt w .up) : False := by
  rcases le_total f w with h | h
  · exact absurd (le_rd hf h) (not_le.2 h1)
  · exact absurd (ru_le hf h) (not_le.2 h2)

private theorem rd_between {w G : ℝ} (h1 : Model.roundAt fmt w .down ≤ G)
    (h2 : G < Model.roundAt fmt w .up) : Model.roundAt fmt G .down = Model.roundAt fmt w .down := by
  have a := le_rd (rd_grid w) h1
  refine le_antisymm (le_of_not_gt fun c => ?_) a
  exact no_grid_between (rd_grid G) c ((rd_le G).trans_lt h2)

private theorem ru_between {w G : ℝ} (h1 : Model.roundAt fmt w .down < G)
    (h2 : G ≤ Model.roundAt fmt w .up) : Model.roundAt fmt G .up = Model.roundAt fmt w .up := by
  have a := ru_le (ru_grid w) h2
  refine le_antisymm a (le_of_not_gt fun c => ?_)
  exact no_grid_between (ru_grid G) (h1.trans_le (le_ru G)) c

private theorem rz_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Model.roundAt fmt z .towardZero = Model.roundAt fmt z .down := by
  have h1 := (round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz
  rw [show Model.roundAt fmt z .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound z from rfl]
  exact le_antisymm (le_rd ((onGrid_iff _).1 h1.1) h1.2.1)
    (h1.2.2 _ ((onGrid_iff _).2 (rd_grid z)) (rd_le z))

/-- In a directed mode, `G` between the two roundings of `w`, on its side of zero, rounds as `w`. -/
private theorem round_between {w G : ℝ} {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (h1 : Model.roundAt fmt w .down < G) (h2 : G < Model.roundAt fmt w .up)
    (hs : 0 < w ∧ 0 < G ∨ w < 0 ∧ G < 0) :
    Model.roundAt fmt G m = Model.roundAt fmt w m := by
  have d := rd_between h1.le h2
  have u := ru_between h1 h2.le
  rcases hm with rfl | rfl | rfl
  · exact d
  · exact u
  · show Model.roundAt fmt G .towardZero = Model.roundAt fmt w .towardZero
    rcases hs with ⟨hw, hG⟩ | ⟨hw, hG⟩
    · rw [rz_nonneg hG.le, rz_nonneg hw.le, d]
    · have n : ∀ z : ℝ, z < 0 →
          Model.roundAt fmt z .towardZero = Model.roundAt fmt z .up := by
        intro z hz
        have a := Model.roundAt_neg fmt (-z) .towardZero
        have b := Model.roundAt_neg fmt (-z) .up
        rw [neg_neg] at a b
        rw [show Model.IEEERoundingMode.negate .towardZero = .towardZero from rfl] at a
        rw [show Model.IEEERoundingMode.negate .up = .down from rfl] at b
        rw [a, b, rz_nonneg (by linarith only [hz])]
      rw [n G hG, n w hw, u]

/-! ## `1/x` below `2^-110` -/

/-- `2^105/M` is at least `1/M` away from the integers for `2^52 < M < 2^53`. -/
private theorem fract_ge {M : ℕ} (h1 : 2 ^ 52 < M) (h2 : M < 2 ^ 53) :
    (⌊(2 ^ 105 : ℝ) / M⌋ : ℝ) + 1 / M ≤ 2 ^ 105 / M ∧
      (2 ^ 105 : ℝ) / M + 1 / M ≤ ⌈(2 ^ 105 : ℝ) / M⌉ := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr : 2 ^ 105 % M ≠ 0 := by
    intro h
    have d : M ∣ 2 ^ 105 := Nat.dvd_of_mod_eq_zero h
    obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
    rw [e] at h1 h2
    have a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
    have b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    omega
  have hd := Nat.div_add_mod (2 ^ 105) M
  have hm := Nat.mod_lt (2 ^ 105) (show 0 < M by omega)
  set q := 2 ^ 105 / M
  set r := 2 ^ 105 % M
  have e : (2 ^ 105 : ℝ) = M * q + r := by exact_mod_cast hd.symm
  have e' : (2 ^ 105 : ℝ) / M = q + r / M := by rw [e]; field_simp
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
  have r2 : (r : ℝ) + 1 ≤ M := by exact_mod_cast (show r + 1 ≤ M by omega)
  have a : 1 / (M : ℝ) ≤ r / M := div_le_div_of_nonneg_right r1 hM.le
  have b : r / (M : ℝ) + 1 / M ≤ 1 := by
    rw [← add_div, div_le_one hM]; exact r2
  have a0 : (0 : ℝ) < 1 / M := by positivity
  have fl : ⌊(2 ^ 105 : ℝ) / M⌋ = q := by
    rw [Int.floor_eq_iff, e']; push_cast
    constructor <;> linarith only [a, b, a0]
  have cl : ⌈(2 ^ 105 : ℝ) / M⌉ = q + 1 := by
    rw [Int.ceil_eq_iff, e']; push_cast
    constructor <;> linarith only [a, b, a0]
  rw [fl, cl, e']; push_cast
  constructor <;> linarith only [a, b]

/-- The two roundings of `w = 2^-k/M` are `3` or more away from it. -/
private theorem gap {M : ℕ} (h1 : 2 ^ 52 < M) (h2 : M < 2 ^ 53) {k : ℤ} (hk : k ≤ -163) :
    Model.roundAt fmt ((2 : ℝ) ^ (-k) / M) .down ≤ (2 : ℝ) ^ (-k) / M - 3 ∧
      (2 : ℝ) ^ (-k) / M + 3 ≤ Model.roundAt fmt ((2 : ℝ) ^ (-k) / M) .up := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have M1 : (2 : ℝ) ^ 52 < M := by exact_mod_cast h1
  have M2 : (M : ℝ) < 2 ^ 53 := by exact_mod_cast h2
  set w : ℝ := (2 : ℝ) ^ (-k) / M with hw
  have w0 : 0 < w := div_pos (two_zpow_pos _) hM
  have c : ℤ := -k - 105
  have es : w * (2 : ℝ) ^ (-(-k - 105)) = 2 ^ 105 / M := by
    rw [hw, div_mul_eq_mul_div, ← zpow_add₀ (by norm_num)]
    congr 1
    rw [show -k + -(-k - 105) = ((105 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have wlo : (2 : ℝ) ^ (-k - 53) < w := by
    rw [hw, lt_div_iff₀ hM, zpow_sub₀ (by norm_num),
      show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left M2 (two_zpow_pos _)
  have whi : w < (2 : ℝ) ^ (-k - 52) := by
    rw [hw, div_lt_iff₀ hM, zpow_sub₀ (by norm_num),
      show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num, div_mul_eq_mul_div,
      lt_div_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left M1 (two_zpow_pos _)
  have mag : magnitude binaryRadix w = -k - 52 := by
    have u := abs_lt_bpow_magnitude binaryRadix w
    have l := magnitude_le_of_abs_lt_bpow binaryRadix w (-k - 52) w0.ne'
      (by rw [abs_of_pos w0, bpow_two]; exact whi)
    rw [abs_of_pos w0, bpow_two] at u
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (wlo.trans u)
    omega
  have hc : cexp binaryRadix (Model.fexpOf fmt) w = -k - 105 := by
    unfold cexp Model.fexpOf fltExp
    rw [fmt_minSub, fmt_frac, mag]
    push_cast
    rw [max_eq_left (by omega)]; ring
  have rd : ∀ m : Mode, Model.roundAt fmt w m =
      (roundingFunction m (2 ^ 105 / M) : ℝ) * 2 ^ (-k - 105) := by
    intro m
    rw [Model.roundAt_eq_round]
    unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
    simp only
    rw [hc]
    simp only [bpow_two]
    rw [es]
  have e : w = 2 ^ 105 / M * 2 ^ (-k - 105) := by
    rw [← es, mul_assoc, ← zpow_add₀ (by norm_num),
      show -(-k - 105) + (-k - 105) = 0 by ring, zpow_zero, mul_one]
  have big : (3 : ℝ) * M ≤ 2 ^ (-k - 105) := by
    have : (2 : ℝ) ^ (58 : ℤ) ≤ 2 ^ (-k - 105) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ (58 : ℤ) = 32 * 2 ^ 53 by norm_num] at this
    linarith only [this, M2]
  have two : (3 : ℝ) ≤ 1 / M * 2 ^ (-k - 105) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM]; exact big
  obtain ⟨f, g⟩ := fract_ge h1 h2
  have P := (two_zpow_pos (-k - 105)).le
  have f' := mul_le_mul_of_nonneg_right f P
  have g' := mul_le_mul_of_nonneg_right g P
  rw [add_mul] at f' g'
  rw [rd .down, rd .up]
  have a : roundingFunction .down (2 ^ 105 / M) = ⌊(2 ^ 105 : ℝ) / M⌋ := rfl
  have b : roundingFunction .up (2 ^ 105 / M) = ⌈(2 ^ 105 : ℝ) / M⌉ := rfl
  change (roundingFunction .down (2 ^ 105 / M) : ℝ) * _ ≤ _ ∧
    _ ≤ (roundingFunction .up (2 ^ 105 / M) : ℝ) * _
  rw [a, b]
  constructor <;> linarith only [f', g', two, e]

/-! ## The two classes -/

/-- The word test of `tinyIR`. -/
def Tiny (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      0x0010000000000000#64 < 0x3900000000000000#64 ∧
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x000fffffffffffff#64 ≠ 0#64

instance (x : Binary64) : Decidable (Tiny x) := by unfold Tiny; infer_instance

/-- The word test of `overIR`. -/
def Over (x : Binary64) : Prop :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x4070000000000000#64 < 0x3f80000000000000#64

instance (x : Binary64) : Decidable (Over x) := by unfold Over; infer_instance

/-- What the two classes are as reals. -/
private theorem tiny_val {x : Binary64} (fx : Fin64 x) (h : Tiny x) :
    ∃ M : ℕ, ∃ k : ℤ, 2 ^ 52 < M ∧ M < 2 ^ 53 ∧ -1074 ≤ k ∧ k ≤ -163 ∧
      |val x| = M * 2 ^ k := by
  obtain ⟨h1, h2⟩ := h
  have hl := toNatBits_lt64 x
  set n := ExecFloat.Binary.toNatBits x with hn
  have e1 : (BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64).toNat = n % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    exact Nat.and_two_pow_sub_one_eq_mod n 63
  have e2 : (BitVec.ofNat 64 n &&& 0x000fffffffffffff#64).toNat = n % 2 ^ 52 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    exact Nat.and_two_pow_sub_one_eq_mod n 52
  have m0 : n % 2 ^ 52 ≠ 0 := fun c => h2 (BitVec.eq_of_toNat_eq (by rw [e2, c]; rfl))
  have b : 2 ^ 52 ≤ n % 2 ^ 63 ∧ n % 2 ^ 63 < 0x3910000000000000 := by
    rw [BitVec.lt_def, BitVec.toNat_sub, e1] at h1
    rw [show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
      show (0x3900000000000000#64).toNat = 0x3900000000000000 from rfl] at h1
    omega
  have E0 : n / 2 ^ 52 % 2048 ≠ 0 := by omega
  have v := val_of_word x fx (by rw [← hn]; exact E0)
  rw [← hn] at v
  refine ⟨2 ^ 52 + n % 2 ^ 52, ((n / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075, by omega, by omega, by omega,
    by omega, ?_⟩
  rw [v, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
  have hs : |(if n / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  rw [hs, one_mul]

private theorem over_val {x : Binary64} (fx : Fin64 x) (h : Over x) : 256 ≤ val x := by
  unfold Over at h
  have hl := toNatBits_lt64 x
  set n := ExecFloat.Binary.toNatBits x with hn
  have b : 0x4070000000000000 ≤ n ∧ n < 0x7ff0000000000000 := by
    have e0 : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    rw [BitVec.lt_def, BitVec.toNat_sub, e0] at h
    rw [show (0x4070000000000000#64).toNat = 0x4070000000000000 from rfl,
      show (0x3f80000000000000#64).toNat = 0x3f80000000000000 from rfl] at h
    omega
  have v := val_of_word x fx (by rw [← hn]; omega)
  rw [← hn, ite_eq_right (by omega)] at v
  rw [v, one_mul]
  have a : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  have c : (2 : ℝ) ^ (-44 : ℤ) ≤ 2 ^ (((n / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ (mul_le_mul a c (two_zpow_pos _).le (Nat.cast_nonneg _))
  norm_num

/-- **Overflow**: `Γ(x) ≥ 2^1024` from `256` on. -/
theorem over_val_spec {x : Binary64} (fx : Fin64 x) (h : Over x) :
    Reg (val x) ∧ (2 : ℝ) ^ 1024 ≤ _root_.Real.Gamma (val x) := by
  have v := over_val fx h
  refine ⟨fun n hn => ?_, Mathri.Tgamma.gamma_overflow (le_trans ?_ v)⟩
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this, v, hn]
  · unfold Mathri.TMD.tgammaTop; norm_num

/-- **Tiny**: `Γ(x)` lies strictly between the two roundings of `1/x`, and rounds as it does in the
directed modes. -/
theorem tiny_val_spec {x : Binary64} (fx : Fin64 x) (h : Tiny x) :
    val x ≠ 0 ∧ Reg (val x) ∧ |1 / val x| ≤ 2 ^ (1023 : ℤ) ∧
      Model.roundAt fmt (1 / val x) .down < _root_.Real.Gamma (val x) ∧
      _root_.Real.Gamma (val x) < Model.roundAt fmt (1 / val x) .up ∧
      (0 < 1 / val x ∧ 0 < _root_.Real.Gamma (val x) ∨
        1 / val x < 0 ∧ _root_.Real.Gamma (val x) < 0) := by
  obtain ⟨M, k, h1, h2, hk0, hk, ha⟩ := tiny_val fx h
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have M2 : (M : ℝ) < 2 ^ 53 := by exact_mod_cast h2
  have a0 : 0 < |val x| := by rw [ha]; exact mul_pos hM (two_zpow_pos _)
  have v0 : val x ≠ 0 := abs_pos.1 a0
  have small : |val x| ≤ 2 ^ (-110 : ℤ) := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (-163 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
    have := mul_le_mul M2.le this (two_zpow_pos _).le (by positivity)
    rw [ha]; exact this.trans (by norm_num)
  have s4 : |val x| ≤ 1 / 4 := small.trans (by norm_num)
  have reg : Reg (val x) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with c | c
    · exact v0 (by rw [hn, c]; simp)
    · have c1 : (1 : ℝ) ≤ n := by exact_mod_cast c
      have c2 : |val x| = n := by rw [hn, abs_neg, Nat.abs_cast]
      linarith only [c1, c2, s4]
  have eW : 1 / |val x| = (2 : ℝ) ^ (-k) / M := by
    rw [ha, zpow_neg]; field_simp
  have Wbig : (2 : ℝ) ^ (110 : ℤ) ≤ 1 / |val x| := by
    rw [le_div_iff₀ a0]
    refine le_trans (mul_le_mul_of_nonneg_left small (two_zpow_pos _).le) (le_of_eq ?_)
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have Wle : |1 / val x| ≤ 2 ^ (1023 : ℤ) := by
    have M1 : (2 : ℝ) ^ (52 : ℤ) ≤ M := by
      rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; exact_mod_cast h1.le
    have : (2 : ℝ) ^ (-k) ≤ 2 ^ (1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [abs_div, abs_one, eW, div_le_iff₀ hM]
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_left M1 (two_zpow_pos _).le))
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2⟩ := gap h1 h2 hk
  rw [← eW] at g1 g2
  have W2 : (3 : ℝ) < 1 / |val x| :=
    lt_of_lt_of_le (by norm_num) Wbig
  refine ⟨v0, reg, Wle, ?_⟩
  rcases lt_or_gt_of_ne v0 with n | p
  · rw [abs_of_neg n] at s4 g1 g2 W2
    have e : 1 / val x = -(1 / -val x) := by rw [div_neg, neg_neg]
    obtain ⟨b1, b2⟩ := Mathri.Real.gamma_small_neg n (by linarith only [s4])
    have d := Model.roundAt_neg fmt (1 / -val x) .down
    have u := Model.roundAt_neg fmt (1 / -val x) .up
    rw [show Model.IEEERoundingMode.negate .down = .up from rfl] at d
    rw [show Model.IEEERoundingMode.negate .up = .down from rfl] at u
    rw [e, d, u]
    refine ⟨by linarith only [b1, g2], by linarith only [b2, g1], .inr ⟨by linarith only [W2], ?_⟩⟩
    linarith only [b2, W2]
  · rw [abs_of_pos p] at s4 g1 g2 W2
    obtain ⟨b1, b2⟩ := Mathri.Real.gamma_small_pos p s4
    have := le_ru (1 / val x)
    refine ⟨by linarith only [b1, g1], by linarith only [b2, g2], .inl ⟨by linarith only [W2], ?_⟩⟩
    linarith only [b1, W2]

/-! ## The arms in a mode -/

theorem tiny_fin {x : Binary64} (h : Tiny x) : Fin64 x := by
  have hl := toNatBits_lt64 x
  set n := ExecFloat.Binary.toNatBits x with hn
  have e1 : (BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64).toNat = n % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    exact Nat.and_two_pow_sub_one_eq_mod n 63
  have h1 := h.1
  rw [BitVec.lt_def, BitVec.toNat_sub, ← hn, e1,
    show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x3900000000000000#64).toNat = 0x3900000000000000 from rfl] at h1
  exact fin_of_magword (by rw [← hn]; omega)

theorem over_fin {x : Binary64} (h : Over x) : Fin64 x := by
  unfold Over at h
  have hl := toNatBits_lt64 x
  set n := ExecFloat.Binary.toNatBits x with hn
  have e0 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  rw [BitVec.lt_def, BitVec.toNat_sub, e0,
    show (0x4070000000000000#64).toNat = 0x4070000000000000 from rfl,
    show (0x3f80000000000000#64).toNat = 0x3f80000000000000 from rfl] at h
  exact fin_of_magword (by rw [← hn]; omega)

/-- `1.0`, `-1.0`, `0.0` and `MAX`. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

def mone64 : Binary64 := ExecFloat.Binary.ofNatBits 0xbff0000000000000

def zero64 : Binary64 := ExecFloat.Binary.ofNatBits 0

def max64w : Binary64 := ExecFloat.Binary.ofNatBits 0x7fefffffffffffff

private theorem one_val : Fin64 one64 ∧ val one64 = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold one64; rw [v]; norm_num⟩

private theorem mone_val : Fin64 mone64 ∧ val mone64 = -1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨f, by unfold mone64; rw [v]; norm_num⟩

private theorem zero_val : Fin64 zero64 ∧ val zero64 = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by unfold zero64; rw [v]; norm_num⟩

/-- `1/x` in the mode. -/
theorem tiny_recval (m : Mode) {x : Binary64} (h : Tiny x) :
    Fin64 (ExecFloat.Binary.div one64 x m) ∧
      val (ExecFloat.Binary.div one64 x m) = Model.roundAt fmt (1 / val x) m := by
  have fx := tiny_fin h
  obtain ⟨v0, -, hw, -⟩ := tiny_val_spec fx h
  obtain ⟨f1, v1⟩ := one_val
  obtain ⟨f, v⟩ := divM_spec m f1 fx v0 (by rw [v1]; exact hw)
  exact ⟨f, by rw [v, v1]⟩

/-- `1/x` below `2^-110` does not round to zero. -/
private theorem round_ne (m : Mode) {x : Binary64} (h : Tiny x) :
    Model.roundAt fmt (1 / val x) m ≠ 0 := by
  intro z
  have fx := tiny_fin h
  have v0 := (tiny_val_spec fx h).1
  have big : (1 : ℝ) ≤ |1 / val x| := by
    obtain ⟨M, k, -, M2, -, hk, ha⟩ := tiny_val fx h
    have a0 : 0 < |val x| := abs_pos.2 v0
    have : |val x| ≤ 1 := by
      have a : (2 : ℝ) ^ k ≤ 2 ^ (-163 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
      have b : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast M2.le
      have := mul_le_mul b a (two_zpow_pos _).le (by positivity)
      rw [ha]; exact this.trans (by norm_num)
    rw [abs_div, abs_one, le_div_iff₀ a0, one_mul]; exact this
  have er := roundAtM_err m (1 / val x)
  rw [z, zero_sub, abs_neg] at er
  have a : 2 * u ≤ 1 / 4 := by unfold u; norm_num
  have b : 2 * η ≤ 1 / 4 := by
    have : η ≤ 1 / 8 := by
      unfold η
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1075 : ℤ) ≤ -3)).trans
        (by norm_num)
    linarith only [this]
  have c := mul_le_mul_of_nonneg_right a (abs_nonneg (1 / val x))
  linarith only [er, b, c, big]

/-- **Tiny**: `1/x` in a directed mode is `Γ(x)` rounded in it. -/
theorem tiny_run {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (h : Tiny x) :
    Model.roundAt fmt (_root_.Real.Gamma (val x)) m = Model.roundAt fmt (1 / val x) m ∧
      IsRound m (_root_.Real.Gamma (val x)) (ExecFloat.Binary.div one64 x m) := by
  have fx := tiny_fin h
  obtain ⟨v0, -, hw, h1, h2, hs⟩ := tiny_val_spec fx h
  have e := round_between hm h1 h2 hs
  obtain ⟨f, v⟩ := tiny_recval m h
  refine ⟨e, ?_⟩
  have le : |Model.roundAt fmt (_root_.Real.Gamma (val x)) m| ≤ maxR := by
    rw [e, ← v]; exact abs_val_le_max f
  unfold IsRound
  rw [ite_eq_left le, e]
  refine ⟨f, v, fun z => ?_⟩
  exfalso
  exact absurd z (round_ne m h)

private theorem max_words :
    ExecFloat.Binary.mul max64w max64w .down = max64w ∧
      ExecFloat.Binary.mul max64w max64w .towardZero = max64w ∧
      ExecFloat.Binary.mul max64w max64w .up = pinf := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Overflow**: `MAX*MAX` in a directed mode is `Γ(x)` rounded in it. -/
theorem over_run {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (h : Over x) : IsRound m (_root_.Real.Gamma (val x)) (ExecFloat.Binary.mul max64w max64w m) := by
  obtain ⟨-, hG⟩ := over_val_spec (over_fin h) h
  set G := _root_.Real.Gamma (val x)
  have gr : OnGrid ((2 : ℝ) ^ 1024) :=
    ⟨1, 1024, by
      rw [Int.cast_one, one_mul, show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast],
      by norm_num, by norm_num⟩
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have d : (2 : ℝ) ^ 1024 ≤ Model.roundAt fmt G .down := le_rd gr hG
  have big : (2 : ℝ) ^ 1024 ≤ Model.roundAt fmt G m := by
    rcases hm with rfl | rfl | rfl
    · exact d
    · exact hG.trans (le_ru G)
    · exact d.trans (rz_nonneg G0.le).ge
  have mx : maxR < (2 : ℝ) ^ 1024 := by
    unfold maxR
    rw [posMax_eq, show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ (971 : ℤ) by
      rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_add]]
    exact mul_lt_mul_of_pos_right (by norm_num) (two_zpow_pos _)
  have pos : 0 < Model.roundAt fmt G m := lt_of_lt_of_le (by positivity) big
  have nle : ¬ |Model.roundAt fmt G m| ≤ maxR := by
    rw [abs_of_pos pos, not_le]; exact lt_of_lt_of_le mx big
  unfold IsRound
  rw [ite_eq_right nle, ite_eq_left pos]
  have mv : Fin64 max64w ∧ val max64w = maxR := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x7fefffffffffffff) (q := 9007199254740991 * 2 ^ 971)
      (by decide +kernel)
    refine ⟨f, ?_⟩
    unfold max64w maxR
    rw [v, posMax_eq, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
    push_cast; rfl
  obtain ⟨w1, w2, w3⟩ := max_words
  rcases hm with rfl | rfl | rfl
  · rw [ite_eq_left (Or.inl rfl), w1]; exact mv
  · rw [ite_eq_right (by decide)]; exact w3
  · rw [ite_eq_left (Or.inr rfl), w2]; exact mv

/-- The two ends below `2^-110`: the roundings of `1/x`, or NaN. -/
theorem tiny_ends (m : Mode) {x : Binary64} (h : Tiny x) {nan : Binary64 × Binary64} :
    let a := ExecFloat.Binary.div one64 x m
    let b := ExecFloat.Binary.sub zero64 (ExecFloat.Binary.div mone64 x m) m
    let r := if a < b then (a, b) else if b < a then (b, a) else nan
    r = nan ∨ EnclX r.1 r.2 (_root_.Real.Gamma (val x)) := by
  intro a b r
  have fx := tiny_fin h
  obtain ⟨v0, -, hw, h1, h2, -⟩ := tiny_val_spec fx h
  set G := _root_.Real.Gamma (val x)
  set w := 1 / val x with hwv
  obtain ⟨fa, va⟩ := tiny_recval m h
  obtain ⟨f1, v1⟩ := mone_val
  obtain ⟨f0, v0'⟩ := zero_val
  have q : |val mone64 / val x| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, neg_div, abs_neg]; exact hw
  obtain ⟨fq, vq⟩ := divM_spec m f1 fx v0 q
  have vq' : val (ExecFloat.Binary.div mone64 x m) = Model.roundAt fmt (-w) m := by
    rw [vq, v1, neg_div]
  have qg : OnGrid (val (ExecFloat.Binary.div mone64 x m)) := by
    rw [vq']; exact (onGrid_iff _).1 (Model.genericFormat_roundAt fmt _ m)
  have sb : |val zero64 - val (ExecFloat.Binary.div mone64 x m)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v0', zero_sub, abs_neg, vq']
    have gp : OnGrid ((2 : ℝ) ^ (1023 : ℤ)) := ⟨1, 1023, by rw [Int.cast_one, one_mul],
      by norm_num, by norm_num⟩
    have gn : OnGrid (-(2 : ℝ) ^ (1023 : ℤ)) := ⟨-1, 1023, by push_cast; ring,
      by norm_num, by norm_num⟩
    have hw' : |-w| ≤ 2 ^ (1023 : ℤ) := by rw [abs_neg]; exact hw
    obtain ⟨c1, c2⟩ := abs_le.1 hw'
    have l := Model.roundAt_mono fmt c1 m
    have r' := Model.roundAt_mono fmt c2 m
    rw [roundAtM_of_onGrid m gn] at l
    rw [roundAtM_of_onGrid m gp] at r'
    exact abs_le.2 ⟨l, r'⟩
  obtain ⟨fb, vb⟩ := subM_spec m f0 fq sb
  have vb' : val b = Model.roundAt fmt w m.negate := by
    have e : val zero64 - val (ExecFloat.Binary.div mone64 x m) =
        Model.roundAt fmt w m.negate := by
      rw [v0', zero_sub, vq', Model.roundAt_neg fmt w m, neg_neg]
    show val (ExecFloat.Binary.sub zero64 (ExecFloat.Binary.div mone64 x m) m) = _
    rw [vb, e]
    exact roundAtM_of_onGrid m ((onGrid_iff _).1 (Model.genericFormat_roundAt fmt _ _))
  have dg : Model.roundAt fmt w .down < G := h1
  -- the two ends, in order, are the roundings down and up
  have main : ∀ lo hi : Binary64, Fin64 lo → Fin64 hi → val lo = Model.roundAt fmt w .down →
      val hi = Model.roundAt fmt w .up → EnclX lo hi G := by
    intro lo hi flo fhi elo ehi
    have n : ∀ z : Binary64, Fin64 z → val lo < val z → val z < val hi → False := by
      intro z fz a1 a2
      rw [elo] at a1; rw [ehi] at a2
      exact no_grid_between ((onGrid_iff _).1 (Model.toReal_genericFormat_of_isFinite _ fz)) a1 a2
    have lg : val lo < G := by rw [elo]; exact h1
    have gh : G < val hi := by rw [ehi]; exact h2
    have G0 : G ≠ 0 := by
      intro c
      exact n zero64 f0 (by rw [v0', ← c]; exact lg) (by rw [v0', ← c]; exact gh)
    refine ⟨⟨.inr ⟨flo, lg.le⟩, .inr ⟨fhi, gh.le⟩, fun z fz a1 a2 => ?_⟩, fun _ z fz c => ?_,
      fun gp _ z => ?_, fun gn _ z => ?_⟩
    · rcases a1 with c | ⟨-, c⟩
      · exact ninf_not_fin (c ▸ flo)
      rcases a2 with d | ⟨-, d⟩
      · exact pinf_not_fin (d ▸ fhi)
      exact n z fz c d
    · exact n z fz (c ▸ lg) (c ▸ gh)
    · exact absurd (elo ▸ z) (round_ne .down h)
    · exact absurd (ehi ▸ z) (round_ne .up h)
  change (if a < b then (a, b) else if b < a then (b, a) else nan) = nan ∨ _
  simp only [r]
  have fa' : Fin64 a := fa
  have fb' : Fin64 b := fb
  have va' : val a = Model.roundAt fmt w m := va
  have rdu : Model.roundAt fmt w .down < Model.roundAt fmt w .up := h1.trans h2
  cases m
  case nearest =>
    have e : val a = val b := by rw [va', vb']; rfl
    refine .inl ?_
    rw [ite_eq_right (by rw [lt_iff fa' fb', e]; exact lt_irrefl _),
      ite_eq_right (by rw [lt_iff fb' fa', e]; exact lt_irrefl _)]
  case towardZero =>
    have e : val a = val b := by rw [va', vb']; rfl
    refine .inl ?_
    rw [ite_eq_right (by rw [lt_iff fa' fb', e]; exact lt_irrefl _),
      ite_eq_right (by rw [lt_iff fb' fa', e]; exact lt_irrefl _)]
  case away =>
    have e : val a = val b := by rw [va', vb']; rfl
    refine .inl ?_
    rw [ite_eq_right (by rw [lt_iff fa' fb', e]; exact lt_irrefl _),
      ite_eq_right (by rw [lt_iff fb' fa', e]; exact lt_irrefl _)]
  case nearestAway =>
    have e : val a = val b := by rw [va', vb']; rfl
    refine .inl ?_
    rw [ite_eq_right (by rw [lt_iff fa' fb', e]; exact lt_irrefl _),
      ite_eq_right (by rw [lt_iff fb' fa', e]; exact lt_irrefl _)]
  case down =>
    have vbu : val b = Model.roundAt fmt w .up := vb'
    have l : a < b := by rw [lt_iff fa' fb', va', vbu]; exact rdu
    refine .inr ?_
    rw [ite_eq_left l]
    exact main a b fa' fb' va' vbu
  case up =>
    have vbd : val b = Model.roundAt fmt w .down := vb'
    have l : b < a := by rw [lt_iff fb' fa', vbd, va']; exact rdu
    have nl : ¬ a < b := by rw [lt_iff fa' fb', va', vbd]; exact rdu.le.not_gt
    refine .inr ?_
    rw [ite_eq_right nl, ite_eq_left l]
    exact main b a fb' fa' vbd va'

end Mathri.Tgamma.F64.AnyMode.NoFma
