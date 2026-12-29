/-
The nearest integer of a binary64 `d`, `|d| < 2^51`, by the addition of `1.5·2^52`: `kf = d + 1.5·2^52` holds the
integer `K`, ties to even, whose parity is the low bit of the word of `kf`, and `t = d - (kf - 1.5·2^52)` is `d - K`
exactly (`red_val`; `red_spec` with the parity, up to `2^44`).
-/
module

public import Mathri.F64.Word
public import Mathri.Special.Cotpi.Data
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Cotpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Cotpi.Data

set_option exponentiation.threshold 2000

/-- `d` plus `1.5·2^52`. -/
def kfOf (d : Binary64) : Binary64 := d + d64 wSh

/-- The reduced argument. -/
def tOf (d : Binary64) : Binary64 := d - (kfOf d - d64 wSh)

private theorem sh_spec : Fin64 (d64 wSh) ∧ val (d64 wSh) = 6755399441055744 := by
  have := of_decodes (w := wSh) (q := 6755399441055744) (by decide +kernel)
  push_cast at this; exact this

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
/-- In `[2^52, 2^53)` a rounding is to an integer, ties to even. -/
theorem rn_int {w : ℝ} (h1 : 4503599627370496 ≤ w) (h2 : w < 9007199254740992) :
    Model.roundAt fmt w = (nearestEven w : ℤ) := by
  have hm : magnitude binaryRadix w = 53 := by
    refine magnitude_eq_of_bpow_bounds binaryRadix w 53 ?_ ?_ <;>
      rw [abs_of_nonneg (by linarith only [h1])] <;> simp only [bpow, binaryRadix, Radix.toReal] <;> norm_num
    · exact h1
    · exact h2
  have hc : cexp binaryRadix (Model.fexpOf fmt) w = 0 := by
    unfold cexp; rw [hm]; decide
  change FloatLib.Floats.Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf fmt) nearestEven w = _
  unfold FloatLib.Floats.Formats.Flocq.round scaledMantissa FloatLib.Floats.Formats.Flocq.toReal
  rw [hc]; simp [bpow]

open FloatLib.Floats.Formats.Flocq in
private theorem ne_half {w : ℝ} : |w - (nearestEven w : ℤ)| ≤ 1 / 2 ∧
    (|w - (nearestEven w : ℤ)| = 1 / 2 → Even (nearestEven w)) := by
  have a := Int.floor_le w
  have b := Int.lt_floor_add_one w
  unfold nearestEven
  dsimp only
  split_ifs with h1 h2 h3
  · refine ⟨by rw [abs_of_nonneg (by linarith only [a])]; exact h1.le, fun h => ?_⟩
    rw [abs_of_nonneg (by linarith only [a])] at h; exact absurd h h1.ne
  · push_cast
    refine ⟨by rw [abs_of_nonpos (by linarith only [b])]; linarith only [h2], fun h => ?_⟩
    rw [abs_of_nonpos (by linarith only [b])] at h; linarith only [h, h2]
  · refine ⟨by rw [abs_of_nonneg (by linarith only [a])]; exact not_lt.1 h2, fun _ => h3⟩
  · push_cast
    refine ⟨by rw [abs_of_nonpos (by linarith only [b])]; linarith only [not_lt.1 h1], fun _ => ?_⟩
    exact (Int.not_even_iff_odd.1 h3).add_one

/-- **The reduction.** -/
theorem red_val {d : Binary64} (fd : Fin64 d) (hd : |val d| < 2 ^ 51) :
    ∃ K : ℤ, |val d - K| ≤ 1 / 2 ∧ (|val d - K| = 1 / 2 → Even K) ∧
      (|val d| ≤ 2 ^ 44 → (ExecFloat.Binary.toNatBits (kfOf d) : ℤ) % 2 = K % 2) ∧ Fin64 (tOf d) ∧
      val (tOf d) = val d - K := by
  obtain ⟨fC, vC⟩ := sh_spec
  have hd' := abs_lt.1 hd
  norm_num at hd'
  obtain ⟨fk, vk⟩ := add_ok fd fC (by
    rw [vC, abs_of_nonneg (by linarith only [hd'.1])]; norm_num; linarith only [hd'.2])
  have w1 : 4503599627370496 ≤ val d + 6755399441055744 := by linarith only [hd'.1]
  have w2 : val d + 6755399441055744 < 9007199254740992 := by linarith only [hd'.2]
  rw [vC, rn_int w1 w2] at vk
  obtain ⟨n1, n2⟩ := ne_half (w := val d + 6755399441055744)
  set N := FloatLib.Floats.Formats.Flocq.nearestEven (val d + 6755399441055744) with hN
  obtain ⟨K, hK⟩ : ∃ K : ℤ, N = K + 6755399441055744 := ⟨N - 6755399441055744, by ring⟩
  have e : val d + 6755399441055744 - (N : ℝ) = val d - K := by rw [hK]; push_cast; ring
  rw [e] at n1 n2
  have n1' := abs_le.1 n1
  have hN1 : 4503599627370496 ≤ N := by
    have : (4503599627370495 : ℝ) < N := by rw [hK]; push_cast; linarith only [n1'.2, hd'.1]
    have : (4503599627370495 : ℤ) < N := by exact_mod_cast this
    omega
  have hKz : |K| < 2 ^ 53 := by
    have : |((K : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [abs_lt]; norm_num; constructor <;> linarith only [n1'.1, n1'.2, hd'.1, hd'.2]
    exact_mod_cast this
  have gK : OnGrid (K : ℝ) := onGrid_int K hKz
  obtain ⟨fk', vk'⟩ := sub_ex fk fC (by
    rw [show val (d + d64 wSh) = N from vk, vC, hK]; push_cast
    rw [show (K : ℝ) + 6755399441055744 - 6755399441055744 = K by ring]; exact gK) (by
    rw [show val (d + d64 wSh) = N from vk, vC, hK]; push_cast
    rw [show (K : ℝ) + 6755399441055744 - 6755399441055744 = K by ring, abs_le]
    constructor <;> linarith only [n1'.1, n1'.2, hd'.1, hd'.2])
  replace fk' : Fin64 (kfOf d - d64 wSh) := fk'
  replace vk' : val (kfOf d - d64 wSh) = K := by
    unfold kfOf; rw [vk', show val (d + d64 wSh) = N from vk, vC, hK]; push_cast; ring
  have gt : OnGrid (val d - K) := by
    by_cases h0 : K = 0
    · rw [h0, Int.cast_zero, sub_zero]; exact onGrid_val fd
    have k1 : (1 : ℝ) ≤ |(K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have d1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |val d| := by
      have := abs_sub_abs_le_abs_sub (K : ℝ) (val d)
      rw [abs_sub_comm] at this; norm_num; linarith only [this, k1, n1]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fd) (-1) d1
    norm_num at hn
    have e2 : val d - K = ((n - K * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
      rw [hn]; push_cast; norm_num; ring
    rw [e2]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((n - K * 2 ^ 53 : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [e2, abs_mul, abs_of_pos (two_zpow_pos _)] at n1; norm_num at n1 ⊢; linarith only [n1]
    exact_mod_cast this
  obtain ⟨ft, vt⟩ := sub_ex fd fk' (by rw [vk']; exact gt) (by rw [vk']; norm_num at n1 ⊢; linarith only [n1])
  refine ⟨K, n1, fun h => ?_, fun h44 => ?_, ft, by rw [show val (tOf d) = _ from vt, vk']⟩
  · have := n2 h
    rw [hK, Int.even_add] at this
    exact this.2 (by decide)
  · have h44' := (abs_le.1 h44).2
    norm_num at h44'
    have hN2 : N < 9007199254740992 := by
      have : (N : ℝ) < 9007199254740992 := by rw [hK]; push_cast; linarith only [n1'.1, h44']
      exact_mod_cast this
    have hw := toNatBits_int (kfOf d) fk N vk hN1 hN2
    clear * - hw hK
    omega

/-- `red_val` with the parity. -/
theorem red_spec {d : Binary64} (fd : Fin64 d) (hd : |val d| ≤ 2 ^ 44) :
    ∃ K : ℤ, |val d - K| ≤ 1 / 2 ∧ (|val d - K| = 1 / 2 → Even K) ∧
      (ExecFloat.Binary.toNatBits (kfOf d) : ℤ) % 2 = K % 2 ∧ Fin64 (tOf d) ∧ val (tOf d) = val d - K := by
  obtain ⟨K, h1, h2, h3, h4⟩ := red_val fd (hd.trans_lt (by norm_num))
  exact ⟨K, h1, h2, h3 hd, h4⟩

end Mathri.Special.Cotpi
