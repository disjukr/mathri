/-
The scaling of `n` in `Mathri.Special.CompEllint3.F64.Pair`: the values of `cSc` (`cSc_ok`).
-/
module

public import Mathri.Special.CompEllint3.F64.Pair
import Mathri.Special.F64.RootScale
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wSgn)
open Mathri.Special.RootFaithful (scale_exact onGrid_scale_down)

/-- A word with only an exponent is a power of two. -/
theorem pow_word {w : BitVec 64} {E : ℕ} (h : w.toNat = E * 2 ^ 52) (h0 : 0 < E) (h1 : E < 2047) {e : ℤ} (he : (E : ℤ) - 1023 = e) :
    Fin64 (ofW w) ∧ val (ofW w) = 2 ^ e := by
  have := val_ofNatBits_normal false E 0 h0 h1 (by norm_num)
  simp only [Bool.false_eq_true, ite_false, zero_add, add_zero, one_mul] at this
  unfold ofW
  rw [h]
  refine ⟨this.1, this.2.trans ?_⟩
  rw [← he]; push_cast
  rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

theorem bw_toNat (x : Binary64) : (bw x).toNat = ExecFloat.Binary.toNatBits x := by
  unfold bw; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)

/-- The sign bit on `1`. -/
theorem sgn_word {n : Binary64} (fn : Fin64 n) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Fin64 (ofW (bw n &&& wSgn ||| wUnit)) ∧
    val (ofW (bw n &&& wSgn ||| wUnit)) = σ ∧ val n = σ * |val n| := by
  have hlt := toNatBits_lt64 n
  obtain ⟨s1, s2, -, -⟩ := val_word_sign n fn
  have e : bw n &&& wSgn = if ExecFloat.Binary.toNatBits n < 2 ^ 63 then 0#64 else wSgn := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bw_toNat, show wSgn.toNat = 2 ^ 63 by decide, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    split
    · next h => rw [Nat.div_eq_of_lt h]; decide
    · next h => rw [show ExecFloat.Binary.toNatBits n / 2 ^ 63 = 1 by omega]; decide
  rw [e]
  split
  · next h =>
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    refine ⟨1, .inl rfl, this.1, this.2.trans (by norm_num), ?_⟩
    rw [abs_of_nonneg (s1 h), one_mul]
  · next h =>
    have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    refine ⟨-1, .inr rfl, this.1, this.2.trans (by norm_num), ?_⟩
    rw [abs_of_nonpos (s2 (not_lt.1 h))]; ring

/-- The values of `cSc n`: `|n|`, `4^j`, `2^j`, with signs, and `|n| 4^j`, in `[2, 8)` for `|n| ≥ 1`; `j = 0` for `|n| < 1`. -/
structure ScOk (n : Binary64) (σ : ℝ) (j : ℤ) : Prop where
  σ1 : σ = 1 ∨ σ = -1
  sn : val n = σ * |val n|
  j0 : -511 ≤ j
  j1 : j ≤ 1
  an : Fin64 (cSc n).an ∧ val (cSc n).an = |val n|
  r4 : Fin64 (cSc n).r4 ∧ val (cSc n).r4 = 2 ^ (2 * j)
  r : Fin64 (cSc n).r ∧ val (cSc n).r = 2 ^ j
  sr : Fin64 (cSc n).sr ∧ val (cSc n).sr = σ * 2 ^ (2 * j)
  sj : Fin64 (cSc n).j ∧ val (cSc n).j = -(σ * 2 ^ j)
  h : Fin64 (cSc n).h ∧ val (cSc n).h = |val n| * 2 ^ (2 * j)
  low : |val n| < 1 → j = 0
  high : 1 ≤ |val n| → 2 ≤ |val n| * 2 ^ (2 * j) ∧ |val n| * 2 ^ (2 * j) < 8

theorem cSc_ok {n : Binary64} (fn : Fin64 n) : ∃ (σ : ℝ) (j : ℤ), ScOk n σ j := by
  obtain ⟨σ, hσ, fg, vg, sn⟩ := sgn_word fn
  obtain ⟨fa, va, -⟩ := abs_ok fn
  -- the powers and the scaled `|n|`
  obtain ⟨j, j0, j1, ⟨f4, v4⟩, ⟨fr, vr⟩, low, high⟩ : ∃ j : ℤ, -511 ≤ j ∧ j ≤ 1 ∧ (Fin64 (cSc n).r4 ∧ val (cSc n).r4 = 2 ^ (2 * j)) ∧
      (Fin64 (cSc n).r ∧ val (cSc n).r = 2 ^ j) ∧ (|val n| < 1 → j = 0) ∧
      (1 ≤ |val n| → 2 ≤ |val n| * 2 ^ (2 * j) ∧ |val n| * 2 ^ (2 * j) < 8) := by
    have ge : (aw n).toNat < wUnit.toNat ↔ |val n| < 1 := by
      obtain ⟨a, b⟩ := aw_one fn
      constructor
      · intro h
        rcases lt_trichotomy |val n| 1 with t | t | t
        · exact t
        · rw [b.2 t] at h; exact absurd h (lt_irrefl _)
        · exact absurd (a.2 t) (by omega)
      · intro h
        rcases lt_trichotomy (aw n).toNat wUnit.toNat with t | t | t
        · exact t
        · exact absurd (b.1 (BitVec.eq_of_toNat_eq t)) h.ne
        · exact absurd (a.1 t) (by linarith only [h])
    by_cases h : (aw n).toNat < wUnit.toNat
    · obtain ⟨fo, vo⟩ := dq_one_ok
      have e4 : (cSc n).r4 = d64 0x3ff0000000000000 := by unfold cSc; simp only [h, decide_true, ite_true]
      have er : (cSc n).r = d64 0x3ff0000000000000 := by unfold cSc; simp only [h, decide_true, ite_true]
      refine ⟨0, by norm_num, by norm_num, ?_, ?_, fun _ => rfl, fun g => absurd (ge.1 h) (not_lt.2 g)⟩
      · rw [e4]; exact ⟨fo, by rw [vo]; norm_num⟩
      · rw [er]; exact ⟨fo, by rw [vo]; norm_num⟩
    · have e4 : (cSc n).r4 = ofW (0x7ff0000000000000#64 - aw n >>> 53 <<< 53) := by unfold cSc; simp only [h, decide_false, Bool.false_eq_true, ite_false]
      have er : (cSc n).r = ofW ((0x7ff0000000000000#64 - aw n >>> 53 <<< 53 + wUnit) >>> 1) := by
        unfold cSc; simp only [h, decide_false, Bool.false_eq_true, ite_false]
      have hW := sp64_fin_lt fn
      have wn := aw_toNat n
      have hu : wUnit.toNat = 1023 * 2 ^ 52 := by decide
      have vw := val_word fn (by omega)
      have an : |val n| = wordAbs (aw n).toNat := by
        rw [wn, vw, abs_mul, abs_of_pos (wordAbs_pos _)]; split <;> simp
      obtain ⟨b1, b2⟩ := wordAbs_bounds (aw n).toNat
      rw [← an] at b1 b2
      rw [← wn] at hW
      generalize hE : (aw n).toNat / 2 ^ 52 = E at b1 b2
      have E0 : 1023 ≤ E := by omega
      have E1 : E ≤ 2046 := by omega
      have sh : (aw n >>> 53 <<< 53).toNat = E / 2 * 2 ^ 53 := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
      have t4 : (0x7ff0000000000000#64 - aw n >>> 53 <<< 53).toNat = (2047 - 2 * (E / 2)) * 2 ^ 52 := by
        rw [BitVec.toNat_sub, sh, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 by decide]; omega
      have tr : ((0x7ff0000000000000#64 - aw n >>> 53 <<< 53 + wUnit) >>> 1).toNat = (1535 - E / 2) * 2 ^ 52 := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, t4, hu, Nat.shiftRight_eq_div_pow]; omega
      refine ⟨512 - (E / 2 : ℕ), by omega, by omega, ?_, ?_, fun g => absurd (ge.2 g) h, fun _ => ?_⟩
      · rw [e4]; exact pow_word t4 (by omega) (by omega) (by omega)
      · rw [er]; exact pow_word tr (by omega) (by omega) (by omega)
      · have pj : (0 : ℝ) < 2 ^ (2 * (512 - ((E / 2 : ℕ) : ℤ))) := by positivity
        have l := mul_le_mul_of_nonneg_right b1 pj.le
        have u := mul_lt_mul_of_pos_right b2 pj
        rw [← zpow_add₀ (by norm_num)] at l u
        constructor
        · refine le_trans ?_ l
          calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
            _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
        · refine u.trans_le ?_
          calc _ ≤ (2 : ℝ) ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 8 := by norm_num
  have aσ : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have gσ : ∀ m : ℤ, -1022 ≤ m → m ≤ 2 → OnGrid (σ * 2 ^ m) := fun m h0 h1 => by
    refine onGrid_scale_down (k := 0) (by rw [← vg]; exact onGrid_val fg) (by rw [aσ]; norm_num) (by omega)
  have bσ : ∀ m : ℤ, m ≤ 2 → |σ * 2 ^ m| ≤ 2 ^ (1000 : ℤ) := fun m h1 => by
    rw [abs_mul, aσ, one_mul, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have S := scale_exact (m := 2 * j) fg f4 v4 (by rw [vg]; exact gσ _ (by omega) (by omega)) (by rw [vg]; exact bσ _ (by omega))
  have R := scale_exact (m := j) fg fr vr (by rw [vg]; exact gσ _ (by omega) (by omega)) (by rw [vg]; exact bσ _ (by omega))
  rw [vg] at S R
  have hb : |val n| * 2 ^ (2 * j) ≤ 8 := by
    rcases lt_or_ge |val n| 1 with t | t
    · rw [low t]; norm_num; linarith only [t]
    · exact (high t).2.le
  have H := scale_exact (m := 2 * j) fa f4 v4 (by
      rw [va]
      rcases lt_or_ge |val n| 1 with t | t
      · rw [low t]; norm_num; rw [← va]; exact onGrid_val fa
      · exact onGrid_scale_down (k := 0) (by rw [← va]; exact onGrid_val fa) (by rw [abs_abs]; norm_num; exact t) (by omega))
    (by rw [va, abs_of_nonneg (by positivity)]; exact hb.trans (by rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [va] at H
  exact ⟨σ, j, hσ, sn, j0, j1, ⟨fa, va⟩, ⟨f4, v4⟩, ⟨fr, vr⟩, S, ⟨neg_fin R.1, (val_neg R.1).trans (congrArg _ R.2)⟩, H, low, high⟩

end Mathri.Special.CompEllint3.F64
