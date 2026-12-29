/-
The row of a zero (`Mathri.Special.F64.LogCell`, `zero_ulp`) with more numbers checked one by one: the `2·N - 1` numbers next to
the zero instead of 7, and the bounds of `zeroOK` only for `|z| ≥ 1/2^K` (`zero_ulp_wide`). For a zero whose nearest double is
nearly half an ulp away.
-/
module

public import Mathri.Special.F64.LogCell
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.F64.LogRow

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Poly FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The numbers `N` steps away from the center are at least `1/2^K` away. -/
def wideOK (wc N K : ℕ) : Bool :=
  decide (1 ≤ N) && decide (2 ^ 52 + N ≤ wc ∧ wc + N < 2 ^ 63) && isFinW (wc - N) && isFinW (wc + N) && isFinW wc &&
    decide (1 / 2 ^ K ≤ dq (wc + N) - dq wc) && decide (1 / 2 ^ K ≤ dq wc - dq (wc - N)) && decide (K ≤ 54)

/-- A binade of `|z|`. -/
private theorem binade_wide {z : ℝ} {k0 K : ℕ} (h0 : 1 / 2 ^ K ≤ |z|) (h1 : |z| ≤ 1 / 2 ^ k0) (hk : 1 ≤ k0) (hk2 : k0 < K) :
    ∃ i < K - k0, 1 / 2 ^ (k0 + i + 1) ≤ |z| ∧ |z| ≤ 1 / 2 ^ (k0 + i) := by
  have hz0 : 0 < |z| := lt_of_lt_of_le (by positivity) h0
  have hz1 : |z| ≤ 1 := h1.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  obtain ⟨k, hk1, hk3⟩ := exists_nat_pow_near_of_lt_one hz0 hz1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have a1 : k0 ≤ k := by
    by_contra hc
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (show k + 1 ≤ k0 by omega)
    rw [one_div_pow (2 : ℝ) k0] at this
    linarith only [this, h1, hk1]
  have a2 : k ≤ K := by
    by_contra hc
    have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (show K < k by omega)
    rw [one_div_pow (2 : ℝ) K] at this
    linarith only [this, h0, hk3]
  rw [one_div_pow] at hk1 hk3
  rcases eq_or_lt_of_le a2 with h | h
  · refine ⟨K - 1 - k0, by omega, ?_, ?_⟩
    · rw [show k0 + (K - 1 - k0) + 1 = K by omega]; exact h0
    · rw [show k0 + (K - 1 - k0) = K - 1 by omega]
      rw [h] at hk3
      exact hk3.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · exact ⟨k - k0, by omega, by rw [show k0 + (k - k0) + 1 = k + 1 by omega]; exact hk1.le,
      by rw [show k0 + (k - k0) = k by omega]; exact hk3⟩

/-- **The row of a zero**, with `2·N - 1` numbers checked one by one. -/
theorem zero_ulp_wide (b : Bool) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {T : List (BitVec 64)} {r : BitVec 32} {w0 w1 : ℕ}
    {C : RowCert} {m k0 K N : ℕ} (h : zrowOK D (rowW T r r) (rwAt T r 12) w0 w1 C m k0 = true) {Z : List (ℕ × ℕ)}
    (hN : wideOK (rwAt T r 12) N K = true) (hK : k0 < K)
    (hZ : ∀ i < K - k0, zeroOK D (rowW T r r) C m (k0 + i) (Z.getD i (0, 0)).1 (Z.getD i (0, 0)).2 = true)
    {R : List ℕ} {Y : List ℤ}
    (hR : ∀ n < 2 * N - 1, ExecFloat.Binary.toNatBits (dirF b T r (ExecFloat.Binary.ofNatBits (rwAt T r 12 - (N - 1) + n))) = R.getD n 0)
    (hY : ∀ n < 2 * N - 1, ptOK D (rwAt T r 12 - (N - 1) + n) (R.getD n 0) (Y.getD n 0) = true)
    {x : Binary64} (fx : Fin64 x) (hx : 1 / 4 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (dirF b T r x) ∧ |val (dirF b T r x) - F (val x)| ≤ ulp (F (val x)) := by
  simp only [zrowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hg⟩, hb⟩, hs⟩, hn⟩, hk1, hk2, hk3⟩ := h
  have hx50 : 1 / 2 ^ 50 ≤ val x := le_trans (by norm_num) hx
  obtain ⟨fz, vz, z1, z2, -⟩ := geomOK_spec hg fx hx50 h0 h1
  simp only [nextOK, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨-, n8⟩ := hn
  simp only [wideOK, Bool.and_eq_true, decide_eq_true_eq] at hN
  obtain ⟨⟨⟨⟨⟨⟨⟨N1, n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, -⟩ := hN
  have hcq : (dq (rwAt T r 12) : ℝ) = (C.a : ℝ) / 2 ^ C.t := by
    simp only [geomOK, Bool.and_eq_true, decide_eq_true_eq] at hg
    rw [hg.1.1.1.1.1.2]; push_cast; rfl
  set wc := rwAt T r 12
  set z := x - SL.word wc with hzd
  by_cases hsm : |val z| < 1 / 2 ^ K
  · -- one of the `2·N - 1` numbers
    obtain ⟨s1, s2⟩ := abs_lt.1 hsm
    have n6' := (Rat.cast_le (K := ℝ)).2 n6
    have n7' := (Rat.cast_le (K := ℝ)).2 n7
    push_cast at n6' n7'
    rw [← wordAbs_dq n4 (by omega) (by omega)] at n6'
    rw [← wordAbs_dq n3 (by omega) (by omega)] at n7'
    have hx0 : 0 < val x := by linarith only [hx]
    have hsg : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x fx).2.1 (not_lt.1 hc); linarith only [this, hx0]
    obtain ⟨-, c2, c3⟩ := word_cmp fx (c := wc + N) (by omega)
    obtain ⟨d1, d2, -⟩ := word_cmp fx (c := wc - N) (by omega)
    rw [Nat.mod_eq_of_lt hsg, abs_of_pos hx0] at c2 c3 d1 d2
    have hub : ExecFloat.Binary.toNatBits x < wc + N := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (wc + N) with h | h | h
      · exact h
      · have := c2 h; linarith only [this, n6', hcq, vz, s2]
      · have := c3 h; linarith only [this, n6', hcq, vz, s2]
    have hlb : wc - N < ExecFloat.Binary.toNatBits x := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (wc - N) with h | h | h
      · have := d1 h; linarith only [this, n7', hcq, vz, s1]
      · have := d2 h; linarith only [this, n7', hcq, vz, s1]
      · exact h
    obtain ⟨n, hn7, hn⟩ : ∃ n < 2 * N - 1, ExecFloat.Binary.toNatBits x = wc - (N - 1) + n :=
      ⟨ExecFloat.Binary.toNatBits x - (wc - (N - 1)), by omega, by omega⟩
    have ex : x = ExecFloat.Binary.ofNatBits (wc - (N - 1) + n) := by rw [← hn, ExecFloat.Binary.ofNatBits_toNatBits]
    refine ptOK_spec hF (hY n hn7) ex ?_
    rw [← hR n hn7, ← ex, ExecFloat.Binary.ofNatBits_toNatBits]
  · have hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z := by rw [vz]; linarith only [hx]
    obtain ⟨-, hz, -, -, -⟩ := polyOK_spec hF hp hcz z1 z2
    have hzk : |val z| ≤ 1 / 2 ^ k0 := by
      refine hz.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (C.b : ℝ) * 2 ^ k0 ≤ 2 ^ C.s := by exact_mod_cast hk3
      linarith only [this]
    obtain ⟨i, hi, i1, i2⟩ := binade_wide (not_lt.1 hsm) hzk hk1 hK
    have hgr : ∃ n : ℤ, val z * 2 ^ 54 = n := by
      obtain ⟨m', hm⟩ := exists_int_of_le (onGrid_val fx) (-2) (by
        rw [abs_of_pos (by linarith only [hx])]; refine le_trans (le_of_eq ?_) hx; norm_num)
      refine ⟨m' - C.a * 2 ^ (54 - C.t), ?_⟩
      have e : (2 : ℝ) ^ 54 = 2 ^ (54 - C.t) * 2 ^ C.t := by rw [← pow_add, Nat.sub_add_cancel n8]
      rw [show val z = val x - (C.a : ℝ) / 2 ^ C.t by rw [← vz]; ring, sub_mul, hm]
      push_cast
      congr 1
      · norm_num; ring
      · rw [e]; field_simp
    obtain ⟨g1, g2, g3⟩ := zeroOK_spec hF b hp hs (hZ i hi) fz hgr i2 i1 hcz z1 z2
    have hB := bigOK_spec hF hp hb hcz z1 z2
    rw [vz] at g3 hB
    exact sum_ulp g1 g2 g3 hB

end Mathri.Special.F64.LogRow
