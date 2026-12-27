/-
The nearest integer in any rounding mode. In round-to-nearest, `s = p + 1.5·2^52` rounds `p` to an
integer; in another mode that integer can be the wrong neighbour, and a reduced argument reaches twice
as far. Here `s = p + 1.5·2^36` keeps 16 more bits of `p`, and the rounding to an integer is done on the
word of `s`, by an addition of integers:

    b = bits(s) + 2^15;  kf = double(b & ~(2^16 - 1)) - 1.5·2^36;  k mod 2^32 = b >> 16

`k` is within `1/2 + 2^-16` of `p` in every mode (`near36_spec`).

Then what a reduction subtracts afterwards: `a - RM(a - b)` is a binary64 where `a` is a multiple of a
power of two that is not below the last bit of `b` (`sub_round_onGridM`).
-/
module

public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## Rounding in a binade -/

/-- A rounding in the mode `m` moves a real of the binade `[2^E, 2^(E+1))` by at most `2^(E-52)`, to a
multiple of `2^(E-52)`. -/
theorem round_nearM (m : Mode) (v : ℝ) (E : ℤ) (hE : -1022 ≤ E) (h1 : (2 : ℝ) ^ E ≤ |v|)
    (h2 : |v| < 2 ^ (E + 1)) :
    |Model.roundAt fmt v m - v| ≤ 2 ^ (E - 52) ∧
      ∃ n : ℤ, Model.roundAt fmt v m = n * 2 ^ (E - 52) := by
  have hG := two_zpow_pos (E - 52)
  have hEG : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hEG' : (2 : ℝ) ^ E = 2 ^ 52 * 2 ^ (E - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have key : ∀ (m : Mode) (v : ℝ), (2 : ℝ) ^ E ≤ v → v < 2 ^ (E + 1) →
      |Model.roundAt fmt v m - v| ≤ 2 ^ (E - 52) ∧
        ∃ n : ℤ, Model.roundAt fmt v m = n * 2 ^ (E - 52) := by
    intro m v h1 h2
    have g0 : OnGrid ((2 : ℝ) ^ E) := by simpa using onGrid_of_int 1 E (by norm_num) (by omega)
    constructor
    · rw [hEG] at h2
      rw [hEG'] at h1
      set G : ℝ := 2 ^ (E - 52)
      set n := ⌊v / G⌋
      have n1 : (n : ℝ) * G ≤ v := (le_div_iff₀ hG).1 (Int.floor_le _)
      have n2 : v ≤ ((n + 1 : ℤ) : ℝ) * G := by
        push_cast; exact (div_le_iff₀ hG).1 (Int.lt_floor_add_one _).le
      have n3 : (0 : ℤ) ≤ n := Int.le_floor.2 (by
        rw [le_div_iff₀ hG]; push_cast; linarith only [h1, hG])
      have n4 : n < 2 ^ 53 := Int.floor_lt.2 (by rw [div_lt_iff₀ hG]; push_cast; linarith only [h2])
      have g1 := onGrid_of_int_le n (E - 52) (abs_le.2 ⟨by omega, n4.le⟩) (by omega)
      have g2 := onGrid_of_int_le (n + 1) (E - 52) (abs_le.2 ⟨by omega, by omega⟩) (by omega)
      obtain ⟨r1, r2⟩ := roundAtM_between m g1 g2 n1 n2
      push_cast at n2 r2
      rw [abs_le]; constructor <;> linarith only [n1, n2, r1, r2]
    · refine exists_int_of_le ((onGrid_iff _).1 (Model.genericFormat_roundAt fmt v m)) E ?_
      have := Model.roundAt_mono fmt h1 m
      rw [roundAtM_of_onGrid m g0] at this
      exact this.trans (le_abs_self _)
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at h1 h2; exact key m v h1 h2
  · rw [abs_of_nonpos h] at h1 h2
    obtain ⟨k1, n, k2⟩ := key m.negate (-v) h1 h2
    have e : Model.roundAt fmt (-v) m.negate = -Model.roundAt fmt v m := by
      rw [Model.roundAt_neg fmt v m.negate]; cases m <;> rfl
    rw [e] at k1 k2
    refine ⟨?_, -n, by push_cast; linarith only [k2]⟩
    rwa [show -Model.roundAt fmt v m - -v = -(Model.roundAt fmt v m - v) by ring, abs_neg] at k1

/-- `a - RM(a - b)` is a grid point in every mode `m`, for `a` a multiple of `2^K`, `b` of the binade `E`,
`E - 52 ≤ K` and `|a - b| < 2^(K + 53)`. -/
theorem sub_round_onGridM (m : Mode) {a b : ℝ} (K E : ℤ) (ha : ∃ n : ℤ, a = n * 2 ^ K) (hb : OnGrid b)
    (hbE : (2 : ℝ) ^ E ≤ |b|) (hbE' : |b| < 2 ^ (E + 1)) (hKE : E - 52 ≤ K)
    (hab : |a - b| < 2 ^ (K + 53)) (hE : -1022 ≤ E) :
    OnGrid (a - Model.roundAt fmt (a - b) m) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb E hbE
  have hv : (n : ℝ) * 2 ^ K - b = ((n * 2 ^ (K - (E - 52)).toNat - nb : ℤ) : ℝ) * 2 ^ (E - 52) := by
    rw [hnb]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  by_cases hsm : |(n : ℝ) * 2 ^ K - b| < 2 ^ (E + 1)
  · -- exact: the result is `b`
    have hw : |n * 2 ^ (K - (E - 52)).toNat - nb| < 2 ^ 53 := by
      generalize n * 2 ^ (K - (E - 52)).toNat - nb = w at hv
      have : |(w : ℝ)| * 2 ^ (E - 52) < 2 ^ 53 * 2 ^ (E - 52) := by
        rw [← abs_of_pos (two_zpow_pos (E - 52)), ← abs_mul, ← hv,
          abs_of_pos (two_zpow_pos (E - 52)), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        convert hsm using 2; push_cast; ring
      have := lt_of_mul_lt_mul_right this (two_zpow_pos _).le
      rw [← Int.cast_abs] at this; exact_mod_cast this
    rw [roundAtM_of_onGrid m (hv ▸ onGrid_of_int _ (E - 52) hw (by omega))]
    simpa using hb
  replace hsm := not_lt.1 hsm
  have hv0 : (n : ℝ) * 2 ^ K - b ≠ 0 := by
    intro h; rw [h, abs_zero] at hsm; linarith only [hsm, two_zpow_pos (E + 1)]
  obtain ⟨E', h1, h2⟩ := exists_binade hv0
  have hE'l : E + 1 ≤ E' := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hsm.trans_lt h2)
    omega
  have hE'u : E' ≤ K + 52 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt hab)
    omega
  obtain ⟨hd, ns, hns⟩ := round_nearM m _ E' (by omega) h1 h2
  have hk : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) m =
      ((n * 2 ^ (K - (E' - 52)).toNat - ns : ℤ) : ℝ) * 2 ^ (E' - 52) := by
    rw [hns]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  have hb2 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ E' := zpow_le_zpow_right₀ (by norm_num) hE'l
  have hlt : |(n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) m| <
      (2 ^ 52 + 1) * 2 ^ (E' - 52) := by
    have e : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) m =
        b - (Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) m - ((n : ℝ) * 2 ^ K - b)) := by ring
    have e2 : (2 : ℝ) ^ E' = 2 ^ 52 * 2 ^ (E' - 52) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e]
    refine (abs_sub _ _).trans_lt ?_
    linarith only [hd, hbE', hb2, e2]
  rw [hk] at hlt ⊢
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul, abs_of_pos (two_zpow_pos _)] at hlt
  have := lt_of_mul_lt_mul_right hlt (two_zpow_pos _).le
  rw [← Int.cast_abs] at this
  have h3 : |n * 2 ^ (K - (E' - 52)).toNat - ns| < 2 ^ 52 + 1 := by exact_mod_cast this
  exact h3.trans (by norm_num)

/-! ## The nearest integer -/

/-- `1.5·2^36`. -/
def wSh36 : Nat := 0x4238000000000000

theorem wSh36_val : Fin64 (ExecFloat.Binary.ofNatBits wSh36 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wSh36 : Binary64) = 103079215104 := by
  have := of_decodes (w := wSh36) (q := 103079215104) (by decide +kernel)
  push_cast at this; exact this

/-- The word of `s` plus half a unit of the integer part. -/
def near36B (s : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) + 0x8000#64

/-- The integer as a binary64, in the mode `m`. -/
noncomputable def near36K (m : Mode) (s : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (near36B s &&& 0xffffffffffff0000#64).toNat)
    (ExecFloat.Binary.ofNatBits wSh36) m

private theorem and_mask (b : BitVec 64) :
    (b &&& 0xffffffffffff0000#64).toNat = b.toNat / 2 ^ 16 * 2 ^ 16 := by
  have h : b &&& 0xffffffffffff0000#64 = (b >>> 16) <<< 16 := by
    ext i hi
    have hm : (0xffffffffffff0000#64).getLsbD i = decide (16 ≤ i) := by
      have : ∀ i : Fin 64, (0xffffffffffff0000#64).getLsbD i = decide (16 ≤ i.val) := by decide +kernel
      exact this ⟨i, hi⟩
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, hm,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 16 ≤ i
    · simp [h, hi, Nat.not_lt.2 h, Nat.add_sub_cancel' h]
    · simp [h, Nat.lt_of_not_le h]
  have := b.isLt
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  omega

/-- The word of a multiple of `2^-16` of the binade `[2^36, 2^37)`. -/
private theorem word36 {s : Binary64} (fs : Fin64 s) {N : ℕ} (hs : val s = N * (1 / 2 ^ 16))
    (h1 : 2 ^ 52 ≤ N) (h2 : N < 2 ^ 53) : ExecFloat.Binary.toNatBits s = 1058 * 2 ^ 52 + N := by
  have hw := toNatBits_lt64 s
  have h1' : (2 : ℝ) ^ 52 ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) < 2 ^ 53 := by exact_mod_cast h2
  have hp : 0 < val s := by rw [hs]; linarith only [h1']
  have e1 : 1059 ≤ ExecFloat.Binary.toNatBits s / 2 ^ 52 % 2048 := by
    by_contra h
    have := abs_lt_of_word fs (T := 1059) (by norm_num) (by omega)
    rw [abs_of_pos hp, hs, show ((1059 : ℕ) : ℤ) - 1023 = 36 by norm_num,
      show (2 : ℝ) ^ (36 : ℤ) = 2 ^ 36 by norm_cast] at this
    linarith only [this, h1']
  have e2 : ExecFloat.Binary.toNatBits s / 2 ^ 52 % 2048 < 1060 := by
    by_contra h
    have := (le_abs_of_word fs (T := 1060) (by norm_num) (by omega)).1
    rw [abs_of_pos hp, hs, show ((1060 : ℕ) : ℤ) - 1023 = 37 by norm_num,
      show (2 : ℝ) ^ (37 : ℤ) = 2 ^ 37 by norm_cast] at this
    linarith only [this, h2']
  have e3 : ExecFloat.Binary.toNatBits s < 2 ^ 63 := by
    by_contra h
    have := (le_abs_of_word fs (T := 1059) (by norm_num) e1).2.2 (by omega)
    linarith only [this, hp]
  have e4 := toNatBits_mod_normal s fs N (-16) (by rw [hs]; norm_num) (by exact_mod_cast h1)
    (by exact_mod_cast h2) (by norm_num)
  omega

/-- **The nearest integer in any mode**, for `s = 1.5·2^36 + p` rounded in the mode `m`, `|p| ≤ 2^35 - 1`:
an integer `K` within `1/2 + 2^-16` of `p`, its low bits in `near36B s >>> 16`, and exactly
`near36K m s`. -/
theorem near36_spec (m : Mode) {s : Binary64} (fs : Fin64 s) {p : ℝ} (hp : |p| ≤ 2 ^ 35 - 1)
    (hs : val s = Model.roundAt fmt (p + 103079215104) m) :
    ∃ K : ℤ, ((near36B s >>> 16).toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 ∧ Fin64 (near36K m s) ∧
      val (near36K m s) = K ∧ |(K : ℝ) - p| ≤ 1 / 2 + 1 / 2 ^ 16 ∧ |K| ≤ 2 ^ 35 := by
  have hp' := abs_le.1 hp
  have e36 : (2 : ℝ) ^ (36 : ℤ) = 2 ^ 36 := by norm_cast
  have e37 : (2 : ℝ) ^ ((36 : ℤ) + 1) = 2 ^ 37 := by norm_cast
  have z0 : |p + 103079215104| = p + 103079215104 := abs_of_pos (by linarith only [hp'.1])
  obtain ⟨hd, n, hn⟩ := round_nearM m (p + 103079215104) 36 (by norm_num)
    (by rw [z0, e36]; linarith only [hp'.1]) (by rw [z0, e37]; linarith only [hp'.2])
  rw [show (2 : ℝ) ^ ((36 : ℤ) - 52) = 1 / 2 ^ 16 by norm_num] at hd hn
  rw [← hs] at hd hn
  have hd' := abs_le.1 hd
  have hn1 : (2 : ℝ) ^ 52 + 2 ^ 15 ≤ n := by linarith only [hn, hd'.1, hp'.1]
  have hn2 : (n : ℝ) ≤ 2 ^ 53 - 2 ^ 16 + 1 := by linarith only [hn, hd'.2, hp'.2]
  have hn1' : (2 : ℤ) ^ 52 + 2 ^ 15 ≤ n := by exact_mod_cast hn1
  have hn2' : n ≤ 2 ^ 53 - 2 ^ 16 + 1 := by exact_mod_cast hn2
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
  have hw := word36 fs (by rw [hn]; norm_cast) (by omega) (by omega)
  have hb : (near36B s).toNat = 1058 * 2 ^ 52 + N + 2 ^ 15 := by
    unfold near36B
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hw, show (0x8000#64).toNat = 2 ^ 15 from rfl]; omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (N + 2 ^ 15) / 2 ^ 16 := ⟨_, rfl⟩
  have hM1 : 2 ^ 36 ≤ M := by omega
  have hM2 : M < 2 ^ 37 := by omega
  obtain ⟨fk, vk⟩ := val_ofNatBits_normal false 1059 (M * 2 ^ 16 - 2 ^ 52) (by norm_num)
    (by norm_num) (by omega)
  have ew : (near36B s &&& 0xffffffffffff0000#64).toNat =
      (if false = true then 2 ^ 63 else 0) + 1059 * 2 ^ 52 + (M * 2 ^ 16 - 2 ^ 52) := by
    rw [and_mask, hb, ite_eq_right (by simp)]; omega
  rw [← ew] at fk vk
  have vk' : val (ExecFloat.Binary.ofNatBits (near36B s &&& 0xffffffffffff0000#64).toNat : Binary64) =
      M := by
    rw [vk, show 2 ^ 52 + (M * 2 ^ 16 - 2 ^ 52) = M * 2 ^ 16 by omega]
    rw [show ((1059 : ℕ) : ℤ) - 1075 = -16 by norm_num]
    simp only [Bool.false_eq_true, ite_false]; norm_num; ring
  obtain ⟨fC, vC⟩ := wSh36_val
  have hKv : ((M : ℤ) - 103079215104 : ℤ) = ((M : ℝ) - 103079215104 : ℝ) := by push_cast; rfl
  have hKb : |(M : ℤ) - 103079215104| ≤ 2 ^ 35 := by rw [abs_le]; constructor <;> omega
  have hKb' : |(M : ℝ) - 103079215104| ≤ 2 ^ 35 := by rw [← hKv]; exact_mod_cast hKb
  obtain ⟨f, v⟩ := subM_exact m fk fC
    (by rw [vk', vC]; exact (hKb'.trans (by norm_num)).trans two64_le)
    (by rw [vk', vC, ← hKv]; exact onGrid_int _ (hKb.trans_lt (by norm_num)))
  refine ⟨(M : ℤ) - 103079215104, ?_, f, ?_, ?_, hKb⟩
  · rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; omega
  · unfold near36K; rw [v, vk', vC, hKv]
  · rw [hKv]
    have m1 : (M : ℝ) * 2 ^ 16 ≤ N + 2 ^ 15 := by
      have : M * 2 ^ 16 ≤ N + 2 ^ 15 := by omega
      exact_mod_cast this
    have m2 : (N : ℝ) + 2 ^ 15 ≤ M * 2 ^ 16 + 2 ^ 16 := by
      have : N + 2 ^ 15 ≤ M * 2 ^ 16 + 2 ^ 16 := by omega
      exact_mod_cast this
    push_cast at hn
    rw [abs_le]; constructor <;> linarith only [m1, m2, hn, hd'.1, hd'.2]

end Mathri.F64
