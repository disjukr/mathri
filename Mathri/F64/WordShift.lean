/-
Scaling a binary64 through its word, whatever its sign (`shift_word`; for a positive value,
`Mathri.F64.scale_word`), and the ends of an interval version through it (`endsOK_shift`): the last bits of
`v·2^k` are those of `v` while both are normal.
-/
module

public import Mathri.F64.EndsZ
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `y` plus `d`. -/
def addW (y : Binary64) (d : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + d).toNat

/-- The exponent field of the word `w`, less that of `1`. -/
def expoW (w : BitVec 64) : BitVec 64 := (w &&& 0x7ff0000000000000#64) - 0x3ff0000000000000#64

theorem expoW_eq (w : BitVec 64) :
    expoW w = BitVec.ofInt 64 ((((w.toNat / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1023) * 2 ^ 52) := by
  have hw := w.isLt
  have hm : (w &&& 0x7ff0000000000000#64).toNat = w.toNat / 2 ^ 52 % 2048 * 2 ^ 52 := by
    rw [BitVec.toNat_and, show (0x7ff0000000000000#64).toNat = (2 ^ 11 - 1) <<< 52 from rfl]
    have e : w.toNat &&& (2 ^ 11 - 1) <<< 52 = ((w.toNat >>> 52) &&& (2 ^ 11 - 1)) <<< 52 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases h : 52 ≤ i
      · simp [h]
      · simp [h]
    rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  unfold expoW
  rw [BitVec.toNat_sub, hm, BitVec.toNat_ofInt, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
  generalize w.toNat / 2 ^ 52 % 2048 = E at *
  push_cast
  omega

set_option maxRecDepth 8000 in
/-- **Scaling through the word**, of either sign. -/
theorem shift_word {y : Binary64} (hy : Fin64 y) {k : ℤ} (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| * 2 ^ k) (h3 : |val y| * 2 ^ k < 2 ^ (1024 : ℤ)) :
    Fin64 (addW y (BitVec.ofInt 64 (k * 2 ^ 52))) ∧
      val (addW y (BitVec.ofInt 64 (k * 2 ^ 52))) = val y * 2 ^ k := by
  have hw := toNatBits_lt64 y
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    by_contra h
    exact absurd (abs_val_lt_of_word (x := y) (by omega)) (not_lt.2 h1)
  have hv := val_word hy h0
  have ha := (word_cmp hy h0).2.1 rfl
  unfold addW
  set w := ExecFloat.Binary.toNatBits y with hwd
  rw [ha] at h2 h3
  obtain ⟨b1, b2⟩ := wordAbs_bounds (w % 2 ^ 63)
  set E : ℕ := w % 2 ^ 63 / 2 ^ 52 with hEd
  have hk := two_zpow_pos k
  have hE1 : 1 ≤ (E : ℤ) + k := by
    by_contra hc
    have a := mul_lt_mul_of_pos_right b2 hk
    rw [← zpow_add₀ (by norm_num)] at a
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (E : ℤ) - 1022 + k ≤ -1022)
    exact absurd (a.trans_le this) (not_lt.2 h2)
  have hE2 : (E : ℤ) + k ≤ 2046 := by
    by_contra hc
    have a := mul_le_mul_of_nonneg_right b1 hk.le
    rw [← zpow_add₀ (by norm_num)] at a
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1024 ≤ (E : ℤ) - 1023 + k)
    exact absurd (this.trans a) (not_le.2 h3)
  set w' := (BitVec.ofNat 64 w + BitVec.ofInt 64 (k * 2 ^ 52)).toNat with hw'd
  have hw' : (w' : ℤ) = (w / 2 ^ 63 : ℕ) * 2 ^ 63 + ((E : ℤ) + k) * 2 ^ 52 + (w % 2 ^ 52 : ℕ) := by
    rw [hw'd, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    push_cast
    omega
  have hw'64 : w' < 2 ^ 64 := by omega
  have hb := toNatBits_ofNatBits_lt w' hw'64
  have hfin : Fin64 (ExecFloat.Binary.ofNatBits w' : Binary64) := (fin_iff_word64 _).2 (by rw [hb]; omega)
  refine ⟨hfin, ?_⟩
  have hv' := val_word hfin (by rw [hb]; omega)
  rw [hb] at hv'
  rw [hv', hv, mul_assoc]
  congr 1
  · exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · unfold wordAbs
    have e1 : w' % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 63 % 2 ^ 52 := by omega
    have e2 : ((w' % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) = (E : ℤ) + k := by omega
    rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2; ring

/-- `±1/4`, `±16`: binary64s. -/
private theorem quarter : ∃ q : Binary64, Fin64 q ∧ val q = 1 / 4 := by
  have := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  exact ⟨_, this.1, by rw [this.2]; norm_num⟩

private theorem sixteen : ∃ q : Binary64, Fin64 q ∧ val q = 16 := by
  have := of_decodes (w := 0x4030000000000000) (q := 16) (by decide +kernel)
  exact ⟨_, this.1, by rw [this.2]; norm_num⟩

/-- `c` is where `v` is, between the powers of two. -/
private theorem gap_range {c : Binary64} {v : ℝ} (hg : Gap c v) (h1 : 1 / 4 < |v|) (h2 : |v| < 16) :
    1 / 4 ≤ |val c| ∧ |val c| ≤ 16 ∧ 0 < val c * v := by
  obtain ⟨q, fq, vq⟩ := quarter
  obtain ⟨s, fs, vs⟩ := sixteen
  have a := hg q fq
  have b := hg s fs
  have a' := hg (-q) (neg_fin fq)
  have b' := hg (-s) (neg_fin fs)
  rw [val_neg fq, vq] at a'
  rw [val_neg fs, vs] at b'
  rw [vq] at a
  rw [vs] at b
  rcases lt_or_ge v 0 with hv | hv
  · rw [abs_of_neg hv] at h1 h2
    have c1 : val c ≤ -(1 / 4) := by
      by_contra h
      have := a'.2 (not_le.1 h)
      linarith only [this, h1]
    have c2 : -16 ≤ val c := by
      by_contra h
      have := b'.1 (not_le.1 h)
      linarith only [this, h2]
    rw [abs_of_neg (by linarith only [c1])]
    exact ⟨by linarith only [c1], by linarith only [c2], mul_pos_of_neg_of_neg (by linarith only [c1]) hv⟩
  · rw [abs_of_nonneg hv] at h1 h2
    have c1 : 1 / 4 ≤ val c := by
      by_contra h
      have := a.1 (not_le.1 h)
      linarith only [this, h1]
    have c2 : val c ≤ 16 := by
      by_contra h
      have := b.2 (not_le.1 h)
      linarith only [this, h2]
    rw [abs_of_nonneg (by linarith only [c1])]
    exact ⟨c1, c2, mul_pos (by linarith only [c1]) (by linarith only [h1])⟩

/-- **The ends of `v·2^k`** from those of `v`, near `1`, by the word of `c`. -/
theorem endsOK_shift {c : Binary64} {e : BitVec 64} {v : ℝ} (h : EndsOK c e v) (h1 : 1 / 4 < |v|)
    (h2 : |v| < 16) {k : ℤ} (k1 : -1020 ≤ k) (k2 : k ≤ 0) :
    EndsOK (addW c (BitVec.ofInt 64 (k * 2 ^ 52))) e (v * 2 ^ k) := by
  obtain ⟨fc, c0, hg, hs, hn⟩ := h
  obtain ⟨c1, c2, hcv⟩ := gap_range hg h1 h2
  have hk := two_zpow_pos k
  have q1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 * 2 ^ k := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have q2 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) k2
  have q3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 := by norm_num
  have q4 : (16 : ℝ) < 2 ^ (1024 : ℤ) := by norm_num
  have lo := mul_le_mul_of_nonneg_right c1 hk.le
  have hi : |val c| * 2 ^ k ≤ 16 := by
    have := mul_le_mul c2 q2 hk.le (by norm_num); linarith only [this]
  obtain ⟨f', v'⟩ := shift_word fc (k := k) (q3.trans c1) (q1.trans lo) (hi.trans_lt q4)
  -- a binary64 `z` whose value over `2^k` is in range is scaled back
  have back : ∀ z : Binary64, Fin64 z → 1 / 4 ≤ |val z / 2 ^ k| → |val z / 2 ^ k| ≤ 16 →
      ∃ y : Binary64, Fin64 y ∧ val y = val z / 2 ^ k := by
    intro z fz z1 z2
    have e : val z / 2 ^ k = val z * 2 ^ (-k) := by rw [zpow_neg, div_eq_mul_inv]
    have az : |val z / 2 ^ k| = |val z| * 2 ^ (-k) := by rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
    have az' : |val z| = |val z / 2 ^ k| * 2 ^ k := by
      rw [abs_div, abs_of_pos hk, div_mul_cancel₀ _ hk.ne']
    rw [e]
    exact ⟨_, shift_word fz (k := -k) (by rw [az']; exact q1.trans (mul_le_mul_of_nonneg_right z1 hk.le))
      (by rw [← az]; exact q3.trans z1) (by rw [← az]; exact z2.trans_lt q4)⟩
  have ev : v * 2 ^ k / 2 ^ k = v := mul_div_cancel_right₀ _ hk.ne'
  have ec : val c * 2 ^ k / 2 ^ k = val c := mul_div_cancel_right₀ _ hk.ne'
  refine ⟨f', by rw [v']; exact mul_ne_zero c0 hk.ne', fun z fz => ?_, ?_, fun z fz hz => ?_⟩
  · rw [v']
    have mid : ∀ t : ℝ, val c < t ∧ t < v ∨ v < t ∧ t < val c → 1 / 4 ≤ |t| ∧ |t| ≤ 16 := by
      intro t ht
      rcases lt_or_ge v 0 with hv | hv
      · have hc : val c < 0 := by
          by_contra hc; exact absurd hcv (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) hv.le))
        rw [abs_of_neg hv] at h1 h2
        rw [abs_of_neg hc] at c1 c2
        rw [abs_of_neg (by rcases ht with t | t <;> linarith only [t.1, t.2, hv, hc])]
        constructor <;> rcases ht with t | t <;> linarith only [t.1, t.2, h1, h2, c1, c2]
      · have hc : 0 < val c := by
          by_contra hc; exact absurd hcv (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hv))
        rw [abs_of_nonneg hv] at h1 h2
        rw [abs_of_pos hc] at c1 c2
        rw [abs_of_pos (by rcases ht with t | t <;> linarith only [t.1, t.2, h1, hc])]
        constructor <;> rcases ht with t | t <;> linarith only [t.1, t.2, h1, h2, c1, c2]
    constructor
    · intro hz
      by_contra hc
      have a := (lt_div_iff₀ hk).2 hz
      have b := (div_lt_iff₀ hk).2 (not_le.1 hc)
      obtain ⟨m1, m2⟩ := mid _ (.inl ⟨a, b⟩)
      obtain ⟨y, fy, vy⟩ := back z fz m1 m2
      have := (hg y fy).1 (by rw [vy]; exact a)
      rw [vy] at this
      exact absurd b (not_lt.2 this)
    · intro hz
      by_contra hc
      have a := (div_lt_iff₀ hk).2 hz
      have b := (lt_div_iff₀ hk).2 (not_le.1 hc)
      obtain ⟨m1, m2⟩ := mid _ (.inr ⟨b, a⟩)
      obtain ⟨y, fy, vy⟩ := back z fz m1 m2
      have := (hg y fy).2 (by rw [vy]; exact a)
      rw [vy] at this
      exact absurd b (not_lt.2 this)
  · rw [v', ← sub_mul]; exact signW_mul hs hk
  · obtain ⟨y, fy, vy⟩ := back z fz (by rw [hz, ev]; exact h1.le) (by rw [hz, ev]; exact h2.le)
    exact hn y fy (by rw [vy, hz, ev])

end Mathri.F64
