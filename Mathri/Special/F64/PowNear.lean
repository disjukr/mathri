/-
The slow path of `mathri_pow_p0` (`Mathri.Pow.pdMagW`) for a value next to a power: its result is within an ulp of any
`r` between `a^y` and `(1 + 2^-72) a^y`, or below `2^-1075` (`pow_near`).
-/
module

public import Mathri.Pow.F64.P0.Spec
public import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Big
import Mathri.F64.Word
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst)

variable {nf : Bool}

set_option exponentiation.threshold 3000

private theorem word_eq (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    ofW64 (pdMagWord nf L E ax y) = pdMag nf L E ax y := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pdMagWord pdMag pdScale pdW pdY pdFl pdTl pdTh pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]

set_option maxRecDepth 100000 in
private theorem w1024p_spec : Fin64 (d64 w1024p) ∧ val (d64 w1024p) = 1024 + 1 / 2 ^ 41 := by
  have := of_decodes (w := w1024p) (q := 1024 + 1 / 2 ^ 41) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem inf_ok {r : ℝ} (h : (2 : ℝ) ^ (1024 : ℤ) ≤ r) : Close64 (ofW64 0x7ff0000000000000#64) r 0 := by
  have r0 : 0 < r := (two_zpow_pos _).trans_le h
  refine .inr ⟨by unfold infOf64; rw [ite_eq_right (not_lt.2 r0.le)]; rfl, ?_⟩
  have hu : 0 ≤ ulp r := (two_zpow_pos _).le.trans (ulp64_ge_min _)
  have h2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
  have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
  rw [abs_of_pos r0, zpow_zero, one_mul, max64_def]
  linarith only [h, hu, h2, h3]

/-- The core at an exponent next to `y·log2 a`. -/
private theorem mag_near {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hy : |val y| ≤ 2 ^ 64) {D : ℝ} (d0 : val y * Real.logb 2 (val (ofW64 ax)) ≤ D)
    (d1 : D ≤ val y * Real.logb 2 (val (ofW64 ax)) + 3 / 2 ^ 73) : Close64 (pdMag nf L E ax y) ((2 : ℝ) ^ D) 0 := by
  obtain ⟨fth, hcr⟩ := pd_crude (nf := nf) hL hx hpos fy hy
  obtain ⟨fc, vc⟩ := w1024p_spec
  obtain ⟨fd, vd⟩ := wM1075_spec
  have pt := pd_t (nf := nf) hL hx hpos fy hy
  generalize val y * Real.logb 2 (val (ofW64 ax)) = X at *
  unfold pdMag
  by_cases c1 : val (pdTh nf L ax y) < 1024 + 1 / 2 ^ 41
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1))]
    by_cases c2 : -1075 < val (pdTh nf L ax y)
    · rw [ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; exact c2))]
      obtain ⟨-, ftl, htl, het⟩ := pt (by rw [abs_le]; constructor <;> linarith only [c1, c2])
      have hXb : |X| ≤ 1077 := by
        have := abs_le_of_sub (show |X - (val (pdTh nf L ax y) + val (pdTl nf L ax y))| ≤
          37 / 2 ^ 69 * |X| + 1 / 2 ^ 90 by rwa [abs_sub_comm])
        have h2 : |val (pdTh nf L ax y) + val (pdTl nf L ax y)| ≤ 1076 := by
          rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c2]
        linarith only [this, h2]
      refine pd_main hE fth ftl c2 (by linarith only [c1]) (htl.trans (by norm_num)) ?_
      obtain ⟨a, b⟩ := abs_le.1 het
      rw [abs_le]; constructor <;> linarith only [a, b, hXb, d0, d1]
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fd fth).1 h; rwa [vd] at this))]
      have hX : D ≤ ((-1074 : ℤ) : ℝ) := by
        have h1 : |val (pdTh nf L ax y)| = -val (pdTh nf L ax y) := abs_of_neg (by linarith only [c2])
        rw [h1] at hcr
        have := (abs_le.1 hcr).2
        push_cast
        linarith only [this, c2, d1]
      have h0 : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
      refine Or.inl ⟨h0.1, ?_⟩
      rw [h0.2, zero_sub, abs_neg, abs_of_pos (Mathri.Real.two_rpow_pos D), zpow_zero, one_mul]
      have := Mathri.Real.two_rpow_le hX
      rw [Real.rpow_intCast] at this
      exact this.trans (ulp64_ge_min _)
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    refine inf_ok ?_
    have hX : ((1024 : ℤ) : ℝ) ≤ D := by
      push_cast
      by_cases c3 : 1025 ≤ val (pdTh nf L ax y)
      · have h1 : |val (pdTh nf L ax y)| = val (pdTh nf L ax y) := abs_of_pos (by linarith only [c3])
        rw [h1] at hcr
        have := (abs_le.1 hcr).1
        linarith only [this, c3, d0]
      · push Not at c3
        obtain ⟨-, -, htl, het⟩ := pt (by rw [abs_le]; constructor <;> linarith only [c1, c3])
        have hXb : |X| ≤ 1026 := by
          have := abs_le_of_sub (show |X - (val (pdTh nf L ax y) + val (pdTl nf L ax y))| ≤
            37 / 2 ^ 69 * |X| + 1 / 2 ^ 90 by rwa [abs_sub_comm])
          have h2 : |val (pdTh nf L ax y) + val (pdTl nf L ax y)| ≤ 1025.5 := by
            rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c3]
          linarith only [this, h2]
        obtain ⟨a, -⟩ := abs_le.1 htl
        obtain ⟨-, b⟩ := abs_le.1 het
        linarith only [a, b, c1, hXb, d0]
    have := Mathri.Real.two_rpow_le hX
    rwa [Real.rpow_intCast] at this

/-- Both values below `2^-1075`. -/
private theorem tiny_ok {z : Binary64} {p r : ℝ} (p0 : 0 < p) (h : Close64 z p 0) (pr : p ≤ r) (r1 : r ≤ 2 ^ (-1075 : ℤ)) :
    Close64 z r 0 := by
  have g0 := two_zpow_pos (-1075 : ℤ)
  have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have hu : ulp p ≤ 2 ^ (-1074 : ℤ) := ulp_le_of_lt (E := -1021) p0.ne' le_rfl (by
    rw [abs_of_pos p0]
    exact (pr.trans r1).trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  rw [Close64, zpow_zero, one_mul] at h
  rcases h with ⟨f, h⟩ | ⟨-, h⟩
  · refine .inl ⟨f, ?_⟩
    rw [zpow_zero, one_mul]
    refine le_trans ?_ (ulp64_ge_min _)
    obtain ⟨M, x, hM, -, hx⟩ := onGrid_val f
    obtain ⟨n, hn⟩ : ∃ n : ℕ, x = n + -1074 := ⟨(x + 1074).toNat, by omega⟩
    have hz : val z = ((M * 2 ^ n : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [hM, hn, zpow_add₀ (by norm_num)]; push_cast; rw [zpow_natCast]; ring
    obtain ⟨a, b⟩ := abs_le.1 (h.trans hu)
    generalize M * 2 ^ n = m at hz
    rw [hz] at a b ⊢
    have t0 := two_zpow_pos (-1074 : ℤ)
    have m0 : -1 < m := by
      have : (((-1 : ℤ)) : ℝ) * 2 ^ (-1074 : ℤ) < (m : ℝ) * 2 ^ (-1074 : ℤ) := by push_cast; linarith only [a, p0]
      exact_mod_cast lt_of_mul_lt_mul_right this t0.le
    have m1 : m < 2 := by
      have : (m : ℝ) * 2 ^ (-1074 : ℤ) < (((2 : ℤ)) : ℝ) * 2 ^ (-1074 : ℤ) := by push_cast; linarith only [b, pr, r1, e, g0]
      exact_mod_cast lt_of_mul_lt_mul_right this t0.le
    rw [abs_le]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · push_cast; constructor <;> linarith only [pr, r1, e, g0, p0]
    · push_cast; constructor <;> linarith only [pr, r1, e, g0, p0]
  · exfalso
    rw [abs_of_pos p0, max64_def] at h
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 := by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1075 : ℤ) ≤ 0 by norm_num)
    have n : (3 : ℝ) ≤ 2 ^ 1024 - 2 ^ 971 := by norm_num
    linarith only [h, hu, pr, r1, e, this, n]

/-- Both values beyond the largest. -/
private theorem big_ok {z : Binary64} {p r : ℝ} (h : Close64 z p 0) (pb : (2 : ℝ) ^ (1026 : ℤ) ≤ p) (pr : p ≤ r) :
    Close64 z r 0 := by
  have p0 : 0 < p := (two_zpow_pos _).trans_le pb
  have e : (2 : ℝ) ^ (1026 : ℤ) = 4 * 2 ^ 1024 := by
    rw [show (1026 : ℤ) = 2 + 1024 by norm_num, zpow_add₀ (by norm_num)]; norm_cast
  rcases h with ⟨f, h⟩ | ⟨h, -⟩
  · exfalso
    obtain ⟨k, k1, k2⟩ := exists_mem_Ico_zpow p0 (by norm_num : (1 : ℝ) < 2)
    have k0 : 0 ≤ k := by
      by_contra g
      have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1026 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith only [this, pb, k2]
    have u := ulp_le_of_lt (E := k + 1) p0.ne' (by omega) (by rw [abs_of_pos p0]; exact k2)
    have u2 : (2 : ℝ) ^ (k + 1 - 53) ≤ 1 / 2 * 2 ^ k := by
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have m := (le_abs_self _).trans (abs_val_le_max f)
    have m2 := max_lt_two_1024
    rw [zpow_zero, one_mul] at h
    have := (abs_le.1 h).1
    have g : (0 : ℝ) < 2 ^ 1024 := by positivity
    linarith only [this, u, u2, k1, m, m2, pb, e, g]
  · have e2 : infOf64 p = ofW64 0x7ff0000000000000#64 := by unfold infOf64; rw [ite_eq_right (not_lt.2 p0.le)]; rfl
    rw [h, e2]
    exact inf_ok (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (pb.trans pr))

/-- **The slow path next to a power.** -/
theorem pow_near {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) {r : ℝ}
    (h1 : val (ofW64 ax) ^ val y ≤ r) (h2 : r ≤ (1 + 1 / 2 ^ 72) * val (ofW64 ax) ^ val y ∨ r ≤ 2 ^ (-1075 : ℤ)) :
    Close64 (ofW64 (pdMagW nf L E ax y)) r 0 := by
  have p0 : 0 < val (ofW64 ax) ^ val y := Real.rpow_pos_of_pos hpos _
  have r0 : 0 < r := p0.trans_le h1
  have H := (pdMagW_p0 (nf := nf) hL hE hx hpos fy).2
  rcases h2 with h2 | h2
  swap
  · exact tiny_ok p0 H h1 h2
  have hay := ax_toNatD y
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · -- `|y| < 2^64`
    have hy : |val y| ≤ 2 ^ 64 := by
      rw [hay] at hs
      have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hs
      have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
      rw [h2] at h1; exact h1.le
    have eD : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb (by norm_num) (by norm_num) r0
    have l0 := Real.log_two_gt_d9
    have lp : (0 : ℝ) < Real.log 2 := by linarith only [l0]
    have eX : val y * Real.logb 2 (val (ofW64 ax)) = Real.logb 2 (val (ofW64 ax) ^ val y) := (Real.logb_rpow_eq_mul_logb_of_pos hpos).symm
    have d0 : val y * Real.logb 2 (val (ofW64 ax)) ≤ Real.logb 2 r := by
      rw [eX]; exact Real.logb_le_logb_of_le (by norm_num) p0 h1
    have d1 : Real.logb 2 r ≤ val y * Real.logb 2 (val (ofW64 ax)) + 3 / 2 ^ 73 := by
      have a := Real.logb_le_logb_of_le (b := 2) (by norm_num) r0 h2
      rw [Real.logb_mul (by positivity) p0.ne', ← eX] at a
      have b : Real.logb 2 (1 + 1 / 2 ^ 72) ≤ 3 / 2 ^ 73 := by
        rw [Real.logb, div_le_iff₀ lp]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 2 ^ 72 by positivity)
        linarith only [this, l0]
      linarith only [a, b]
    have c := close64_abs r0 (eD ▸ mag_near (nf := nf) hL hE hx hpos fy hy d0 d1)
    rw [← word_eq, word64_ofW64] at c
    unfold pdMagW
    rw [ite_eq_left (decide_eq_true hs)]
    exact c
  · have hy : 2 ^ 64 ≤ |val y| := by
      rw [hay] at hs
      have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
      rcases Nat.lt_or_eq_of_le (not_lt.1 hs) with h | h
      · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.2 h); rw [h2] at this
        exact this.le
      · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.1 h.symm); rw [h2] at this
        exact this.ge
    by_cases a1 : val (ofW64 ax) = 1
    · have w : ax = 0x3ff0000000000000#64 := by
        have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
        have hax63 : ax.toNat < 2 ^ 63 := by
          have := (val_word_sign (ofW64 ax) hx).2.1
          rw [hxw] at this
          by_contra h; push Not at h; linarith only [this h, hpos]
        obtain ⟨w1, -, w3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
        have h2 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
        rw [hxw, Nat.mod_eq_of_lt hax63, h2, a1, abs_one] at w1 w3
        rcases lt_trichotomy ax.toNat 0x3ff0000000000000 with h | h | h
        · exact absurd (w1 h) (lt_irrefl _)
        · exact BitVec.eq_of_toNat_eq h
        · exact absurd (w3 h) (lt_irrefl _)
      have o := of_toRat64' (v := ofW64 0x3ff0000000000000#64) (q := 1) (by decide +kernel)
      rw [a1, Real.one_rpow] at h1 h2
      unfold pdMagW
      rw [ite_eq_right (by simp only [hs, decide_false, Bool.false_eq_true, not_false_eq_true]), ite_eq_left (decide_eq_true w)]
      refine .inl ⟨o.1, ?_⟩
      have u := ulp_ge r
      rw [o.2, zpow_zero, one_mul, Rat.cast_one, abs_le]
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos r0] at u
      constructor <;> linarith only [u, h1, h2]
    · obtain ⟨b1, b2⟩ := pd_big (onGrid_val hx) hpos a1 hy
      by_cases c : val (ofW64 ax) < 1 ↔ val y < 0
      · refine big_ok H (le_trans ?_ (b1 c)) h1
        rw [← Real.rpow_intCast]; exact Mathri.Real.two_rpow_le (by norm_num)
      · refine tiny_ok p0 H h1 (h2.trans ?_)
        have := b2 c
        have m : (2 : ℝ) ^ (-2048 : ℝ) ≤ 1 / 2 * 2 ^ (-1075 : ℤ) := by
          rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), ← Real.rpow_intCast]
          exact Mathri.Real.two_rpow_le (by norm_num)
        have g := two_zpow_pos (-1075 : ℤ)
        generalize (2 : ℝ) ^ (-1075 : ℤ) = G at *
        generalize val (ofW64 ax) ^ val y = p at *
        generalize (2 : ℝ) ^ (-2048 : ℝ) = w at *
        linarith only [this, m, g]

end Mathri.Special.F64
