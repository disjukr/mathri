/-
The results next to zero of the FMA-free `atan2` and `atan2pi` of every rounding mode: where `nfTny`
holds, `x > 0`, `|y/x| < 2^-1075` (`nfTny_spec`), and any `v` of the sign of `y` with `|v| < 2^-1075`
rounds as `±2^-1200` does (`nfTnyR_isRound`).
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Fn
public import Mathri.F64.Directed
public import Mathri.Real.Atan2
import Mathri.Atan2.F64.AnyMode.NoFma.Quot
import Mathri.F64.CellSigned
import Mathri.F64.Mode
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Bits
public import Mathri.F64.Interval
import Mathri.F64.Ops
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private theorem tny_hi (a : ℕ) : wordVal a < 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1022) := by
  by_cases h : a < 2 ^ 52
  · rw [show a / 2 ^ 52 = 0 by omega]
    unfold wordVal
    rw [ite_eq_left h]
    have c : (a : ℝ) < 2 ^ 52 := by exact_mod_cast h
    calc (a : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
          mul_lt_mul_of_pos_right c (two_zpow_pos _)
      _ = _ := by norm_num
  · rw [nf_split (by omega)]
    have c : (2 ^ 52 + ((a % 2 ^ 52 : ℕ) : ℝ)) < 2 ^ 53 := by
      have : ((a % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt a (by positivity)
      linarith only [this]
    refine (mul_lt_mul_of_pos_right c (two_zpow_pos _)).trans_eq ?_
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; omega

private theorem tny_lo {a : ℕ} (h : 2 ^ 52 ≤ a) :
    (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ wordVal a := by
  rw [nf_split h]
  have e : (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1023) =
      2 ^ 52 * 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; omega
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (two_zpow_pos _).le

/-- What `nfTny` says. -/
theorem nfTny_spec {y x : Binary64} (h : nfTny y x = true) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ 0 < val x ∧ |val y| < val x / 2 ^ 1075 := by
  unfold nfTny at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at h
  obtain ⟨hx, hy0, hg⟩ := h
  have bx : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold bits64
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have ay : (bits64 y &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63 :=
    word64_abs_toNat y
  rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl, bx] at hx
  rw [show (0#64).toNat = 0 from rfl, ay] at hy0
  rw [BitVec.toNat_add, ay, show (0x4350000000000000#64).toNat = 0x4350000000000000 from rfl,
    Nat.mod_eq_of_lt (by omega), bx] at hg
  have fx : Fin64 x := by
    unfold Fin64
    rw [fin_iff_word64]; omega
  have fy : Fin64 y := by
    unfold Fin64
    rw [fin_iff_word64]; omega
  have vx : val x = wordVal (ExecFloat.Binary.toNatBits x) := val_eq_wordVal fx (by omega)
  obtain ⟨fw, vw⟩ : Fin64 (d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63)) ∧
      val (d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63)) =
        wordVal (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
    have h1 : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 := by omega
    have f : Fin64 (d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63)) := fin_of_word h1
    have e : ExecFloat.Binary.toNatBits (d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63)) =
        ExecFloat.Binary.toNatBits y % 2 ^ 63 := bits_lt64 _ (by omega)
    exact ⟨f, by rw [val_eq_wordVal f (by rw [e]; omega), e]⟩
  have s := val_word_sign y fy
  have ay' : |val y| = wordVal (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
    have v0 : 0 ≤ wordVal (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
      have e0 : wordVal 0 = 0 := by unfold wordVal; norm_num
      exact e0 ▸ wordVal_le (Nat.zero_le _)
    have key : d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63) = y ∨
        d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63) = -y := by
      have hw := toNatBits_lt64 y
      by_cases c : ExecFloat.Binary.toNatBits y < 2 ^ 63
      · left
        rw [Nat.mod_eq_of_lt c]
        exact ExecFloat.Binary.ofNatBits_toNatBits y
      · right
        have m := sp64_sign_mask _ hw
        rw [ite_eq_right c] at m
        have e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y % 2 ^ 63) =
            (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) ^^^ 0x8000000000000000#64 := by
          have k : ∀ w : BitVec 64,
              w &&& 0x7fffffffffffffff#64 = w ^^^ (w &&& 0x8000000000000000#64) := fun w => by
            rw [show (0x7fffffffffffffff#64) = ~~~(0x8000000000000000#64) by decide]
            ext i hi
            simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]
            generalize (0x8000000000000000#64)[i] = b
            cases w[i] <;> cases b <;> rfl
          rw [← m, ← k]
          apply BitVec.eq_of_toNat_eq
          rw [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&&
              0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63 from
              word64_abs_toNat y, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have e' := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e'
        rw [e']
        exact sp64_xor_neg y
    rcases key with k | k
    · rw [k] at vw; rw [vw, abs_of_nonneg v0]
    · rw [k] at vw
      have : val y = -wordVal (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
        rw [← vw, val_neg fy, neg_neg]
      rw [this, abs_neg, abs_of_nonneg v0]
  have y0 : val y ≠ 0 := s.2.2.1 (by omega)
  have ex : ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 + 1077 ≤
      ExecFloat.Binary.toNatBits x / 2 ^ 52 := by omega
  have lx := tny_lo (a := ExecFloat.Binary.toNatBits x) (by omega)
  have hy := tny_hi (ExecFloat.Binary.toNatBits y % 2 ^ 63)
  have xp : 0 < val x := by rw [vx]; exact lt_of_lt_of_le (two_zpow_pos _) lx
  refine ⟨fy, fx, y0, xp, ?_⟩
  rw [ay', vx, lt_div_iff₀ (by positivity)]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hy (by positivity)) (le_trans ?_ lx)
  rw [show (2 : ℝ) ^ 1075 = 2 ^ (1075 : ℤ) by rw [zpow_ofNat], ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem tnyW (neg : Bool) (m : Mode) :
    signBit (ExecFloat.Binary.mul (d64 (if neg then 0x9a70000000000000 else 0x1a70000000000000))
      (d64 wNfTny) m) = neg := by
  cases neg <;> cases m <;> decide +kernel

/-- **`nfTnyR` is the rounding** of any `v` of the sign of `y` below half the least subnormal. -/
theorem nfTnyR_isRound (m : Mode) {y : Binary64} (fy : Fin64 y) (y0 : val y ≠ 0) {v : ℝ}
    (hs : v < 0 ↔ val y < 0) (v0 : v ≠ 0) (hv : |v| < 1 / 2 ^ 1075) : IsRound m v (nfTnyR m y) := by
  obtain ⟨neg, hn⟩ : ∃ neg : Bool, neg = decide (val y < 0) := ⟨_, rfl⟩
  have s := val_word_sign y fy
  have word : (0x1a70000000000000#64 ||| (bits64 y &&& 0x8000000000000000#64)).toNat =
      if neg then 0x9a70000000000000 else 0x1a70000000000000 := by
    have h := sp64_sign_mask _ (toNatBits_lt64 y)
    change bits64 y &&& 0x8000000000000000#64 = _ at h
    rw [h, hn]
    by_cases c : ExecFloat.Binary.toNatBits y < 2 ^ 63
    · have p : ¬ val y < 0 := not_lt.2 (s.1 c)
      rw [ite_eq_left c, decide_eq_false p]; rfl
    · have p : val y < 0 := lt_of_le_of_ne (s.2.1 (by omega)) y0
      rw [ite_eq_right c, decide_eq_true p]; rfl
  obtain ⟨fa, va⟩ : Fin64 (nfTnyA y) ∧ val (nfTnyA y) = (if neg then -1 else 1) / 2 ^ 600 := by
    unfold nfTnyA
    rw [word]
    cases neg
    · have := of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
      refine ⟨this.1, this.2.trans ?_⟩
      norm_num
    · have := of_decodes (w := 0x9a70000000000000) (q := -1 / 2 ^ 600) (by decide +kernel)
      refine ⟨this.1, this.2.trans ?_⟩
      norm_num
  obtain ⟨fb, vb⟩ : Fin64 (d64 wNfTny) ∧ val (d64 wNfTny) = 1 / 2 ^ 600 := by
    have := of_decodes (w := wNfTny) (q := 1 / 2 ^ 600) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have pv : val (nfTnyA y) * val (d64 wNfTny) = (if neg then -1 else 1) / 2 ^ 1200 := by
    rw [va, vb]; cases neg <;> norm_num
  have pa : |val (nfTnyA y) * val (d64 wNfTny)| = 1 / 2 ^ 1200 := by
    rw [pv]; cases neg <;> norm_num [abs_div, abs_neg]
  obtain ⟨fr, vr⟩ := mulM_spec m fa fb (by
    rw [pa]
    exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1200 ≤ 1)
      (one_le_zpow₀ (by norm_num) (by norm_num)))
  have g1 : g54 1 = 1 / 2 ^ 1075 := by
    unfold g54
    rw [ite_eq_left (by norm_num), Nat.cast_one, one_mul, zpow_neg, one_div]
    norm_num
  have g0 : g54 0 = 0 := by
    unfold g54
    rw [ite_eq_left (by norm_num), Nat.cast_zero, zero_mul]
  have nv : v < 0 ↔ neg = true := by rw [hs, hn, decide_eq_true_eq]
  have same : Model.roundAt fmt (val (nfTnyA y) * val (d64 wNfTny)) m = Model.roundAt fmt v m := by
    refine roundAt_eq_of_cell_signed m 0 ?_ ?_ ?_ ?_ ?_
    · rw [nv, pv]; cases neg <;> norm_num [neg_div]
    · rw [g0, pa]; positivity
    · rw [zero_add, g1, pa]
      exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
    · rw [g0]; exact abs_pos.2 v0
    · rw [zero_add, g1]; exact hv
  have size : |Model.roundAt fmt v m| ≤ maxR := by
    rw [← same, ← vr]; exact abs_val_le_max fr
  unfold IsRound
  rw [ite_eq_left size]
  refine ⟨fr, vr.trans same, fun _ => ?_⟩
  have e : signBit (nfTnyR m y) = neg := by
    unfold nfTnyR nfTnyA
    rw [word]; exact tnyW neg m
  rw [e, nv]

/-- **`nfTnyR` is faithful** to such a `v`. -/
theorem nfTnyR_faithful (m : Mode) {y : Binary64} (fy : Fin64 y) (y0 : val y ≠ 0) {v : ℝ}
    (hs : v < 0 ↔ val y < 0) (v0 : v ≠ 0) (hv : |v| < 1 / 2 ^ 1075) :
    Fin64 (nfTnyR m y) ∧ |val (nfTnyR m y) - v| ≤ ulp v := by
  have h := nfTnyR_isRound m fy y0 hs v0 hv
  have one : (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) := by
    rw [zpow_neg, one_div]; norm_num
  have grid : OnGrid (2 ^ (-1074 : ℤ)) := by
    have := onGrid_of_int 1 (-1074) (by decide) (by decide)
    rwa [Int.cast_one, one_mul] at this
  have small : |v| ≤ 2 ^ (-1074 : ℤ) := by
    rw [← one]
    exact hv.le.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have z0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m (by
    have := onGrid_of_int 0 0 (by decide) (by decide)
    rwa [Int.cast_zero, zero_mul] at this)
  have up : Model.roundAt fmt (2 ^ (-1074 : ℤ)) m = 2 ^ (-1074 : ℤ) := roundAtM_of_onGrid m grid
  have dn : Model.roundAt fmt (-2 ^ (-1074 : ℤ)) m = -2 ^ (-1074 : ℤ) :=
    roundAtM_of_onGrid m (onGrid_neg grid)
  have low : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
    obtain ⟨c, c0, hc, -, -⟩ := ulp_spec v
    rw [hc]; exact zpow_le_zpow_right₀ (by norm_num) c0
  have size : |Model.roundAt fmt v m| ≤ maxR := by
    have a := abs_le.1 small
    have b := Model.roundAt_mono fmt a.1 m
    have c := Model.roundAt_mono fmt a.2 m
    rw [dn] at b; rw [up] at c
    refine (abs_le.2 ⟨b, c⟩).trans ?_
    rw [show maxR = (Model.posMaxFinite fmt).toReal from rfl, posMax_eq]
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1074 : ℤ) ≤ 0 by norm_num)) ?_
    rw [zpow_zero]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 9007199254740991 * 1)
      (mul_le_mul_of_nonneg_left (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num))
  unfold IsRound at h
  rw [ite_eq_left size] at h
  obtain ⟨fr, vr, -⟩ := h
  refine ⟨fr, le_trans ?_ low⟩
  rw [vr, abs_le]
  have a := abs_le.1 small
  rcases lt_or_gt_of_ne v0 with n | p
  · have b := Model.roundAt_mono fmt a.1 m
    have c := Model.roundAt_mono fmt n.le m
    rw [dn] at b; rw [z0] at c
    constructor <;> linarith only [b, c, a.1, n, two_zpow_pos (-1074)]
  · have b := Model.roundAt_mono fmt p.le m
    have c := Model.roundAt_mono fmt a.2 m
    rw [z0] at b; rw [up] at c
    constructor <;> linarith only [b, c, a.2, p, two_zpow_pos (-1074)]

/-- Where `nfTny` holds, `atan2` has the sign of `y` and is below half the least subnormal. -/
theorem nfTny_angle {y x : Binary64} (h : nfTny y x = true) :
    (atan2R (val y) (val x) < 0 ↔ val y < 0) ∧ atan2R (val y) (val x) ≠ 0 ∧
      |atan2R (val y) (val x)| < 1 / 2 ^ 1075 := by
  obtain ⟨-, -, y0, x0, hy⟩ := nfTny_spec h
  have e : atan2R (val y) (val x) = Real.arctan (val y / val x) := by
    unfold Mathri.Real.atan2R; rw [ite_eq_left x0]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.arctan_lt_zero, div_neg_iff]
    constructor
    · rintro (⟨-, b⟩ | ⟨a, -⟩)
      · exact absurd b (not_lt.2 x0.le)
      · exact a
    · exact fun a => .inr ⟨a, x0⟩
  · rw [Ne, Real.arctan_eq_zero_iff]
    exact div_ne_zero y0 x0.ne'
  · refine (Mathri.Real.abs_arctan_le _).trans_lt ?_
    rw [abs_div, abs_of_pos x0, div_lt_iff₀ x0, one_div_mul_eq_div]
    exact hy

/-- The word of the lower end next to zero: `0`, or the negated least subnormal. -/
def nfTnyLoW (y : Binary64) : BitVec 64 :=
  if (bits64 y).toNat < (0x8000000000000000#64).toNat then 0#64 else 0x8000000000000001#64

/-- The word of the upper end: the least subnormal, or `-0`. -/
def nfTnyHiW (y : Binary64) : BitVec 64 :=
  if (bits64 y).toNat < (0x8000000000000000#64).toNat then 1#64 else 0x8000000000000000#64

/-- **The ends next to zero** enclose any `v` of the sign of `y` below half the least subnormal. -/
theorem nfTny_enclX {y : Binary64} (fy : Fin64 y) (y0 : val y ≠ 0) {v : ℝ} (hs : v < 0 ↔ val y < 0)
    (v0 : v ≠ 0) (hv : |v| < 1 / 2 ^ 1075) :
    EnclX (d64 (nfTnyLoW y).toNat) (d64 (nfTnyHiW y).toNat) v := by
  have s := val_word_sign y fy
  have bx : (bits64 y).toNat = ExecFloat.Binary.toNatBits y := by
    unfold bits64
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y)]
  have one : (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) := by
    rw [zpow_neg, one_div]; norm_num
  have small : |v| < 2 ^ (-1074 : ℤ) := by
    rw [← one]
    exact hv.trans_le (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  -- no binary64 strictly between `0` and the least subnormal
  have gap : ∀ z : Binary64, Fin64 z → 0 < |val z| → 2 ^ (-1074 : ℤ) ≤ |val z| := by
    intro z fz p
    obtain ⟨k, j, e, -, hj⟩ := onGrid_val fz
    have k0 : k ≠ 0 := by
      intro c
      rw [e, c, Int.cast_zero, zero_mul, abs_zero] at p
      exact lt_irrefl _ p
    have k1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs k0
    rw [e, abs_mul, abs_of_pos (two_zpow_pos j)]
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) hj
      _ = 1 * 2 ^ j := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 (two_zpow_pos j).le
  have W : ∀ (w : ℕ) (q : ℚ), decodes w q = true → Fin64 (d64 w) ∧ val (d64 w) = q :=
    fun w q h => of_decodes h
  obtain ⟨f0, v00⟩ := W 0 0 (by decide +kernel)
  obtain ⟨f1, v1⟩ := W 1 (1 / 2 ^ 1074) (by decide +kernel)
  obtain ⟨fm1, vm1⟩ := W 0x8000000000000001 (-1 / 2 ^ 1074) (by decide +kernel)
  obtain ⟨fm0, vm0⟩ := W 0x8000000000000000 0 (by decide +kernel)
  have c1 : val (d64 1) = 2 ^ (-1074 : ℤ) := by rw [v1, ← one]; norm_num
  have c2 : val (d64 0x8000000000000001) = -2 ^ (-1074 : ℤ) := by rw [vm1, ← one]; norm_num
  rw [Rat.cast_zero] at v00 vm0
  have nv : ∀ z : Binary64, Fin64 z → val z = v → False := fun z fz h => by
    have := gap z fz (by rw [h]; exact abs_pos.2 v0)
    rw [h] at this
    exact absurd small (not_lt.2 this)
  by_cases c : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · have p : ¬ val y < 0 := not_lt.2 (s.1 c)
    have vp : 0 < v := lt_of_le_of_ne (not_lt.1 fun h => p (hs.1 h)) (Ne.symm v0)
    have el : (nfTnyLoW y).toNat = 0 := by
      unfold nfTnyLoW
      rw [bx, ite_eq_left (show _ < (0x8000000000000000#64).toNat from c)]; rfl
    have eh : (nfTnyHiW y).toNat = 1 := by
      unfold nfTnyHiW
      rw [bx, ite_eq_left (show _ < (0x8000000000000000#64).toNat from c)]; rfl
    rw [el, eh]
    have vs : v < 2 ^ (-1074 : ℤ) := (le_abs_self v).trans_lt small
    refine ⟨⟨.inr ⟨f0, by rw [v00]; exact vp.le⟩, .inr ⟨f1, by rw [c1]; exact vs.le⟩, ?_⟩,
      fun _ z fz h => nv z fz h, fun _ _ _ => by decide, fun n => absurd vp (not_lt.2 n.le)⟩
    intro z fz a b
    have a' : 0 < val z := by
      rcases a with h | ⟨-, h⟩
      · exact absurd h (fun e => ninf_not_fin (e ▸ f0))
      · rwa [v00] at h
    have b' : val z < 2 ^ (-1074 : ℤ) := by
      rcases b with h | ⟨-, h⟩
      · exact absurd h (fun e => pinf_not_fin (e ▸ f1))
      · rwa [c1] at h
    have := gap z fz (abs_pos.2 a'.ne')
    rw [abs_of_pos a'] at this
    exact absurd b' (not_lt.2 this)
  · have p : val y < 0 := lt_of_le_of_ne (s.2.1 (by omega)) y0
    have vn : v < 0 := hs.2 p
    have el : (nfTnyLoW y).toNat = 0x8000000000000001 := by
      unfold nfTnyLoW
      rw [bx, ite_eq_right (show ¬ _ < (0x8000000000000000#64).toNat from c)]; rfl
    have eh : (nfTnyHiW y).toNat = 0x8000000000000000 := by
      unfold nfTnyHiW
      rw [bx, ite_eq_right (show ¬ _ < (0x8000000000000000#64).toNat from c)]; rfl
    rw [el, eh]
    have vs : -2 ^ (-1074 : ℤ) < v := by
      have := (neg_le_abs v).trans_lt small
      linarith only [this]
    refine ⟨⟨.inr ⟨fm1, by rw [c2]; exact vs.le⟩, .inr ⟨fm0, by rw [vm0]; exact vn.le⟩, ?_⟩,
      fun _ z fz h => nv z fz h, fun n => absurd vn (not_lt.2 n.le), fun _ _ _ => by decide⟩
    intro z fz a b
    have a' : -2 ^ (-1074 : ℤ) < val z := by
      rcases a with h | ⟨-, h⟩
      · exact absurd h (fun e => ninf_not_fin (e ▸ fm1))
      · rwa [c2] at h
    have b' : val z < 0 := by
      rcases b with h | ⟨-, h⟩
      · exact absurd h (fun e => pinf_not_fin (e ▸ fm0))
      · rwa [vm0] at h
    have := gap z fz (abs_pos.2 b'.ne)
    rw [abs_of_neg b'] at this
    linarith only [this, a']

end Mathri.Atan2.F64.AnyMode
