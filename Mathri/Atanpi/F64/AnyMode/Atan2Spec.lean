/-
The programs of `Mathri.Atanpi.F64.AnyMode.Atan2Fn` in the directed modes: of finite inputs, `a2F`
is NaN or faithful (`a2F_spec`), and `a2CR` is NaN or `atan2pi` rounded in the mode (`a2CR_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2Fn
public import Mathri.Atanpi.F64.AnyMode.Cell
public import Mathri.Atanpi.Atan2Spec
import Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.Atan2.F64.AnyMode.Spec
import Mathri.F64.Special
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Atan
import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem a2_nan : ExecFloat.Binary.isNaN
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true := by
  decide +kernel

private theorem a2_shift (a n : ℕ) : wordAbs (a + n * 2 ^ 52) = wordAbs a * 2 ^ (n : ℤ) := by
  unfold wordAbs
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2 ^ 52),
    mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  push_cast
  ring

/-- Words `61·2^52` apart are a factor `2^60` apart. -/
private theorem a2_gap {a b : ℕ} (h : a + 61 * 2 ^ 52 < b) :
    wordVal a * 2 ^ 60 ≤ wordVal b := by
  by_cases ha : a < 2 ^ 52
  · have a1 : wordVal a ≤ 1 / 2 ^ 1022 := by
      refine (wordVal_le ha.le).trans (le_of_eq ?_)
      unfold wordVal wordAbs; norm_num
    have b1 : (1 : ℝ) / 2 ^ 962 ≤ wordVal b := by
      refine le_trans (le_of_eq ?_) (wordVal_le (show 61 * 2 ^ 52 ≤ b by omega))
      unfold wordVal wordAbs; norm_num
    refine (mul_le_mul_of_nonneg_right a1 (by positivity)).trans (le_trans (le_of_eq ?_) b1)
    norm_num
  · have e : wordVal a = wordAbs a := by unfold wordVal; rw [ite_eq_right ha]
    have f : wordVal (a + 61 * 2 ^ 52) = wordAbs (a + 61 * 2 ^ 52) := by
      unfold wordVal; rw [ite_eq_right (by omega)]
    have m := wordVal_le h.le
    rw [f, a2_shift, ← e] at m
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) m
    · rw [zpow_natCast]; norm_num
    · have z : wordVal 0 = 0 := by unfold wordVal; norm_num
      exact z ▸ wordVal_le (Nat.zero_le _)

/-- A word with the sign of `y` put in. -/
private theorem a2_flip {y : Binary64} {w : BitVec 64} {q : ℝ}
    (h : Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = q) :
    let z : Binary64 :=
      ExecFloat.Binary.ofNatBits (w ^^^ (bits64 y &&& 0x8000000000000000#64)).toNat
    Fin64 z ∧ val z = (if ExecFloat.Binary.toNatBits y < 2 ^ 63 then 1 else -1) * q := by
  intro z
  have m := sp64_sign_mask _ (toNatBits_lt64 y)
  by_cases s : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · have e : z = ExecFloat.Binary.ofNatBits w.toNat := by
      change ExecFloat.Binary.ofNatBits
        (w ^^^ (bits64 y &&& 0x8000000000000000#64)).toNat = _
      unfold bits64
      rw [m, ite_eq_left s, BitVec.xor_zero]
    rw [e, ite_eq_left s, one_mul]
    exact h
  · have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = w.toNat :=
      bits_lt64 _ w.isLt
    have e : z = -(ExecFloat.Binary.ofNatBits w.toNat : Binary64) := by
      rw [← sp64_xor_neg, b, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      change ExecFloat.Binary.ofNatBits
        (w ^^^ (bits64 y &&& 0x8000000000000000#64)).toNat = _
      unfold bits64
      rw [m, ite_eq_right s]
    rw [e, ite_eq_right s, neg_one_mul]
    exact ⟨neg_fin h.1, by rw [val_neg h.1, h.2]⟩

/-- **The far arm** is `atan2pi` rounded in the mode. -/
private theorem a2_far {m : Mode} (hm : IvDir m) {y x : Binary64} (ox : aoOk x = true)
    (oy : aoOk y = true) (hf : a2FarC y x = true) :
    IsRound m (atan2piR (val y) (val x)) (a2Far m y x) ∧ |atan2piR (val y) (val x)| ≤ 2 := by
  obtain ⟨fx, x0, wx1, wx2, vx⟩ := ao_ok ox
  obtain ⟨fy, y0, wy1, wy2, vy⟩ := ao_ok oy
  unfold a2FarC at hf
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
  obtain ⟨c, gap⟩ := hf
  have neg : aoNeg x = true ↔ ¬ 0 < val x := by
    have hs := val_word_sign x fx
    have hw := toNatBits_lt64 x
    unfold aoNeg
    rw [decide_eq_true_eq, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, sp64_bits]
    constructor
    · intro h; exact not_lt.2 (hs.2.1 (by omega))
    · intro h
      by_contra c
      exact h (lt_of_le_of_ne (hs.1 (by omega)) (Ne.symm x0))
  have ord : (aoWn y x).toNat ≤ (aoWd y x).toNat ∧ 1 ≤ (aoWn y x).toNat := by
    unfold aoWn aoWd aoSw
    by_cases h : (absW x).toNat < (absW y).toNat
    · simp only [h, decide_true, ↓reduceIte]; exact ⟨h.le, wx1⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨not_lt.1 h, wy1⟩
  have far : (aoWn y x).toNat + 61 * 2 ^ 52 < (aoWd y x).toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 ord.1),
      show wA2Gap.toNat = 61 * 2 ^ 52 from rfl] at gap
    omega
  have G := a2_gap far
  have wnp : 0 < wordVal (aoWn y x).toNat := by
    have z : wordVal 0 = 0 := by unfold wordVal; norm_num
    exact z ▸ wordVal_lt ord.2
  have wdp : 0 < wordVal (aoWd y x).toNat := lt_of_lt_of_le wnp (wordVal_le ord.1)
  set r := wordVal (aoWn y x).toNat / wordVal (aoWd y x).toNat with hr
  have r0 : 0 < r := div_pos wnp wdp
  have r1 : r ≤ 1 / 2 ^ 60 := by
    rw [hr, div_le_iff₀ wdp]
    have := mul_le_mul_of_nonneg_right G (show (0 : ℝ) ≤ 1 / 2 ^ 60 by positivity)
    have e : wordVal (aoWn y x).toNat * 2 ^ 60 * (1 / 2 ^ 60) = wordVal (aoWn y x).toNat := by
      ring
    rw [e, mul_comm] at this
    exact this
  set δ := arctan r / π with hδ
  have d0 : 0 < δ := div_pos (by
    have := arctan_strictMono r0
    rwa [arctan_zero] at this) pi_pos
  have d1 : δ ≤ 1 / 2 ^ 60 := by
    have a1 := Mathri.Real.abs_arctan_le r
    rw [abs_of_pos r0] at a1
    have a3 : arctan r ≤ 1 / 2 ^ 60 := (le_abs_self _).trans (a1.trans r1)
    rw [hδ, div_le_iff₀ pi_pos]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ π by linarith only [pi_gt_three])
      (show (0 : ℝ) ≤ 1 / 2 ^ 60 by positivity)
    linarith only [a3, this]
  set s : ℝ := if ExecFloat.Binary.toNatBits y < 2 ^ 63 then 1 else -1 with hs
  have ss : s = 1 ∨ s = -1 := by rw [hs]; split_ifs <;> simp
  have as1 : |s| = 1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  have sy : (if 0 < val y then (1 : ℝ) else -1) = s := by
    have h := val_word_sign y fy
    rw [hs]
    by_cases c : ExecFloat.Binary.toNatBits y < 2 ^ 63
    · rw [ite_eq_left c, ite_eq_left (lt_of_le_of_ne (h.1 c) (Ne.symm y0))]
    · rw [ite_eq_right c, ite_eq_right (not_lt.2 (h.2.1 (by omega)))]
  -- the angle
  set h0 : ℝ := if aoSw y x = true then 1 / 2 else 1 with hh0
  set e : ℝ := if aoSw y x = true then (if aoNeg x = true then 1 else -1) else -1 with he
  have R : atan2piR (val y) (val x) = s * h0 + s * e * δ := by
    have X : 0 < |val x| := abs_pos.2 x0
    have Y : 0 < |val y| := abs_pos.2 y0
    unfold atan2piR
    rw [Mathri.Real.atan2R_abs y0 x0, sy, mul_div_assoc]
    have key : (if 0 < val x then arctan (|val y| / |val x|)
        else π - arctan (|val y| / |val x|)) / π = h0 + e * δ := by
      have pn : π ≠ 0 := pi_pos.ne'
      rw [hh0, he, hδ, hr]
      unfold aoWn aoWd
      by_cases sw : aoSw y x = true
      · simp only [sw, ↓reduceIte]
        rw [← vx, ← vy]
        have inv : arctan (|val y| / |val x|) = π / 2 - arctan (|val x| / |val y|) := by
          rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos Y X), one_div_div]
        by_cases n : aoNeg x = true
        · rw [ite_eq_right (neg.1 n), ite_eq_left n, inv]; field_simp; ring
        · have p : 0 < val x := by
            by_contra q; exact n (neg.2 q)
          rw [ite_eq_left p, ite_eq_right n, inv]; field_simp; ring
      · have n : aoNeg x = true := c.resolve_left sw
        simp only [sw, Bool.false_eq_true, ↓reduceIte]
        rw [← vx, ← vy, ite_eq_right (neg.1 n)]
        field_simp
        ring
    rw [key]; ring
  -- the two words
  have A := a2_flip (y := y) (w := if aoSw y x = true then 0x3fe0000000000000#64
      else 0x3ff0000000000000#64) (q := h0) (by
    rw [hh0]
    split_ifs
    · have a := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      refine ⟨a.1, a.2.trans ?_⟩; push_cast; ring
    · have a := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      refine ⟨a.1, a.2.trans ?_⟩; push_cast; ring)
  have B := a2_flip (y := y) (w := if aoSw y x = true then
      (if aoNeg x = true then 1#64 else 0x8000000000000001#64) else 0x8000000000000001#64)
    (q := e * (1 / 2 ^ 1074)) (by
    have p : Fin64 (ExecFloat.Binary.ofNatBits (1#64).toNat : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (1#64).toNat : Binary64) = 1 / 2 ^ 1074 := by
      have a := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨a.1, a.2.trans ?_⟩; push_cast; ring
    have n : Fin64 (ExecFloat.Binary.ofNatBits (0x8000000000000001#64).toNat : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (0x8000000000000001#64).toNat : Binary64) =
          -(1 / 2 ^ 1074) := by
      have a := of_decodes (w := 0x8000000000000001) (q := -1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨a.1, a.2.trans ?_⟩; push_cast; ring
    rw [he]
    split_ifs
    · rw [one_mul]; exact p
    · rw [neg_one_mul]; exact n
    · rw [neg_one_mul]; exact n)
  rw [← hs] at A B
  have h01 : 1 / 2 ≤ h0 ∧ h0 ≤ 1 := by rw [hh0]; split_ifs <;> norm_num
  have ee : e = 1 ∨ e = -1 := by rw [he]; split_ifs <;> simp
  have τ : s * e = 1 ∨ s * e = -1 := by
    rcases ss with a | a <;> rcases ee with b | b <;> rw [a, b] <;> norm_num
  have av : |s * h0| = h0 := by
    rw [abs_mul, as1, one_mul, abs_of_nonneg (by linarith only [h01.1])]
  have ha : s * h0 = ((if ExecFloat.Binary.toNatBits y < 2 ^ 63 then 1 else -1 : ℤ) *
      (if aoSw y x = true then 2 ^ 53 else 2 ^ 54) : ℤ) * 2 ^ (-54 : ℤ) := by
    rw [hs, hh0]; split_ifs <;> norm_num
  have eq : a2Far m y x = ExecFloat.Binary.add _ _ m := rfl
  refine ⟨?_, ?_⟩
  · rw [eq, R, ← A.2]
    refine iv_far hm A.1 B.1 (by rw [A.2]; exact ha) (by rw [A.2, av]; exact h01.1)
      (by rw [A.2, av]; exact h01.2) τ ?_ d0 d1
    rw [B.2, mul_assoc]
  · rw [R]
    refine (abs_add_le _ _).trans ?_
    have at1 : |s * e| = 1 := by rcases τ with h | h <;> rw [h] <;> norm_num
    rw [av, abs_mul, at1, one_mul, abs_of_pos d0]
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    linarith only [h01.2, d1, this]

/-- The double-double of `atan2pi` in the arm of the kernel. -/
private theorem a2_mid (m : Mode) {y x : Binary64} (ox : aoOk x = true) (oy : aoOk y = true)
    (hb : (aoBad m y x).toNat < (1#64).toNat) :
    let p := ivMul m (aoHL m y x).1 (aoHL m y x).2
    Fin64 p.1 ∧ Fin64 p.2 ∧
      |val p.1 + val p.2 - atan2piR (val y) (val x)| ≤ 122 / 2 ^ 69 * |atan2piR (val y) (val x)| ∧
      |val p.2| ≤ |atan2piR (val y) (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |atan2piR (val y) (val x)| ∧ |atan2piR (val y) (val x)| ≤ 2 := by
  intro p
  obtain ⟨f1, f2, e, el, lo, hi⟩ := ao_hl m ox oy hb
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMul_spec m f1 f2 e el lo hi
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-- **`a2F` is NaN or faithful** on finite inputs. -/
theorem a2F_spec {m : Mode} (hm : IvDir m) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2F m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (a2F m y x) ∧
        |val (a2F m y x) - atan2piR (val y) (val x)| ≤ F64.ulp (atan2piR (val y) (val x))) := by
  unfold a2F a2G
  by_cases ox : aoOk x = true
  swap
  · rw [ite_eq_right ox]; exact .inl a2_nan
  by_cases oy : aoOk y = true
  swap
  · rw [ite_eq_left ox, ite_eq_right oy]; exact .inl a2_nan
  rw [ite_eq_left ox, ite_eq_left oy]
  obtain ⟨fx, x0, -⟩ := ao_ok ox
  obtain ⟨fy, y0, -⟩ := ao_ok oy
  by_cases hf : a2FarC y x = true
  · rw [ite_eq_left hf]
    obtain ⟨r, r2⟩ := a2_far hm ox oy hf
    obtain ⟨f, er⟩ := atp_faith r r2
    exact .inr ⟨fy, fx, y0, x0, f, er⟩
  rw [ite_eq_right hf]
  by_cases hb : (aoBad m y x).toNat < (1#64).toNat
  swap
  · rw [ite_eq_right hb]; exact .inl a2_nan
  rw [ite_eq_left hb]
  obtain ⟨p1, p2, e, el, lo, hi⟩ := a2_mid m ox oy hb
  exact .inr ⟨fy, fx, y0, x0, iv_fix hm p1 p2 e el lo hi⟩

/-- **`a2CR` is NaN or `atan2pi` rounded in the mode.** -/
theorem a2CR_spec {m : Mode} (hm : IvDir m) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2CR m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ IsRound m (atan2piR (val y) (val x)) (a2CR m y x)) := by
  unfold a2CR a2G
  dsimp only
  by_cases ox : aoOk x = true
  swap
  · rw [ite_eq_right ox]; exact .inl a2_nan
  by_cases oy : aoOk y = true
  swap
  · rw [ite_eq_left ox, ite_eq_right oy]; exact .inl a2_nan
  rw [ite_eq_left ox, ite_eq_left oy]
  obtain ⟨fx, -⟩ := ao_ok ox
  obtain ⟨fy, -⟩ := ao_ok oy
  by_cases hf : a2FarC y x = true
  · rw [ite_eq_left hf]
    exact .inr ⟨fy, fx, (a2_far hm ox oy hf).1⟩
  rw [ite_eq_right hf]
  by_cases hb : (aoBad m y x).toNat < (1#64).toNat
  swap
  · rw [ite_eq_right hb]; exact .inl a2_nan
  rw [ite_eq_left hb]
  obtain ⟨p1, p2, e, el, lo, hi⟩ := a2_mid m ox oy hb
  rcases iv_ziv m p1 p2 e el lo hi with h | h
  · exact .inl (by rw [h]; exact a2_nan)
  · exact .inr ⟨fy, fx, h⟩

end Mathri.Atanpi.F64.AnyMode
