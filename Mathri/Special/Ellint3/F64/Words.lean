/-
The words of the arguments of the binary64 `ellint_3`: `aw x`, that of `|x|`, against constants; the special values and the signs.
-/
module

public import Mathri.Special.Ellint3.Spec
public import Mathri.Special.Expint.F64.Fn
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW)

set_option exponentiation.threshold 2000

/-- The word of `|x|`. -/
def aw (x : Binary64) : BitVec 64 := bw x &&& 0x7fffffffffffffff#64

variable {k n x : Binary64} {c : BitVec 64} {q : ℝ}

theorem aw_nat (x : Binary64) : (aw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x

theorem ofW_bw (x : Binary64) : ofW (bw x) = x := by
  unfold ofW; rw [show (bw x).toNat = ExecFloat.Binary.toNatBits x from sp64_bits x, ExecFloat.Binary.ofNatBits_toNatBits]

theorem ofW_aw (x : Binary64) : ofW (aw x) = ExecFloat.Binary.abs x := by rw [ofW, aw_nat, ← abs_eq_word]

theorem aw_abs (x : Binary64) : aw (ExecFloat.Binary.abs x) = aw x := by
  rw [← BitVec.toNat_inj, aw_nat, aw_nat, toNatBits_abs64, Nat.mod_mod]

theorem aw_63 (x : Binary64) : (aw x).toNat < 2 ^ 63 := by rw [aw_nat]; exact Nat.mod_lt _ (by norm_num)

/-- **`|x|` against the value of a normal word.** -/
theorem aw_lt (fx : Fin64 x) (hc : 2 ^ 52 ≤ c.toNat) (e : wordAbs c.toNat = q) : aw x < c ↔ |val x| < q := by
  rw [BitVec.lt_def, aw_nat, ← e]
  exact ⟨(word_cmp fx hc).1, fun h => by by_contra t; exact absurd (word_ge fx hc t) (not_le.2 h)⟩

theorem aw_gt (fx : Fin64 x) (hc : 2 ^ 52 ≤ c.toNat) (e : wordAbs c.toNat = q) : c < aw x ↔ q < |val x| := by
  rw [BitVec.lt_def, aw_nat, ← e]
  obtain ⟨a, b, d⟩ := word_cmp fx hc
  refine ⟨d, fun h => ?_⟩
  by_contra t
  rcases (not_lt.1 t).lt_or_eq with t | t
  · exact absurd (a t) h.not_gt
  · exact absurd (b t) h.ne'

theorem aw_eq (fx : Fin64 x) (hc : 2 ^ 52 ≤ c.toNat) (e : wordAbs c.toNat = q) : aw x = c ↔ |val x| = q := by
  constructor
  · intro h; rw [← e]; exact (word_cmp fx hc).2.1 (by rw [← aw_nat, h])
  · intro h
    have a := mt (aw_lt fx hc e).1 (not_lt.2 h.ge)
    have b := mt (aw_gt fx hc e).1 (not_lt.2 h.le)
    rw [BitVec.lt_def] at a b
    exact BitVec.eq_of_toNat_eq (by omega)

/-! ## The constants -/

theorem c_one : wordAbs (0x3ff0000000000000#64).toNat = 1 := by unfold wordAbs; norm_num
theorem c_m26 : wordAbs (0x3e50000000000000#64).toNat = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
theorem c_m80 : wordAbs (0x3af0000000000000#64).toNat = 1 / 2 ^ 80 := by unfold wordAbs; norm_num
theorem c_m40 : wordAbs (0x3d70000000000000#64).toNat = 1 / 2 ^ 40 := by unfold wordAbs; norm_num
theorem c_251 : wordAbs (0x4fa0000000000000#64).toNat = 2 ^ 251 := by
  unfold wordAbs; rw [show (2 : ℝ) ^ 251 = 2 ^ (251 : ℤ) from (zpow_natCast 2 251).symm]; norm_num
theorem c_400 : wordAbs (0x58f0000000000000#64).toNat = 2 ^ 400 := by
  unfold wordAbs; rw [show (2 : ℝ) ^ 400 = 2 ^ (400 : ℤ) from (zpow_natCast 2 400).symm]; norm_num

theorem k_le (hk : Fin64 k) (h : |val k| ≤ 1) : ¬0x3ff0000000000000#64 < aw k := mt (aw_gt hk (by decide) c_one).1 (not_lt.2 h)
theorem k_one (hk : Fin64 k) : aw k = 0x3ff0000000000000#64 ↔ |val k| = 1 := aw_eq hk (by decide) c_one
theorem k_lt (hk : Fin64 k) : aw k < 0x3ff0000000000000#64 ↔ |val k| < 1 := aw_lt hk (by decide) c_one

/-- A finite word. -/
theorem fin_w (hn : Fin64 n) : aw n < 0x7ff0000000000000#64 := by rw [BitVec.lt_def, aw_nat]; exact word_fin hn

theorem w_fin (h : aw n < 0x7ff0000000000000#64) : Fin64 n := by rw [BitVec.lt_def, aw_nat] at h; exact fin_of_magword h

theorem inf_w (h : Inf64 n) : aw n = 0x7ff0000000000000#64 := by rcases h with rfl | rfl <;> decide +kernel

theorem nan_w (h : ExecFloat.Binary.isNaN n = true) : 0x7ff0000000000000#64 < aw n := by
  rw [BitVec.lt_def, aw_nat]; exact sp64_nan_word h

theorem w_nan (h : 0x7ff0000000000000#64 < aw n) : ExecFloat.Binary.isNaN n = true := by
  rw [BitVec.lt_def, aw_nat] at h
  by_contra t
  exact absurd (word_not_nan (Bool.eq_false_iff.2 t)) (not_le.2 h)

theorem fin_or (h : ExecFloat.Binary.isNaN n = false) : ¬0x7ff0000000000000#64 < aw n := fun c => by
  rw [w_nan c] at h; exact Bool.noConfusion h

theorem k_bad (h : ¬(Fin64 k ∧ |val k| ≤ 1)) : 0x3ff0000000000000#64 < aw k := by
  by_cases hk : Fin64 k
  · exact (aw_gt hk (by decide) c_one).2 (not_le.1 fun h1 => h ⟨hk, h1⟩)
  · have := mt (w_fin (n := k)) hk
    rw [BitVec.lt_def] at this ⊢
    exact lt_of_lt_of_le (by decide) (not_lt.1 this)

theorem aw_zero (hx : Fin64 x) : aw x = 0#64 ↔ val x = 0 := by
  rw [← BitVec.toNat_inj, aw_nat, show (0#64).toNat = 0 from rfl]
  exact ⟨fun h => (zero_of_magword h).2, word_zero hx⟩

/-! ## The signs -/

theorem sgn_w (x : Binary64) : bw x &&& 0x8000000000000000#64 = if Sgn64 x then 0x8000000000000000#64 else 0#64 := by
  refine (sp64_sign_mask _ (toNatBits_lt64 x)).trans ?_
  by_cases h : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
  · exact (ite_eq_right (not_lt.2 h)).trans (ite_eq_left (show Sgn64 x from h)).symm
  · exact (ite_eq_left (not_le.1 h)).trans (ite_eq_right (show ¬Sgn64 x from h)).symm

theorem xor_aw (x : Binary64) : bw x ^^^ aw x = bw x &&& 0x8000000000000000#64 := by
  unfold aw
  generalize bw x = w
  have : (0x8000000000000000#64) = ~~~0x7fffffffffffffff#64 := by decide
  rw [this]
  ext i; simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]; cases w[i] <;> cases (0x7fffffffffffffff#64)[i] <;> rfl

/-- **The sign put back.** -/
theorem sgn_back (y x : Binary64) : ofW (bw y ^^^ (bw x ^^^ aw x)) = if Sgn64 x then -y else y := by
  rw [xor_aw, sgn_w]
  by_cases h : Sgn64 x
  · rw [ite_eq_left h, ite_eq_left h]; exact sp64_xor_neg y
  · rw [ite_eq_right h, ite_eq_right h, BitVec.xor_zero, ofW_bw]

theorem sgn_val (fx : Fin64 x) (h : val x ≠ 0) : Sgn64 x ↔ val x < 0 := by
  obtain ⟨a, b, -, -⟩ := val_word_sign x fx
  exact ⟨fun s => lt_of_le_of_ne (b s) h, fun s => not_lt.1 fun t => absurd (a t) (not_le.2 s)⟩

theorem inf_like (x : Binary64) : (if Sgn64 x then -inf64 else inf64) = infLike64 x ∧ (if Sgn64 x then -ninf64 else ninf64) = infUnlike64 x := by
  unfold infLike64 infUnlike64; split <;> decide +kernel

theorem zero_like (x : Binary64) : (if Sgn64 x then -d64 0 else d64 0) = zeroLike64 x ∧
    (if Sgn64 x then -d64 0x8000000000000000 else d64 0x8000000000000000) = zeroUnlike64 x := by
  unfold zeroLike64 zeroUnlike64; split <;> decide +kernel

theorem bw_ofW (w : BitVec 64) : bw (ofW w) = w := by
  unfold ofW bw
  rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem aw_neg (y : Binary64) : aw (-y) = aw y := by
  rw [show -y = ofW (bw y ^^^ 0x8000000000000000#64) from (sp64_xor_neg y).symm]
  unfold aw
  rw [bw_ofW]
  generalize bw y = w
  rw [show (0x8000000000000000#64) = ~~~0x7fffffffffffffff#64 by decide]
  ext i; simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_not]; cases w[i] <;> cases (0x7fffffffffffffff#64)[i] <;> rfl

/-- A NaN, whatever its sign. -/
theorem nan_or (x : Binary64) : ExecFloat.Binary.isNaN (ofW (bw x ||| 0x7ff8000000000000#64)) = true := by
  apply w_nan
  unfold aw
  rw [bw_ofW]
  generalize bw x = w
  have : (w ||| 0x7ff8000000000000#64) &&& 0x7fffffffffffffff#64 = 0x7ff8000000000000#64 ||| (w &&& 0x7fffffffffffffff#64) := by
    rw [BitVec.and_or_distrib_right, BitVec.or_comm]; rfl
  rw [this, BitVec.lt_def, BitVec.toNat_or]
  exact lt_of_lt_of_le (by decide) Nat.left_le_or

theorem nan_sgn {y : Binary64} (x : Binary64) (h : ExecFloat.Binary.isNaN y = true) : ExecFloat.Binary.isNaN (if Sgn64 x then -y else y) = true := by
  split
  · apply w_nan
    rw [aw_neg]
    exact nan_w h
  · exact h

end Mathri.Special.Ellint3.F64
