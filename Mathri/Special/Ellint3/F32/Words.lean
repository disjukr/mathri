/-
The branches of `pi3F` (`Mathri.Special.Ellint3.F32.Fn`) as statements about `k`, `ν` and `φ`, and the signs of what it returns there.
-/
module

public import Mathri.Special.Ellint3.F32.Fn
public import Mathri.Special.Ellint3.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 Mathri.Sin.Row FloatLib.Floats

theorem ax_31 (x : Binary32) : (ax x).toNat < 2 ^ 31 := by
  rw [ax_toNat]; exact Nat.mod_lt _ (by norm_num)

private theorem or_31 (u v : BitVec 32) : (u ||| v).toNat < 2 ^ 31 ↔ u.toNat < 2 ^ 31 ∧ v.toNat < 2 ^ 31 := by
  rw [BitVec.toNat_or]
  exact ⟨fun h => ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩

/-- `c - 1 - a` has its top bit clear for `a < c`. -/
private theorem top_lt {a c d : BitVec 32} (ha : a.toNat < 2 ^ 31) (hc : c.toNat < 2 ^ 31) (hd : d.toNat = c.toNat + 1) :
    (c - a).toNat < 2 ^ 31 ↔ a < d := by
  rw [BitVec.toNat_sub, BitVec.lt_def, hd]; omega

private theorem top_ge {a c : BitVec 32} (ha : a.toNat < 2 ^ 31) (hc : c.toNat < 2 ^ 31) : (a - c).toNat < 2 ^ 31 ↔ c ≤ a := by
  rw [BitVec.toNat_sub, BitVec.le_def]; omega

/-- The four tests in one. -/
theorem hot_iff (b : Bool) (k n x : Binary32) : hotW b k n x < 0x80000000#32 ↔
    ax k < 0x3f800000#32 ∧ 0x39800000#32 ≤ ax x ∧ ax x < (if b then 0x49800000#32 else 0x7f800000#32) ∧ ax n < 0x7f800000#32 := by
  have hx := ax_31 x
  unfold hotW
  rw [BitVec.lt_def, show (0x80000000#32).toNat = 2 ^ 31 from rfl, or_31, or_31, or_31, top_lt (ax_31 k) (by decide) (d := 0x3f800000#32) (by decide),
    top_ge hx (by decide), top_lt (ax_31 n) (by decide) (d := 0x7f800000#32) (by decide),
    top_lt hx (by cases b <;> decide) (d := if b then 0x49800000#32 else 0x7f800000#32) (by cases b <;> decide), and_assoc, and_assoc]

/-! ## The arguments -/

variable {k n x : Binary32}

theorem k_le (hk : F32.Fin32 k) (h : |F32.val k| ≤ 1) : ¬0x3f800000#32 < ax k := by
  rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  rcases h.lt_or_eq with h | h
  · have := ax_lt.1 ((ax_one hk).1 h); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
  · have := (ax_one hk).2.1 h; omega

theorem k_one (hk : F32.Fin32 k) : ax k = 0x3f800000#32 ↔ |F32.val k| = 1 := by
  rw [← BitVec.toNat_inj, ax_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  refine ⟨fun h => ?_, (ax_one hk).2.1⟩
  rcases lt_trichotomy |F32.val k| 1 with c | c | c
  · have := ax_lt.1 ((ax_one hk).1 c); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
  · exact c
  · have := lt_ax.1 ((ax_one hk).2.2 c); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega

/-- A finite word. -/
theorem fin_w (hn : F32.Fin32 n) : ¬0x7f800000#32 < ax n ∧ ¬ax n = 0x7f800000#32 := by
  have := F32.word_fin hn
  rw [lt_ax, ← BitVec.toNat_inj, ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  omega

theorem inf_w (h : Inf32 n) : ¬0x7f800000#32 < ax n ∧ ax n = 0x7f800000#32 := by
  rcases h with rfl | rfl <;> decide +kernel

theorem nan_w (h : ExecFloat.Binary.isNaN n = true) : 0x7f800000#32 < ax n := by
  rw [lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  by_contra c
  rcases (not_lt.1 c).lt_or_eq with c | c
  · exact F32.nan_not_fin h (F32.fin_of_magword c)
  · rw [(F32.inf_of_magword c).2] at h; exact Bool.noConfusion h

theorem fin_or (h : ExecFloat.Binary.isNaN n = false) : ¬0x7f800000#32 < ax n := fun c => by
  rw [lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at c
  have := F32.nan_of_word c
  rw [h] at this; exact Bool.noConfusion this

theorem k_bad (h : ¬(F32.Fin32 k ∧ |F32.val k| ≤ 1)) : 0x3f800000#32 < ax k := by
  by_cases hk : F32.Fin32 k
  · exact (ax_one hk).2.2 (not_le.1 fun h1 => h ⟨hk, h1⟩)
  · have := mt (F32.fin_of_magword (x := k)) hk
    rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega

theorem ax_zero (hx : F32.Fin32 x) : ax x = 0#32 ↔ F32.val x = 0 := by
  rw [← BitVec.toNat_inj, ax_toNat, show (0#32).toNat = 0 from rfl]
  refine ⟨fun h => ?_, fun h => F32.word_zero hx h⟩
  by_contra q
  have := F32.word_nonzero hx q
  omega

/-- `|x|` against `2^-26`. -/
theorem ax_26 (hx : F32.Fin32 x) : (ax x < 0x32800000#32 → |F32.val x| < 1 / 2 ^ 26) ∧ (¬ax x < 0x32800000#32 → 1 / 2 ^ 26 ≤ |F32.val x|) := by
  obtain ⟨a, b, c⟩ := F32.word_cmp32 hx (c := 0x32800000) (by norm_num)
  have e : F32.wordAbs32 0x32800000 = 1 / 2 ^ 26 := by norm_num [F32.wordAbs32]
  rw [e] at a b c
  rw [ax_lt, show (0x32800000#32).toNat = 0x32800000 from rfl]
  refine ⟨a, fun h => ?_⟩
  rcases (not_lt.1 h).lt_or_eq with t | t
  · exact (c t).le
  · exact (b t.symm).ge

theorem pi_w (hx : F32.Fin32 x) : ax x < 0x3fc90fdb#32 ↔ |F32.val x| < Real.pi / 2 := by
  obtain ⟨a, b⟩ := ax_pi hx
  refine ⟨fun h => by have := a h; linarith only [this], fun h => ?_⟩
  by_contra c
  exact absurd (b c) h.not_gt

/-! ## The signs -/

private theorem and_top {w : ℕ} (l : w < 2 ^ 32) : BitVec.ofNat 32 w &&& 0x80000000#32 = if 2 ^ 31 ≤ w then 0x80000000#32 else 0#32 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : 2 ^ 31 ≤ w
  · rw [ite_eq_left h, decide_eq_true (by omega)]; rfl
  · rw [ite_eq_right h, decide_eq_false (by omega)]; rfl

theorem sgn_w (x : Binary32) : wd x &&& 0x80000000#32 = if Sgn x then 0x80000000#32 else 0#32 := by
  refine (and_top (F32.bits32_lt x)).trans ?_
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · exact (ite_eq_left h).trans (ite_eq_left (show Sgn x from h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (show ¬Sgn x from h)).symm

theorem inf_like (x : Binary32) : ofW32 ((wd x &&& 0x80000000#32) ||| 0x7f800000#32) = infLike x ∧
    ofW32 (((wd x &&& 0x80000000#32) ||| 0x7f800000#32) ^^^ 0x80000000#32) = infUnlike x := by
  rw [sgn_w]; unfold infLike infUnlike
  split <;> decide +kernel

private theorem dist (a b : BitVec 32) : (a ^^^ b) &&& 0x80000000#32 = (a &&& 0x80000000#32) ^^^ (b &&& 0x80000000#32) := by
  ext i; simp only [BitVec.getElem_and, BitVec.getElem_xor]; cases a[i] <;> cases b[i] <;> cases (0x80000000#32)[i] <;> rfl

theorem zero_like (x : Binary32) : ofW32 ((wd x ^^^ (wd F32.ninf32 ^^^ 0xffffffff#32)) &&& 0x80000000#32) = zeroLike x ∧
    ofW32 ((wd x ^^^ (wd F32.inf32 ^^^ 0xffffffff#32)) &&& 0x80000000#32) = zeroUnlike x := by
  rw [dist (wd x), dist (wd x), sgn_w]; unfold zeroLike zeroUnlike
  split <;> decide +kernel

end Mathri.Special.Ellint3.F32
