/-
`comp_ellint_3f` is within one ulp and keeps its special values (`pi3F_spec`).
-/
module

public import Mathri.Special.CompEllint3.F32.Fn
public import Mathri.Special.CompEllint3.Spec
import Mathri.Special.CompEllint3.F32.Proof
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.CompEllint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

private theorem ax_31 (x : Binary32) : (ax x).toNat < 2 ^ 31 := by
  rw [ax_toNat]; exact Nat.mod_lt _ (by norm_num)

/-- The top bit of `(a - x) | (b - y)`. -/
private theorem top {a b x y : BitVec 32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    (a - x ||| (b - y)) &&& 0x80000000#32 = 0#32 ↔ x.toNat ≤ a.toNat ∧ y.toNat ≤ b.toNat := by
  have t : ∀ w : BitVec 32, w &&& 0x80000000#32 = 0#32 ↔ w.toNat < 2 ^ 31 := fun w => by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq,
      show (0#32).toNat = 0 from rfl]
    have := w.isLt
    by_cases h : w.toNat / 2 ^ 31 % 2 = 1
    · rw [decide_eq_true h]; constructor <;> intro g
      · norm_num at g
      · omega
    · rw [decide_eq_false h]; constructor <;> intro g
      · omega
      · rfl
  have o : ∀ u v : BitVec 32, (u ||| v).toNat < 2 ^ 31 ↔ u.toNat < 2 ^ 31 ∧ v.toNat < 2 ^ 31 := fun u v => by
    rw [BitVec.toNat_or]
    exact ⟨fun h => ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩
  rw [t, o, BitVec.toNat_sub, BitVec.toNat_sub]
  omega

/-- The main path is taken for `|k| < 1` and finite `n ≠ 1`. -/
theorem pi3F_end {k n : Binary32} (h : ¬F32.Fin32 k ∨ 1 ≤ |F32.val k| ∨ ¬F32.Fin32 n ∨ F32.val n = 1) : pi3F k n = endF k n := by
  unfold pi3F
  split
  · next c =>
    have c := (top (by decide) (by decide) (ax_31 k) (ax_31 n)).1 c
    rw [ax_toNat, ax_toNat, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl] at c
    have fk : F32.Fin32 k := F32.fin_of_magword (by omega)
    have fn : F32.Fin32 n := F32.fin_of_magword (by omega)
    rcases h with h | h | h | h
    · exact absurd fk h
    · exfalso
      rcases h.lt_or_eq with h | h
      · have := lt_ax.1 ((ax_one fk).2.2 h); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
      · have := (ax_one fk).2.1 h.symm; omega
    · exact absurd fn h
    · rw [ite_eq_left ((word_one fn).2 h)]
  · rfl

theorem pi3F_main {k n : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (h1 : |F32.val k| < 1) (hd : F32.val n ≠ 1) : pi3F k n = mainF k n := by
  have a := ax_lt.1 ((ax_one hk).1 h1)
  have b := F32.word_fin hn
  rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at a
  unfold pi3F
  rw [ite_eq_left ((top (by decide) (by decide) (ax_31 k) (ax_31 n)).2 (by
    rw [ax_toNat, ax_toNat, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]; omega)),
    ite_eq_right (mt (word_one hn).1 hd)]

private theorem not_gt_one {k : Binary32} (hk : F32.Fin32 k) (h : |F32.val k| ≤ 1) : ¬0x3f800000#32 < ax k := by
  rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  rcases h.lt_or_eq with h | h
  · have := ax_lt.1 ((ax_one hk).1 h); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
  · have := (ax_one hk).2.1 h; omega

private theorem fin_n {n : Binary32} (hn : F32.Fin32 n) : ¬0x7f800000#32 < ax n ∧ ¬ax n = 0x7f800000#32 := by
  have := F32.word_fin hn
  rw [lt_ax, ← BitVec.toNat_inj, ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  omega

private theorem ax_eq_one {k : Binary32} (hk : F32.Fin32 k) : ax k = 0x3f800000#32 ↔ |F32.val k| = 1 := by
  rw [← BitVec.toNat_inj, ax_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
  refine ⟨fun h => ?_, (ax_one hk).2.1⟩
  rcases lt_trichotomy |F32.val k| 1 with c | c | c
  · have := ax_lt.1 ((ax_one hk).1 c); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega
  · exact c
  · have := lt_ax.1 ((ax_one hk).2.2 c); rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl] at this; omega

/-- **`comp_ellint_3f`** is within one ulp. -/
theorem pi3F_spec : Spec32 pi3F 0 := by
  have fi : ¬F32.Fin32 F32.inf32 ∧ ¬F32.Fin32 F32.ninf32 := by decide +kernel
  refine ⟨fun k n hk hn h1 hd => by rw [pi3F_main hk hn h1 hd]; exact mainF_spec hk hn h1 hd, fun k n hk h1 hn e => ?_, fun k n hk h1 hn e => ?_,
    fun k n hk h1 hn e => ?_, fun k hk h1 => ?_, fun k hk h1 => ?_, fun k n hk h1 hn => ?_, fun k n h => ?_⟩
  · rw [pi3F_end (.inr (.inr (.inr e))), endF, ite_eq_right (not_gt_one hk h1), ite_eq_right (fin_n hn).1, ite_eq_right (fin_n hn).2,
      ite_eq_right (mt (ext_lt hn).1 (by rw [e]; exact lt_irrefl _)), ite_eq_left ((word_one hn).2 e)]
  · rw [pi3F_end (.inr (.inl h1.ge)), endF, ite_eq_right (not_gt_one hk h1.le), ite_eq_right (fin_n hn).1, ite_eq_right (fin_n hn).2,
      ite_eq_left ((ext_lt hn).2 e)]
  · rw [pi3F_end (.inr (.inl h1.ge)), endF, ite_eq_right (not_gt_one hk h1.le), ite_eq_right (fin_n hn).1, ite_eq_right (fin_n hn).2,
      ite_eq_right (mt (ext_lt hn).1 e.not_gt), ite_eq_right (mt (word_one hn).1 e.ne')]
  · rw [pi3F_end (.inr (.inr (.inl fi.2))), endF, ite_eq_right (not_gt_one hk h1.le), ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel),
      ite_eq_right (mt (ax_eq_one hk).1 h1.ne)]
    decide +kernel
  · rw [pi3F_end (.inr (.inr (.inl fi.1))), endF, ite_eq_right (not_gt_one hk h1.le), ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel),
      ite_eq_right (mt (ax_eq_one hk).1 h1.ne)]
    decide +kernel
  · rw [pi3F_end (.inr (.inl h1.ge)), endF, ite_eq_right (not_gt_one hk h1.le)]
    split
    · exact F32.nan32_isNaN
    · next c =>
      have : ax n = 0x7f800000#32 := by
        have := mt (F32.fin_of_magword (x := n)) hn
        rw [lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at c
        rw [← BitVec.toNat_inj, ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega
      rw [ite_eq_left this, ite_eq_left ((ax_eq_one hk).2 h1)]; exact F32.nan32_isNaN
  · have w : 0x3f800000#32 < ax k ∨ ExecFloat.Binary.isNaN n = true := h.imp_left fun h => by
      by_cases hk : F32.Fin32 k
      · exact (ax_one hk).2.2 (not_le.1 fun h1 => h ⟨hk, h1⟩)
      · have := mt (F32.fin_of_magword (x := k)) hk
        rw [lt_ax, show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega
    rcases w with w | w
    · rw [pi3F_end (by
        by_cases hk : F32.Fin32 k
        · exact .inr (.inl (not_lt.1 fun h1 => not_gt_one hk h1.le w))
        · exact .inl hk), endF, ite_eq_left w]
      exact F32.nan32_isNaN
    · rw [pi3F_end (.inr (.inr (.inl (F32.nan_not_fin w)))), endF]
      split
      · exact F32.nan32_isNaN
      · rw [ite_eq_left]
        · exact F32.nan32_isNaN
        · rw [lt_ax, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
          by_contra c
          rcases (not_lt.1 c).lt_or_eq with c | c
          · exact F32.nan_not_fin w (F32.fin_of_magword c)
          · rw [(F32.inf_of_magword c).2] at w; exact Bool.noConfusion w

end Mathri.Special.CompEllint3.F32
