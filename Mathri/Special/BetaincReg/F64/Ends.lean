/-
**`betainc_reg` within 8 ulp** (`fn_spec`), with its ends, from a core within 8 ulp for finite `a, b > 0` and `0 < x < 1`.
-/
module

public import Mathri.Special.BetaincReg.F64.Fn
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc (one64)
open Mathri.Special.Beta (Pos64 Zero64 Neg64)

private theorem wn (x : Binary64) : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

private theorem ax (x : Binary64) : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [and_mask, wn]

private theorem one_spec : Fin64 one64 ∧ val one64 = 1 := d64_one

private theorem pos_w {x : Binary64} (h : Pos64 x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 :=
  word_pos h.1 h.2

private theorem zero_w {x : Binary64} (h : Zero64 x) :
    ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by
  have h1 := word_zero h.1 h.2
  have h2 := toNatBits_lt64 x
  omega

private theorem inf_w : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := by decide

private theorem bad_w {x : Binary64} (h : ExecFloat.Binary.isNaN x = true ∨ Neg64 x) : badW (bits64 x) = true := by
  have h2 := toNatBits_lt64 x
  have key : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≠ 0x8000000000000000 := by
    rcases h with h | rfl | ⟨f, h⟩
    · have h1 := sp64_nan_word h
      omega
    · decide
    · obtain ⟨hs1, -, -, -⟩ := val_word_sign x f
      have h1 := word_nonzero f h.ne
      have h3 : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra hc
        have := hs1 (by omega)
        linarith only [this, h]
      omega
  unfold badW
  rw [ite_eq_right (fun h' => key.2 (by rw [← wn, of_decide_eq_true h']; rfl)), decide_eq_true_eq, wn]
  exact key.1

private theorem good_w {x : Binary64} (h : ExecFloat.Binary.toNatBits x ≤ 0x7ff0000000000000 ∨
    ExecFloat.Binary.toNatBits x = 0x8000000000000000) : ¬ badW (bits64 x) = true := by
  unfold badW
  split_ifs with c
  · decide
  · rw [decide_eq_true_eq, wn, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    rcases h with h | h
    · omega
    · exact absurd (decide_eq_true (BitVec.eq_of_toNat_eq (by rw [wn, h]; rfl))) c

private theorem zero_iff (x : Binary64) : zeroW (bits64 x) = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
  unfold zeroW
  rw [decide_eq_true_eq, ← ax]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem inf_iff (x : Binary64) : infW (bits64 x) = true ↔ ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 := by
  unfold infW
  rw [decide_eq_true_eq, ← wn]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem isNaN64 : ExecFloat.Binary.isNaN nan64 = true := by decide

private theorem one_w : ExecFloat.Binary.toNatBits one64 = 0x3ff0000000000000 := by decide

private theorem one_iff (x : Binary64) : oneW (bits64 x) = true ↔ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
  unfold oneW
  rw [decide_eq_true_eq, ← wn]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem badX_iff (x : Binary64) : badX (bits64 x) = true ↔
    0x3ff0000000000000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≠ 0x8000000000000000 := by
  unfold badX
  have e : bits64 x = 0x8000000000000000#64 ↔ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by
    rw [← wn]; exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩
  split_ifs with c
  · rw [decide_eq_true_eq, e] at c; exact ⟨fun h => absurd h (by decide), fun h => absurd c h.2⟩
  · rw [decide_eq_true_eq, e] at c
    rw [decide_eq_true_eq, wn]
    exact ⟨fun h => ⟨h, c⟩, fun h => h.1⟩

private theorem one_word : (1 : ℝ) = wordVal 0x3ff0000000000000 := by
  obtain ⟨f1, v1⟩ := one_spec
  have := val_eq_wordVal f1 (by rw [one_w]; norm_num)
  change val one64 = wordVal (ExecFloat.Binary.toNatBits one64) at this
  rw [one_w] at this; rw [← this]; exact v1.symm

/-- Positive values are in the order of their words. -/
private theorem lt_one {x : Binary64} (h : Pos64 x) : val x < 1 ↔ ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
  have w := pos_w h
  have e1 : val x = wordVal _ := val_eq_wordVal h.1 (by omega)
  rw [e1, one_word]
  exact ⟨fun h => not_le.1 fun h' => absurd h (not_lt.2 (wordVal_le h')), fun h => wordVal_lt h⟩

private theorem eq_one {x : Binary64} (fx : Fin64 x) (h1 : val x = 1) : ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
  have p := pos_w ⟨fx, by rw [h1]; norm_num⟩
  have h : wordVal (ExecFloat.Binary.toNatBits x) = wordVal 0x3ff0000000000000 := by rw [← val_eq_wordVal fx (by omega), h1, one_word]
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3ff0000000000000 with i | i | i
  · exact absurd h (wordVal_lt i).ne
  · exact i
  · exact absurd h (wordVal_lt i).ne'

/-- Which words take the program itself. -/
private theorem good_iff (a b x : Binary64) : goodW (bits64 a) (bits64 b) (bits64 x) = true ↔
    (0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7ff0000000000000) ∧
      (0 < ExecFloat.Binary.toNatBits b ∧ ExecFloat.Binary.toNatBits b < 0x7ff0000000000000) ∧
        0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
  have k : ∀ (y : Binary64) (m : ℕ), m < 2 ^ 64 - 1 → ((bits64 y - 1#64).toNat < m ↔
      0 < ExecFloat.Binary.toNatBits y ∧ ExecFloat.Binary.toNatBits y < m + 1) := fun y m hm => by
    have h2 := toNatBits_lt64 y
    rw [BitVec.toNat_sub, wn, show (1#64).toNat = 1 from rfl]
    omega
  have e1 : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  have e2 : (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff := rfl
  have k1 := k a 0x7fefffffffffffff (by norm_num)
  have k2 := k b 0x7fefffffffffffff (by norm_num)
  have k3 := k x 0x3fefffffffffffff (by norm_num)
  unfold goodW
  rw [e1, e2]
  split_ifs with h h'
  · rw [decide_eq_true_eq, k3]; exact ⟨fun g => ⟨k1.1 h, k2.1 h', g⟩, fun g => g.2.2⟩
  · exact ⟨fun g => absurd g (by decide), fun g => absurd (k2.2 g.2.1) h'⟩
  · exact ⟨fun g => absurd g (by decide), fun g => absurd (k1.2 g.1) h⟩

/-- The words of `Mass0D`, and of `Mass1D` with `a` and `b` exchanged. -/
private theorem mass0_w {a b : Binary64} (h : Mass0D a b) :
    (ExecFloat.Binary.toNatBits a % 2 ^ 63 = 0 ∧ 0 < ExecFloat.Binary.toNatBits b ∧ ExecFloat.Binary.toNatBits b ≤ 0x7ff0000000000000) ∨
      ((0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7ff0000000000000) ∧ ExecFloat.Binary.toNatBits b = 0x7ff0000000000000) := by
  rcases h with ⟨h, h' | rfl⟩ | ⟨h, rfl⟩
  · have := zero_w h; have := pos_w h'; omega
  · have := zero_w h; have := inf_w; omega
  · have := pos_w h; have := inf_w; omega

private theorem w_cases {a b : Binary64} (h : Pos64 a ∧ Pos64 b ∨ Mass0D a b ∨ Mass1D a b) :
    (ExecFloat.Binary.toNatBits a ≤ 0x7ff0000000000000 ∨ ExecFloat.Binary.toNatBits a = 0x8000000000000000) ∧
      (ExecFloat.Binary.toNatBits b ≤ 0x7ff0000000000000 ∨ ExecFloat.Binary.toNatBits b = 0x8000000000000000) ∧
      ¬(ExecFloat.Binary.toNatBits a % 2 ^ 63 = 0 ∧ ExecFloat.Binary.toNatBits b % 2 ^ 63 = 0) ∧
      ¬(ExecFloat.Binary.toNatBits a = 0x7ff0000000000000 ∧ ExecFloat.Binary.toNatBits b = 0x7ff0000000000000) := by
  have la := toNatBits_lt64 a
  have lb := toNatBits_lt64 b
  rcases h with ⟨h, h'⟩ | h | h
  · have := pos_w h; have := pos_w h'; omega
  · have := mass0_w h; omega
  · have := mass0_w (a := b) (b := a) h; omega

/-- The value where one exists. -/
private theorem cold_ok {a b x : Binary64}
    (h : (ExecFloat.Binary.toNatBits a ≤ 0x7ff0000000000000 ∨ ExecFloat.Binary.toNatBits a = 0x8000000000000000) ∧
      (ExecFloat.Binary.toNatBits b ≤ 0x7ff0000000000000 ∨ ExecFloat.Binary.toNatBits b = 0x8000000000000000) ∧
      ¬(ExecFloat.Binary.toNatBits a % 2 ^ 63 = 0 ∧ ExecFloat.Binary.toNatBits b % 2 ^ 63 = 0) ∧
      ¬(ExecFloat.Binary.toNatBits a = 0x7ff0000000000000 ∧ ExecFloat.Binary.toNatBits b = 0x7ff0000000000000))
    (hx : ExecFloat.Binary.toNatBits x ≤ 0x3ff0000000000000 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000) :
    coldF (bits64 a) (bits64 b) (bits64 x) =
      if zeroW (bits64 x) then zero64 else if oneW (bits64 x) then one64 else if zeroW (bits64 a) then one64
        else if infW (bits64 b) then one64 else zero64 := by
  unfold coldF
  rw [ite_eq_right (good_w h.1), ite_eq_right (good_w h.2.1), ite_eq_right (by rw [badX_iff]; omega),
    ite_eq_right (by rw [Bool.and_eq_true, zero_iff, zero_iff]; exact h.2.2.1),
    ite_eq_right (by rw [Bool.and_eq_true, inf_iff, inf_iff]; exact h.2.2.2)]

private theorem cold_nan {ua ub ux : BitVec 64} (h : badW ua = true ∨ badW ub = true ∨ badX ux = true ∨ (zeroW ua && zeroW ub) = true ∨
    (infW ua && infW ub) = true) : ExecFloat.Binary.isNaN (coldF ua ub ux) = true := by
  unfold coldF
  by_cases c1 : badW ua = true
  · rw [ite_eq_left c1]; exact isNaN64
  by_cases c2 : badW ub = true
  · rw [ite_eq_right c1, ite_eq_left c2]; exact isNaN64
  by_cases c3 : badX ux = true
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]; exact isNaN64
  by_cases c4 : (zeroW ua && zeroW ub) = true
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]; exact isNaN64
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
    ite_eq_left ((((h.resolve_left c1).resolve_left c2).resolve_left c3).resolve_left c4)]
  exact isNaN64

private theorem bad_x {x : Binary64} (h : ExecFloat.Binary.isNaN x = true ∨ Neg64 x ∨ x = inf64 ∨ Fin64 x ∧ 1 < val x) :
    badX (bits64 x) = true := by
  have k : badW (bits64 x) = true → badX (bits64 x) = true := fun h => by
    rw [badX_iff]
    by_contra c
    refine good_w ?_ h
    have := toNatBits_lt64 x
    omega
  rcases h with h | h | rfl | ⟨h, h'⟩
  · exact k (bad_w (.inl h))
  · exact k (bad_w (.inr h))
  · refine (badX_iff _).2 ?_; rw [inf_w]; decide
  · refine (badX_iff _).2 ?_
    have p : Pos64 x := ⟨h, by linarith only [h']⟩
    have w := pos_w p
    refine ⟨?_, by omega⟩
    by_contra c
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x3ff0000000000000 with q | q
    · linarith only [(lt_one p).2 q, h']
    · rw [val_eq_wordVal h (by omega), show ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 by omega, ← one_word] at h'
      exact lt_irrefl _ h'

/-- **`betainc_reg` within 8 ulp**, and its ends. -/
theorem fn_spec {core : Binary64 → Binary64 → Binary64 → Binary64} (hc : ∀ a b x : Binary64, Pos64 a → Pos64 b → Pos64 x → val x < 1 →
    Fin64 (core a b x) ∧ |val (core a b x) - betainc (val a) (val b) (val x)| ≤ 8 * ulp (betainc (val a) (val b) (val x))) : Spec64 (fnF core) 3 := by
  refine ⟨fun a b x ha hb hx x1 => ?_, fun a b x h => ?_, fun a b x h => ?_, fun a b x h => ?_, fun a b x hx x1 => ?_⟩
  · unfold fnF
    rw [ite_eq_left ((good_iff a b x).2 ⟨pos_w ha, pos_w hb, (pos_w hx).1, (lt_one hx).1 x1⟩), show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    exact hc a b x ha hb hx x1
  · unfold fnF
    have h' : badW (bits64 a) = true ∨ badW (bits64 b) = true ∨ badX (bits64 x) = true := by
      rcases h with h | h | h | h | h | h | h | h
      · exact .inl (bad_w (.inl h))
      · exact .inr (.inl (bad_w (.inl h)))
      · exact .inr (.inr (bad_x (.inl h)))
      · exact .inl (bad_w (.inr h))
      · exact .inr (.inl (bad_w (.inr h)))
      · exact .inr (.inr (bad_x (.inr (.inl h))))
      · exact .inr (.inr (bad_x (.inr (.inr (.inl h)))))
      · exact .inr (.inr (bad_x (.inr (.inr (.inr h)))))
    rw [ite_eq_right (fun g => by
      obtain ⟨g1, g2, g3⟩ := (good_iff a b x).1 g
      rcases h' with h' | h' | h'
      exacts [good_w (.inl g1.2.le) h', good_w (.inl g2.2.le) h', by rw [badX_iff] at h'; omega])]
    exact cold_nan (h'.imp_right (Or.imp_right .inl))
  · unfold fnF
    rcases h with ⟨h, h'⟩ | ⟨rfl, rfl⟩
    · have w := zero_w h
      have w' := zero_w h'
      rw [ite_eq_right (by rw [good_iff]; omega)]
      exact cold_nan (.inr (.inr (.inr (.inl (by rw [Bool.and_eq_true, zero_iff, zero_iff]; omega)))))
    · have w := inf_w
      rw [ite_eq_right (by rw [good_iff]; omega)]
      exact cold_nan (.inr (.inr (.inr (.inr (by rw [Bool.and_eq_true, inf_iff]; exact ⟨w, w⟩)))))
  · have w := w_cases h
    refine ⟨fun hx => ?_, fun fx x1 => ?_⟩ <;> unfold fnF
    · have wx := zero_w hx
      rw [ite_eq_right (by rw [good_iff]; omega), cold_ok w (by omega), ite_eq_left ((zero_iff x).2 (by omega))]
    · have wx := eq_one fx x1
      rw [ite_eq_right (by rw [good_iff]; omega), cold_ok w (by omega), ite_eq_right (by rw [zero_iff]; omega), ite_eq_left ((one_iff x).2 wx)]
  · have wx := pos_w hx
    have wx1 := (lt_one hx).1 x1
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold fnF
    · have w := w_cases (.inr (.inl h))
      have m := mass0_w h
      rw [ite_eq_right (by rw [good_iff]; omega), cold_ok w (by omega), ite_eq_right (by rw [zero_iff]; omega), ite_eq_right (by rw [one_iff]; omega)]
      rcases m with m | m
      · rw [ite_eq_left ((zero_iff a).2 m.1)]
      · rw [ite_eq_right (by rw [zero_iff]; omega), ite_eq_left ((inf_iff b).2 m.2)]
    · have w := w_cases (.inr (.inr h))
      have m := mass0_w (a := b) (b := a) h
      rw [ite_eq_right (by rw [good_iff]; omega), cold_ok w (by omega), ite_eq_right (by rw [zero_iff]; omega), ite_eq_right (by rw [one_iff]; omega),
        ite_eq_right (by rw [zero_iff]; omega), ite_eq_right (by rw [inf_iff]; omega)]

end Mathri.Special.BetaincReg.F64
