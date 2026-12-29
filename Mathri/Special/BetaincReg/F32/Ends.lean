/-
**`betainc_regf` within an ulp** (`fn_spec`): the program of `Mathri.Special.BetaincReg.F32.Fn` with its ends.
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.BetaincReg.Spec
public import Mathri.Special.GammaInc.F32.Kern
import Mathri.Special.BetaincReg.F32.Run
import Mathri.Special.BetaincReg.F32.Bound
import Mathri.F32.InTiny
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Step
import Mathri.F32.Interval
import Mathri.F32.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open Mathri.Special.Beta (Pos32 Zero32 Neg32)

private theorem wn (x : Binary32) : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x

private theorem pos_w {x : Binary32} (h : Pos32 x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨f, h0⟩ := h
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x f
  have h1 := F32.word_fin f
  have h2 := F32.word_nonzero f h0.ne'
  have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := hs2 (by omega)
    linarith only [this, h0]
  omega

private theorem zero_w {x : Binary32} (h : Zero32 x) :
    ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by
  have h1 := F32.word_zero h.1 h.2
  have h2 := F32.bits32_lt x
  omega

private theorem inf_w : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := by decide

private theorem bad_w {x : Binary32} (h : ExecFloat.Binary.isNaN x = true ∨ Neg32 x) : badW (F32.wordOf x) = true := by
  have h2 := F32.bits32_lt x
  have key : 0x7f800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≠ 0x80000000 := by
    rcases h with h | rfl | ⟨f, h⟩
    · have h1 := F32.nan_ax h
      rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h1
      omega
    · decide
    · obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign x f
      have h1 := F32.word_nonzero f h.ne
      have h3 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra hc
        have := hs1 (by omega)
        linarith only [this, h]
      omega
  unfold badW
  rw [ite_eq_right (fun h' => key.2 (by rw [← wn, of_decide_eq_true h']; rfl)), decide_eq_true_eq, wn]
  exact key.1

private theorem good_w {x : Binary32} (h : ExecFloat.Binary.toNatBits x ≤ 0x7f800000 ∨
    ExecFloat.Binary.toNatBits x = 0x80000000) : ¬ badW (F32.wordOf x) = true := by
  unfold badW
  split_ifs with c
  · decide
  · rw [decide_eq_true_eq, wn, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    rcases h with h | h
    · omega
    · exact absurd (decide_eq_true (BitVec.eq_of_toNat_eq (by rw [wn, h]; rfl))) c

private theorem zero_iff (x : Binary32) : zeroW (F32.wordOf x) = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  unfold zeroW
  rw [decide_eq_true_eq, ← F32.ax_toNat]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem inf_iff (x : Binary32) : infW (F32.wordOf x) = true ↔ ExecFloat.Binary.toNatBits x = 0x7f800000 := by
  unfold infW
  rw [decide_eq_true_eq, ← wn]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem isNaN32 : ExecFloat.Binary.isNaN nan32 = true := by decide

private theorem one_w : ExecFloat.Binary.toNatBits one32 = 0x3f800000 := by decide

private theorem one_iff (x : Binary32) : oneW (F32.wordOf x) = true ↔ ExecFloat.Binary.toNatBits x = 0x3f800000 := by
  unfold oneW
  rw [decide_eq_true_eq, ← wn]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

private theorem badX_iff (x : Binary32) : badX (F32.wordOf x) = true ↔
    0x3f800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≠ 0x80000000 := by
  unfold badX
  have e : F32.wordOf x = 0x80000000#32 ↔ ExecFloat.Binary.toNatBits x = 0x80000000 := by
    rw [← wn]; exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩
  split_ifs with c
  · rw [decide_eq_true_eq, e] at c; exact ⟨fun h => absurd h (by decide), fun h => absurd c h.2⟩
  · rw [decide_eq_true_eq, e] at c
    rw [decide_eq_true_eq, wn]
    exact ⟨fun h => ⟨h, c⟩, fun h => h.1⟩

private theorem one_word : (1 : ℝ) = F32.wordVal 0x3f800000 := by
  obtain ⟨f1, v1⟩ := F32.one32_spec
  have := F32.val_eq_wordVal f1 (by change ExecFloat.Binary.toNatBits one32 < _; rw [one_w]; norm_num)
  change F32.val one32 = F32.wordVal (ExecFloat.Binary.toNatBits one32) at this
  rw [one_w] at this; rw [← this]; exact v1.symm

/-- Positive values are in the order of their words. -/
private theorem lt_one {x : Binary32} (h : Pos32 x) : F32.val x < 1 ↔ ExecFloat.Binary.toNatBits x < 0x3f800000 := by
  have w := pos_w h
  have e1 : F32.val x = F32.wordVal _ := F32.val_eq_wordVal h.1 (by omega)
  rw [e1, one_word]
  exact ⟨fun h => not_le.1 fun h' => absurd h (not_lt.2 (F32.wordVal_le h')), fun h => F32.wordVal_lt h⟩

private theorem eq_one {x : Binary32} (h1 : F32.val x = 1) : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
  obtain ⟨-, v1⟩ := F32.one32_spec
  have := F32.bits_eq_of_val (x := x) (y := one32) (by rw [h1]; exact v1.symm) (by rw [show F32.val one32 = 1 from v1]; norm_num)
  rw [this, one_w]

/-- Which words take the program itself. -/
private theorem good_iff (a b x : Binary32) : goodW (F32.wordOf a) (F32.wordOf b) (F32.wordOf x) = true ↔
    (0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7f800000) ∧
      (0 < ExecFloat.Binary.toNatBits b ∧ ExecFloat.Binary.toNatBits b < 0x7f800000) ∧
        0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3f800000 := by
  have k : ∀ (y : Binary32) (m : ℕ), m < 2 ^ 32 - 1 → ((F32.wordOf y - 1#32).toNat < m ↔
      0 < ExecFloat.Binary.toNatBits y ∧ ExecFloat.Binary.toNatBits y < m + 1) := fun y m hm => by
    have h2 := F32.bits32_lt y
    rw [BitVec.toNat_sub, wn, show (1#32).toNat = 1 from rfl]
    omega
  have e1 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  have e2 : (0x3f7fffff#32).toNat = 0x3f7fffff := rfl
  have k1 := k a 0x7f7fffff (by norm_num)
  have k2 := k b 0x7f7fffff (by norm_num)
  have k3 := k x 0x3f7fffff (by norm_num)
  unfold goodW
  rw [e1, e2]
  split_ifs with h h'
  · rw [decide_eq_true_eq, k3]; exact ⟨fun g => ⟨k1.1 h, k2.1 h', g⟩, fun g => g.2.2⟩
  · exact ⟨fun g => absurd g (by decide), fun g => absurd (k2.2 g.2.1) h'⟩
  · exact ⟨fun g => absurd g (by decide), fun g => absurd (k1.2 g.1) h⟩

/-- The words of `Mass0`, and of `Mass1` with `a` and `b` exchanged. -/
private theorem mass0_w {a b : Binary32} (h : Mass0 a b) :
    (ExecFloat.Binary.toNatBits a % 2 ^ 31 = 0 ∧ 0 < ExecFloat.Binary.toNatBits b ∧ ExecFloat.Binary.toNatBits b ≤ 0x7f800000) ∨
      ((0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7f800000) ∧ ExecFloat.Binary.toNatBits b = 0x7f800000) := by
  rcases h with ⟨h, h' | rfl⟩ | ⟨h, rfl⟩
  · have := zero_w h; have := pos_w h'; omega
  · have := zero_w h; have := inf_w; omega
  · have := pos_w h; have := inf_w; omega

private theorem w_cases {a b : Binary32} (h : Pos32 a ∧ Pos32 b ∨ Mass0 a b ∨ Mass1 a b) :
    (ExecFloat.Binary.toNatBits a ≤ 0x7f800000 ∨ ExecFloat.Binary.toNatBits a = 0x80000000) ∧
      (ExecFloat.Binary.toNatBits b ≤ 0x7f800000 ∨ ExecFloat.Binary.toNatBits b = 0x80000000) ∧
      ¬(ExecFloat.Binary.toNatBits a % 2 ^ 31 = 0 ∧ ExecFloat.Binary.toNatBits b % 2 ^ 31 = 0) ∧
      ¬(ExecFloat.Binary.toNatBits a = 0x7f800000 ∧ ExecFloat.Binary.toNatBits b = 0x7f800000) := by
  have la := F32.bits32_lt a
  have lb := F32.bits32_lt b
  rcases h with ⟨h, h'⟩ | h | h
  · have := pos_w h; have := pos_w h'; omega
  · have := mass0_w h; omega
  · have := mass0_w (a := b) (b := a) h; omega

/-- The value where one exists. -/
private theorem cold_ok {a b x : Binary32}
    (h : (ExecFloat.Binary.toNatBits a ≤ 0x7f800000 ∨ ExecFloat.Binary.toNatBits a = 0x80000000) ∧
      (ExecFloat.Binary.toNatBits b ≤ 0x7f800000 ∨ ExecFloat.Binary.toNatBits b = 0x80000000) ∧
      ¬(ExecFloat.Binary.toNatBits a % 2 ^ 31 = 0 ∧ ExecFloat.Binary.toNatBits b % 2 ^ 31 = 0) ∧
      ¬(ExecFloat.Binary.toNatBits a = 0x7f800000 ∧ ExecFloat.Binary.toNatBits b = 0x7f800000))
    (hx : ExecFloat.Binary.toNatBits x ≤ 0x3f800000 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) :
    coldF (F32.wordOf a) (F32.wordOf b) (F32.wordOf x) =
      if zeroW (F32.wordOf x) then F32.zero32 else if oneW (F32.wordOf x) then one32 else if zeroW (F32.wordOf a) then one32
        else if infW (F32.wordOf b) then one32 else F32.zero32 := by
  unfold coldF
  rw [ite_eq_right (good_w h.1), ite_eq_right (good_w h.2.1), ite_eq_right (by rw [badX_iff]; omega),
    ite_eq_right (by rw [Bool.and_eq_true, zero_iff, zero_iff]; exact h.2.2.1),
    ite_eq_right (by rw [Bool.and_eq_true, inf_iff, inf_iff]; exact h.2.2.2)]

private theorem cold_nan {ua ub ux : BitVec 32} (h : badW ua = true ∨ badW ub = true ∨ badX ux = true ∨ (zeroW ua && zeroW ub) = true ∨
    (infW ua && infW ub) = true) : ExecFloat.Binary.isNaN (coldF ua ub ux) = true := by
  unfold coldF
  by_cases c1 : badW ua = true
  · rw [ite_eq_left c1]; exact isNaN32
  by_cases c2 : badW ub = true
  · rw [ite_eq_right c1, ite_eq_left c2]; exact isNaN32
  by_cases c3 : badX ux = true
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]; exact isNaN32
  by_cases c4 : (zeroW ua && zeroW ub) = true
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]; exact isNaN32
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
    ite_eq_left ((((h.resolve_left c1).resolve_left c2).resolve_left c3).resolve_left c4)]
  exact isNaN32

private theorem bad_x {x : Binary32} (h : ExecFloat.Binary.isNaN x = true ∨ Neg32 x ∨ x = F32.inf32 ∨ F32.Fin32 x ∧ 1 < F32.val x) :
    badX (F32.wordOf x) = true := by
  have k : badW (F32.wordOf x) = true → badX (F32.wordOf x) = true := fun h => by
    rw [badX_iff]
    by_contra c
    refine good_w ?_ h
    have := F32.bits32_lt x
    omega
  rcases h with h | h | rfl | ⟨h, h'⟩
  · exact k (bad_w (.inl h))
  · exact k (bad_w (.inr h))
  · refine (badX_iff _).2 ?_; rw [inf_w]; decide
  · refine (badX_iff _).2 ?_
    have p : Pos32 x := ⟨h, by linarith only [h']⟩
    have w := pos_w p
    refine ⟨?_, by omega⟩
    by_contra c
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x3f800000 with q | q
    · linarith only [(lt_one p).2 q, h']
    · rw [F32.val_eq_wordVal h (by omega), show ExecFloat.Binary.toNatBits x = 0x3f800000 by omega, ← one_word] at h'
      exact lt_irrefl _ h'

/-- **`betainc_regf` within an ulp**, and its ends. -/
theorem fn_spec {K : Ker} (hK : KerOK K) (name cold : String) (n : Names) (f : Bool) : Spec32 (fn name cold n K f).run 0 := by
  refine ⟨fun a b x ha hb hx x1 => ?_, fun a b x h => ?_, fun a b x h => ?_, fun a b x h => ?_, fun a b x hx x1 => ?_⟩
  · rw [fn_run]; unfold fnF
    rw [ite_eq_left ((good_iff a b x).2 ⟨pos_w ha, pos_w hb, (pos_w hx).1, (lt_one hx).1 x1⟩)]
    exact ker_ok hK f ha hb hx x1
  · rw [fn_run]; unfold fnF
    have h' : badW (F32.wordOf a) = true ∨ badW (F32.wordOf b) = true ∨ badX (F32.wordOf x) = true := by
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
  · rw [fn_run]; unfold fnF
    rcases h with ⟨h, h'⟩ | ⟨rfl, rfl⟩
    · have w := zero_w h
      have w' := zero_w h'
      rw [ite_eq_right (by rw [good_iff]; omega)]
      exact cold_nan (.inr (.inr (.inr (.inl (by rw [Bool.and_eq_true, zero_iff, zero_iff]; omega)))))
    · have w := inf_w
      rw [ite_eq_right (by rw [good_iff]; omega)]
      exact cold_nan (.inr (.inr (.inr (.inr (by rw [Bool.and_eq_true, inf_iff]; exact ⟨w, w⟩)))))
  · have w := w_cases h
    refine ⟨fun hx => ?_, fun _ x1 => ?_⟩ <;> rw [fn_run] <;> unfold fnF
    · have wx := zero_w hx
      rw [ite_eq_right (by rw [good_iff]; omega), cold_ok w (by omega), ite_eq_left ((zero_iff x).2 (by omega))]
    · have wx := eq_one x1
      rw [ite_eq_right (by rw [good_iff]; omega), cold_ok w (by omega), ite_eq_right (by rw [zero_iff]; omega), ite_eq_left ((one_iff x).2 wx)]
  · have wx := pos_w hx
    have wx1 := (lt_one hx).1 x1
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [fn_run] <;> unfold fnF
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

end Mathri.Special.BetaincReg.F32
