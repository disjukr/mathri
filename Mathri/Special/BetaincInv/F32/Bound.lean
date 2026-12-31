/-
The binary32 `betainc_reg_inv` and `betaincc_reg_inv` are within an ulp (`fn_spec`): the arguments in the domain, and the ends.
-/
module

public import Mathri.Special.BetaincInv.F32.Fn
import Mathri.Special.BetaincInv.F32.Run
import Mathri.Special.BetaincInv.F32.CoreOk
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.F32.PosWord
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F32.Dual
import Mathri.F32.Directed
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg.F32
open Mathri.Special.Beta (Pos32 Zero32 Neg32)
open Mathri.Special.F32 (min_le pos_w word_pos zero_w one_w lt_one_w out_w)

/-! ## In the domain -/

private theorem g24 {x : Binary32} (h : F32.Fin32 x) : G24 (F32.val x) := by
  obtain ⟨m, e, h1, h2, h3⟩ := F32.onGrid_val h
  exact ⟨m, e, h1, by exact_mod_cast h2.le, h3⟩

private theorem ar {x : Binary32} (h : Pos32 x) : Ar (extF x) (F32.val x) := by
  obtain ⟨f, v⟩ := ext_spec h.1
  refine ⟨f, v, g24 h.1, min_le h, ?_⟩
  have := (le_abs_self _).trans (F32.abs_val_le_max h.1)
  rw [F32.maxR, F32.posMax_eq] at this
  exact this.trans (by norm_num)

private theorem pin {q : Binary32} (h : Pos32 q) (h1 : F32.val q < 1) : PIn (extF q) (cN 1 - extF q) (F32.val q) := by
  obtain ⟨f, v⟩ := ext_spec h.1
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  push_cast at v1
  have h0 := h.2
  have g := sub_fin f1 f (by
    rw [v1, v, abs_of_pos (by linarith only [h1])]
    exact le_trans (by linarith only [h0]) (by norm_num : (1 : ℝ) ≤ 2 ^ (1023 : ℤ)))
  exact ⟨f, g, h0, h1, .inl ⟨v, g24 h.1, by rw [sub_val g, v1, v]⟩⟩

private theorem in_ok (n : Nms) (f c : Bool) {a b q : Binary32} (ha : Pos32 a) (hb : Pos32 b) (hq : Pos32 q) (h1 : F32.val q < 1) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (∀ y : ℝ, 0 < y → y < 1 → (tailR c (F32.val a) (F32.val b) y = F32.val q ↔ y = x)) ∧
      F32.Fin32 (inF n f c a b q) ∧ |F32.val (inF n f c a b q) - x| ≤ 2 ^ (0 : ℤ) * F32.ulp x := by
  have key : ∀ {p : ℝ} {P Q : Binary64}, PIn P Q p → (∀ y, tailR c (F32.val a) (F32.val b) y = F32.val q ↔ FloatLib.Numerics.betainc (F32.val a) (F32.val b) y = p) →
      inF n f c a b q = coreF n f (extF a) (extF b) P Q → ∃ x : ℝ, 0 < x ∧ x < 1 ∧
        (∀ y : ℝ, 0 < y → y < 1 → (tailR c (F32.val a) (F32.val b) y = F32.val q ↔ y = x)) ∧
        F32.Fin32 (inF n f c a b q) ∧ |F32.val (inF n f c a b q) - x| ≤ 2 ^ (0 : ℤ) * F32.ulp x := fun {p P Q} hP ht e => by
    obtain ⟨X, r, u⟩ := core_ok n f (ar ha) (ar hb) hP
    rw [e]
    refine ⟨X, r.1, r.2.1, fun y y0 y1 => ?_, u⟩
    rw [ht]
    exact ⟨fun h => Root.unique ha.2 hb.2 ⟨y0, y1, h⟩ r, fun h => h ▸ r.2.2⟩
  cases c
  · exact key (pin hq h1) (fun y => Iff.rfl) rfl
  · refine key (pin hq h1).symm (fun y => ?_) rfl
    change 1 - _ = _ ↔ _
    constructor <;> intro h <;> linarith only [h]

/-! ## The ends -/

private theorem wn (x : Binary32) : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x

private theorem isNaN32 : ExecFloat.Binary.isNaN nan32 = true := by decide

private theorem pos_iff (a : Binary32) : posW (F32.wordOf a) = true ↔ 0 < ExecFloat.Binary.toNatBits a ∧ ExecFloat.Binary.toNatBits a < 0x7f800000 := by
  have h2 := F32.bits32_lt a
  unfold posW
  rw [decide_eq_true_eq, BitVec.toNat_sub, wn, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

private theorem two_iff (a b : Binary32) : (if posW (F32.wordOf a) then posW (F32.wordOf b) else false) = true ↔ Pos32 a ∧ Pos32 b := by
  have k : ∀ a, posW (F32.wordOf a) = true ↔ Pos32 a := fun a =>
    ⟨fun h => word_pos ((pos_iff a).1 h).1 ((pos_iff a).1 h).2, fun h => (pos_iff a).2 (pos_w h)⟩
  rw [← k a, ← k b]
  cases posW (F32.wordOf a) <;> simp

private theorem good_iff (a b x : Binary32) : goodW (F32.wordOf a) (F32.wordOf b) (F32.wordOf x) = true ↔ (Pos32 a ∧ Pos32 b) ∧
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3f800000 := by
  have h2 := F32.bits32_lt x
  unfold goodW
  by_cases h : (if posW (F32.wordOf a) then posW (F32.wordOf b) else false) = true
  · rw [ite_eq_left h, decide_eq_true_eq, BitVec.toNat_sub, wn, show (1#32).toNat = 1 from rfl, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl]
    simp only [(two_iff a b).1 h, true_and]; omega
  · rw [ite_eq_right h]
    exact ⟨fun k => absurd k Bool.false_ne_true, fun k => absurd ((two_iff a b).2 k.1) h⟩

/-- **Within an ulp**, and the ends. -/
theorem fn_spec (name ends : String) (n : Nms) (f c : Bool) : Spec32 c (fn name ends n f c).run 0 := by
  refine ⟨fun a b q ha hb hq h1 => ?_, fun a b q h => ?_, fun a b q h => ?_, fun a b q ha hb h => ?_, fun a b q ha hb h => ?_⟩ <;> rw [fn_run]
  · rw [ite_eq_left ((good_iff a b q).2 ⟨⟨ha, hb⟩, (pos_w hq).1, lt_one_w hq h1⟩)]
    exact in_ok n f c ha hb hq h1
  · have np : ¬ (Pos32 a ∧ Pos32 b) := fun k => h.elim (· k.1) (· k.2)
    rw [ite_eq_right (fun g => np ((good_iff a b q).1 g).1), endsF, ite_eq_right (fun g => np ((two_iff a b).1 g))]
    exact isNaN32
  · have w := out_w h
    rw [ite_eq_right (fun g => by have := ((good_iff a b q).1 g).2.2; omega), endsF]
    by_cases k : (if posW (F32.wordOf a) then posW (F32.wordOf b) else false) = true
    · rw [ite_eq_left k, ite_eq_right, ite_eq_right]
      · exact isNaN32
      · rw [decide_eq_true_eq]; intro e
        have := congrArg BitVec.toNat e; rw [wn] at this; simp at this; omega
      · rw [decide_eq_true_eq]; intro e
        have := congrArg BitVec.toNat e; rw [F32.ax_toNat] at this; simp at this
        have := F32.bits32_lt q; omega
    · rw [ite_eq_right k]; exact isNaN32
  · have w := zero_w h
    rw [ite_eq_right (fun g => by have := ((good_iff a b q).1 g).2; omega), endsF, ite_eq_left ((two_iff a b).2 ⟨ha, hb⟩), ite_eq_left]
    rw [decide_eq_true_eq]
    exact BitVec.eq_of_toNat_eq (by rw [F32.ax_toNat]; simp; omega)
  · subst h
    rw [ite_eq_right (fun g => by have := ((good_iff a b one32).1 g).2.2; rw [one_w] at this; omega), endsF,
      ite_eq_left ((two_iff a b).2 ⟨ha, hb⟩), ite_eq_right (by decide), ite_eq_left (by decide)]

end Mathri.Special.BetaincInv.F32
