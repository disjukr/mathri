/-
The inputs of trivial results in binary32 (`Mathri.IR.Exp.quick`): the finite `x` whose magnitude is below one
word or from another up. `x` with a magnitude between the two, an infinity and a NaN are each rare over all
magnitudes, so that both comparisons are predictable, while small against large is not and is left to a select.
-/
module

public import Mathri.IR.Quick
public import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- The word of `|x|`. -/
def axE : Exp [.f32] .u32 := .and (.bits (v# 0)) (.word 0x7fffffff#32)

/-- `|x|`'s word is below `S`. -/
def smallE (S : ℕ) : Exp [.f32] .bool := .ult axE (.word (.ofNat 32 S))

/-- `|x|`'s word is below `S`, or from `B` up but no infinity or NaN. -/
def quickCond (S B : ℕ) : Exp [.f32] .bool :=
  .ult (.or
      (.ite (.ult (.isub axE (.word (.ofNat 32 S))) (.word (.ofNat 32 (B - S)))) (.word 1#32) (.word 0#32))
      (.ite (.ult axE (.word 0x7f800000#32)) (.word 0#32) (.word 1#32)))
    (.word 1#32)

theorem axE_toNat (m : Mode) (pool : ℕ → Binary32) (x : Binary32) :
    BitVec.toNat (axE.evalM m pool (.cons x .nil)) = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  word_abs_toNat _ (bits32_lt x)

theorem smallE_iff (m : Mode) (pool : ℕ → Binary32) (x : Binary32) {S : ℕ} (hS : S < 2 ^ 31) :
    (smallE S).evalM m pool (.cons x .nil) = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < S := by
  have h := axE_toNat m pool x
  have hw : (BitVec.ofNat 32 S).toNat = S := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hS.trans (by norm_num))]
  refine decide_eq_true_iff.trans ?_
  change BitVec.toNat (axE.evalM m pool (.cons x .nil)) < (BitVec.ofNat 32 S).toNat ↔ _
  rw [h, hw]

/-- The sign bit of `x` is clear. -/
def posE : Exp [.f32] .bool := .ult (.bits (v# 0)) (.word 0x80000000#32)

theorem posE_iff (m : Mode) (pool : ℕ → Binary32) (x : Binary32) :
    posE.evalM m pool (.cons x .nil) = true ↔ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
  have h : BitVec.toNat (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = ExecFloat.Binary.toNatBits x :=
    word32_toNat x
  refine decide_eq_true_iff.trans ?_
  change BitVec.toNat (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) < 2 ^ 31 ↔ _
  rw [h]

private theorem cond_word (a : BitVec 32) {S B : ℕ} (hSB : S < B) (hB : B < 0x7f800000)
    (ha : a.toNat < 2 ^ 31) :
    BitVec.toNat ((if decide ((a - BitVec.ofNat 32 S).toNat < (BitVec.ofNat 32 (B - S)).toNat) = true then 1#32
          else 0#32) |||
        (if decide (a.toNat < (0x7f800000#32).toNat) = true then 0#32 else 1#32)) < (1#32).toNat ↔
      (a.toNat < S ∨ B ≤ a.toNat) ∧ a.toNat < 0x7f800000 := by
  have h2 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  simp only [decide_eq_true_eq]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h2, Nat.mod_eq_of_lt (by omega : S < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : B - S < 2 ^ 32)]
  generalize a.toNat = n at ha
  split_ifs with h3 h4 h4
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => ⟨by omega, h4⟩, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

/-- **What `quickCond` says of `x`**: it is finite, with a magnitude below that of `S` or from that of `B` up. -/
theorem quickCond_spec {m : Mode} {pool : ℕ → Binary32} {x : Binary32} {S B : ℕ} (hS : 2 ^ 23 ≤ S)
    (hSB : S < B) (hB : B < 0x7f800000) (h : (quickCond S B).evalM m pool (.cons x .nil) = true) :
    Fin32 x ∧ ((ExecFloat.Binary.toNatBits x % 2 ^ 31 < S ∧ |val x| < wordAbs32 S) ∨
      (B ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ wordAbs32 B ≤ |val x|)) := by
  have ha := axE_toNat m pool x
  have hlt := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (by norm_num : 0 < 2 ^ 31)
  have h' := (cond_word (axE.evalM m pool (.cons x .nil)) hSB hB (by rw [ha]; exact hlt)).1
    (of_decide_eq_true h)
  rw [ha] at h'
  obtain ⟨h1, h2⟩ := h'
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  refine ⟨hx, h1.imp (fun h => ⟨h, (word_cmp32 hx hS).1 h⟩) fun h => ⟨h, ?_⟩⟩
  obtain ⟨-, he, hg⟩ := word_cmp32 hx (c := B) (by omega)
  rcases h.eq_or_lt with h | h
  · exact (he h.symm).ge
  · exact (hg h).le

/-- `|x|`'s word is in `[S, H)`. -/
def rangeE (S H : ℕ) : Exp [.f32] .bool := .ult (.isub axE (.word (.ofNat 32 S))) (.word (.ofNat 32 (H - S)))

theorem rangeE_iff (m : Mode) (pool : ℕ → Binary32) (x : Binary32) {S H : ℕ} (hSH : S < H) (hH : H < 2 ^ 31) :
    (rangeE S H).evalM m pool (.cons x .nil) = true ↔
      S ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < H := by
  have ha := axE_toNat m pool x
  have hlt := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (by norm_num : 0 < 2 ^ 31)
  refine decide_eq_true_iff.trans ?_
  change BitVec.toNat (axE.evalM m pool (.cons x .nil) - BitVec.ofNat 32 S) < (BitVec.ofNat 32 (H - S)).toNat ↔ _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha, Nat.mod_eq_of_lt (by omega : S < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : H - S < 2 ^ 32)]
  omega

/-- **A fast path on `|x| < H` made one on `S ≤ |x| < H`**, the small `x` taken by a `q` on `quickCond S B`. The
first test of `f` is `ht`, by `fun _ _ _ => rfl`. -/
theorem quickAt_or (f : Fn1) {S H B : ℕ} {val : Exp [.f32] .f32} (name : String) (hSH : S < H) (hH : H < 2 ^ 31)
    (hSB : S < B) (hB : B < 0x7f800000)
    (ht : ∀ m pool (x : Binary32),
      f.body.testM m pool (.cons x .nil) = some ((smallE H).evalM m pool (.cons x .nil))) :
    f.QuickOr (f.quickAt (rangeE S H) ⟨quickCond S B, val⟩ name) ⟨quickCond S B, val⟩ := by
  refine f.quickAt_or name ht (fun m pool x h => ?_) fun m pool x h h' => ?_
  · exact (smallE_iff m pool x hH).2 ((rangeE_iff m pool x hSH hH).1 h).2
  · have h' := (smallE_iff m pool x hH).1 h'
    have h := mt (rangeE_iff m pool x hSH hH).2 (by rw [h]; decide)
    have ha := axE_toNat m pool x
    exact decide_eq_true ((cond_word (axE.evalM m pool (.cons x .nil)) hSB hB (by rw [ha]; omega)).2
      (by rw [ha]; omega))

end Mathri.F32
