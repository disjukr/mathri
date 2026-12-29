/-
Binary32 words of magnitudes, for functions of several arguments (`cathetusf`): the word of `|x|`,
its order, and the finite and infinite words.
-/
module

public import Mathri.Hypot.F32.Fn
public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Special.Cathetus.F32

open Mathri.F32 FloatLib.Floats
open Mathri.Hypot (IsInf32)
open Mathri.Hypot.F32 (wAbs)

set_option exponentiation.threshold 2000

private theorem abs_val_sub_word {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by
  have he : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0 := by omega
  have hv := val_of_word_sub x he
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    omega
  rw [hv, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
    abs_of_pos (zpow_pos (by norm_num) _), hm]

theorem wAbs_toNat (x : Binary32) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have c : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
  rw [wAbs, BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Mathri.F32.bits32_lt x)]

theorem fin_iff_wAbs (x : Binary32) : Fin32 x ↔ (wAbs x).toNat < 0x7f800000 := by
  rw [Fin32, fin_iff_word, wAbs_toNat]
  have := Mathri.F32.bits32_lt x
  omega

theorem inf_iff_wAbs (x : Binary32) : IsInf32 x ↔ wAbs x = 0x7f800000#32 := by
  have hx := wAbs_toNat x
  have hw := Mathri.F32.bits32_lt x
  constructor
  · rintro (h | h) <;> subst h <;> decide
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [hx] at h'
    simp only [BitVec.toNat_ofNat] at h'
    have : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨ ExecFloat.Binary.toNatBits x = 0xff800000 := by
      omega
    rcases this with h1 | h1
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl

theorem nan_wAbs {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) : 0x7f800000 < (wAbs x).toNat := by
  have hf : ¬ Fin32 x := by
    intro hf
    have := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
      (x := ExecFloat.Binary.toModel x) h
    exact Bool.false_ne_true (this.symm.trans hf)
  rw [fin_iff_wAbs] at hf
  refine lt_of_le_of_ne (not_lt.1 hf) (fun e => ?_)
  have hi : IsInf32 x := (inf_iff_wAbs x).2 (BitVec.eq_of_toNat_eq e.symm)
  rcases hi with rfl | rfl <;> exact absurd h (by decide)

/-- A larger word of magnitude is a larger magnitude. -/
theorem abs_lt_of_wAbs {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) (h : (wAbs x).toNat < (wAbs y).toNat) :
    |val x| < |val y| := by
  rw [wAbs_toNat, wAbs_toNat] at h
  by_cases hy0 : ExecFloat.Binary.toNatBits y % 2 ^ 31 < 2 ^ 23
  · rw [abs_val_sub_word (h.trans hy0), abs_val_sub_word hy0]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_zpow_pos _)
  · have vy := abs_val_word hy (not_lt.1 hy0)
    by_cases hx0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
    · rw [vy]
      refine (abs_val_lt_of_word32 hx0).trans_le (le_trans ?_ (wordAbs32_bounds _).1)
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [vy, abs_val_word hx (not_lt.1 hx0)]; exact wordAbs32_lt h

/-- The order of the words of two finite magnitudes is that of the magnitudes. -/
theorem wAbs_cmp {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) :
    (|val x| < |val y| → (wAbs x).toNat < (wAbs y).toNat) ∧
    (|val x| = |val y| → wAbs x = wAbs y) ∧
    ((wAbs x).toNat < (wAbs y).toNat → |val x| < |val y|) := by
  refine ⟨fun h => ?_, fun h => ?_, abs_lt_of_wAbs hx hy⟩
  · rcases lt_trichotomy (wAbs x).toNat (wAbs y).toNat with c | c | c
    · exact c
    · exfalso
      have e : ExecFloat.Binary.abs x = ExecFloat.Binary.abs y := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x),
          ← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs y), toNatBits_abs32, toNatBits_abs32,
          ← wAbs_toNat, ← wAbs_toNat, c]
      have := congrArg val e
      rw [val_abs hx, val_abs hy] at this
      exact absurd this h.ne
    · exact absurd (abs_lt_of_wAbs hy hx c) (not_lt.2 h.le)
  · rcases lt_trichotomy (wAbs x).toNat (wAbs y).toNat with c | c | c
    · exact absurd (abs_lt_of_wAbs hx hy c) h.ge.not_gt
    · exact BitVec.eq_of_toNat_eq c
    · exact absurd (abs_lt_of_wAbs hy hx c) h.le.not_gt

end Mathri.Special.Cathetus.F32
