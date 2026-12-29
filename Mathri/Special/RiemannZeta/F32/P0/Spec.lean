/-
**The binary32 `riemann_zeta` is within one ulp of `ζ(s)` at every input**, with FMA and without (`fn_spec`).
-/
module

public import Mathri.Special.RiemannZeta.F32.Fn
public import Mathri.Special.RiemannZeta.F32.Data
public import Mathri.Special.RiemannZeta.Spec
import Mathri.Special.RiemannZeta.F32.Kernel
import Mathri.Special.RiemannZeta.F32.Far
import Mathri.Special.RiemannZeta.Reflect
import Mathri.Special.F32.RndClose
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Special.RiemannZeta.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.Special.RiemannZeta.F32.Data (tab)

/-- The program with its table. -/
abbrev prog (fma : Bool) (name : String) : IR.Fn1 := fn fma tab name

private theorem sub_top (b : ℕ) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 b - 0x80000000#32).toNat = (b + 2 ^ 31) % 2 ^ 32 := by
  have h : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  rw [BitVec.toNat_sub, h]
  change (2 ^ 32 - 2 ^ 31 + b) % 2 ^ 32 = _
  omega

/-- The test of the main range. -/
private theorem main_iff (b m : ℕ) :
    (if b < (0x42000000#32).toNat then true else decide (m < (0x42a00001#32).toNat)) = true ↔
      (b < 0x42000000 ∨ m < 0x42a00001) := by
  change (if b < 0x42000000 then true else decide (m < 0x42a00001)) = true ↔ _
  split_ifs with h <;> simp [h]

private theorem w32 : F32.wordAbs32 0x42000000 = 32 := by norm_num [F32.wordAbs32]
private theorem w80 : F32.wordAbs32 0x42a00000 = 80 := by norm_num [F32.wordAbs32]
private theorem w1 : F32.wordAbs32 0x3f800000 = 1 := by norm_num [F32.wordAbs32]

private theorem one_val : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = 1 := by
  have := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem zero_val : F32.Fin32 (ExecFloat.Binary.ofNatBits 0) ∧ F32.val (ExecFloat.Binary.ofNatBits 0) = 0 := by
  have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at this; exact this

/-- The words of a finite `x` and its value. -/
private theorem cases_word {x : Binary32} (hx : F32.Fin32 x) :
    let b := ExecFloat.Binary.toNatBits x
    ((b < 0x42000000 ∨ (b + 2 ^ 31) % 2 ^ 32 < 0x42a00001) ↔ -80 ≤ F32.val x ∧ F32.val x < 32) ∧
      (b = 0x3f800000 ↔ F32.val x = 1) ∧
      (¬ (b < 0x42000000 ∨ (b + 2 ^ 31) % 2 ^ 32 < 0x42a00001) → (b < 0x7f800001 ↔ 32 ≤ F32.val x)) := by
  intro b
  have hb : b < 2 ^ 32 := F32.bits32_lt x
  have hf : b % 2 ^ 31 < 0x7f800000 := F32.word_fin hx
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have c1 := F32.word_cmp32 hx (c := 0x42000000) (by norm_num)
  have c2 := F32.word_cmp32 hx (c := 0x42a00000) (by norm_num)
  have c3 := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [w32] at c1
  rw [w80] at c2
  rw [w1] at c3
  change (b % 2 ^ 31 < _ → _) ∧ (b % 2 ^ 31 = _ → _) ∧ (_ < b % 2 ^ 31 → _) at c1 c2 c3
  change b < 2 ^ 31 → _ at s1
  change 2 ^ 31 ≤ b → _ at s2
  clear_value b
  generalize F32.val x = X at *
  rcases lt_or_ge b (2 ^ 31) with h | h
  · have X0 := s1 h
    rw [abs_of_nonneg X0] at c1 c2 c3
    rw [Nat.mod_eq_of_lt h] at c1 c2 c3 hf
    refine ⟨⟨fun h1 => ⟨by linarith only [X0], c1.1 (by omega)⟩, fun h1 => ?_⟩, ⟨c3.2.1, fun h1 => ?_⟩, fun h1 =>
      ⟨fun _ => ?_, fun _ => by omega⟩⟩
    · by_contra h2
      rcases (by omega : b = 0x42000000 ∨ 0x42000000 < b) with h3 | h3
      · linarith only [c1.2.1 h3, h1.2]
      · linarith only [c1.2.2 h3, h1.2]
    · rcases lt_trichotomy b 0x3f800000 with h3 | h3 | h3
      · exact absurd h1 (c3.1 h3).ne
      · exact h3
      · exact absurd h1 (c3.2.2 h3).ne'
    · rcases (by omega : b = 0x42000000 ∨ 0x42000000 < b) with h3 | h3
      · exact (c1.2.1 h3).ge
      · exact (c1.2.2 h3).le
  · have X0 := s2 h
    rw [abs_of_nonpos X0] at c1 c2 c3
    have e : b % 2 ^ 31 = b - 2 ^ 31 := by omega
    rw [e] at c1 c2 c3 hf
    refine ⟨⟨fun h1 => ⟨?_, by linarith only [X0]⟩, fun h1 => ?_⟩, ⟨fun h1 => by omega, fun h1 => ?_⟩, fun h1 =>
      ⟨fun _ => by omega, fun h2 => ?_⟩⟩
    · rcases (by omega : b - 2 ^ 31 = 0x42a00000 ∨ b - 2 ^ 31 < 0x42a00000) with h3 | h3
      · linarith only [c2.2.1 h3]
      · linarith only [c2.1 h3]
    · by_contra h2
      linarith only [c2.2.2 (by omega), h1.1]
    · linarith only [X0, h1]
    · linarith only [X0, h2]

/-- **`riemann_zetaf` within one ulp.** -/
theorem fn_spec (fma : Bool) (name : String) : RiemannZetaSpec32 (prog fma name).run 0 := by
  have run : ∀ x, (prog fma name).run x = zetaF fma tab x := fn_run fma tab name
  -- the main range
  have main : ∀ x : Binary32, F32.Fin32 x → -80 ≤ F32.val x → F32.val x < 32 → F32.val x ≠ 1 →
      zetaF fma tab x = rndF (mainF fma tab (extF x)) := by
    intro x hx h1 h2 h3
    have hb := F32.bits32_lt x
    obtain ⟨k1, k2, -⟩ := cases_word hx
    have k1 := k1.2 ⟨h1, h2⟩
    have k2 : ExecFloat.Binary.toNatBits x ≠ 0x3f800000 := fun h => h3 (k2.1 h)
    unfold zetaF
    dsimp only
    rw [ite_eq_left, ite_eq_right]
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at this
      exact k2 this
    · rw [sub_top _ hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact (main_iff _ _).2 k1
  -- from 32 on
  have top : ∀ x : Binary32, F32.Fin32 x → 32 ≤ F32.val x →
      zetaF fma tab x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
    intro x hx h1
    have hb := F32.bits32_lt x
    obtain ⟨k1, -, k3⟩ := cases_word hx
    have k0 : ¬ _ := fun h => absurd (k1.1 h).2 (not_lt.2 h1)
    have k3 := (k3 k0).2 h1
    unfold zetaF
    dsimp only
    rw [ite_eq_right, ite_eq_left]
    · rfl
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; exact k3
    · rw [sub_top _ hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact fun h => k0 ((main_iff _ _).1 h)
  -- below -80
  have low : ∀ x : Binary32, F32.Fin32 x → F32.val x < -80 →
      zetaF fma tab x = farF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x) := by
    intro x hx h1
    have hb := F32.bits32_lt x
    have hf := F32.word_fin hx
    obtain ⟨k1, -, k3⟩ := cases_word hx
    have k0 : ¬ _ := fun h => absurd (k1.1 h).1 (not_le.2 h1)
    have k3 : ¬ _ := fun h => absurd ((k3 k0).1 h) (by linarith only [h1])
    unfold zetaF
    dsimp only
    rw [ite_eq_right, ite_eq_right, ite_eq_left]
    · rw [sub_top _ hb]
      change _ < 0x7f800000
      change ¬ _ < 0x7f800001 at k3
      omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; exact k3
    · rw [sub_top _ hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact fun h => k0 ((main_iff _ _).1 h)
  refine ⟨fun x hx h1 => ?_, fun x hx ⟨n, hn⟩ => ?_, fun x hx h1 => ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [run]
    rcases lt_or_ge (F32.val x) (-80) with h2 | h2
    · rw [low x hx h2]
      rcases far_spec hx h2.le with ⟨⟨n, hn⟩, h⟩ | ⟨-, h, hb⟩
      · left
        rw [h, hn, zetaR_trivial, sub_zero, zero_val.2, abs_zero]
        have := F32.ulp_ge 0
        rw [abs_zero, mul_zero] at this
        exact ⟨zero_val.1, by rw [zpow_zero, one_mul]; exact this⟩
      · right
        have u0 := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge (zetaR (F32.val x)))
        refine ⟨h, ?_⟩
        rw [max32_def, zpow_zero, one_mul]
        have : (2 : ℝ) ^ 128 - 2 ^ 104 ≤ 2 ^ 130 := by norm_num
        linarith only [this, hb, u0]
    rcases lt_or_ge (F32.val x) 32 with h3 | h3
    · rw [main x hx h2 h3 h1]
      obtain ⟨f, e, -⟩ := main_spec fma hx h2 h3 h1
      exact rnd_close f e
    · left
      rw [top x hx h3]
      refine ⟨one_val.1, ?_⟩
      have z1 := one_le_zetaR (s := F32.val x) (by linarith only [h3])
      have z2 := zetaR_sub_one_le (s := F32.val x) (by linarith only [h3])
      have z3 : (2 : ℝ) ^ (2 - F32.val x) ≤ 2 ^ (-24 : ℤ) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h3])
      have u0 := F32.ulp_ge (zetaR (F32.val x))
      rw [abs_of_pos (by linarith only [z1])] at u0
      rw [one_val.2, zpow_zero, one_mul, abs_sub_comm, abs_of_nonneg (by linarith only [z1])]
      have k := mul_le_mul_of_nonneg_left z1 (by positivity : (0 : ℝ) ≤ 2 ^ (-24 : ℤ))
      linarith only [z2, z3, u0, k]
  · rw [run]
    have hz : zetaR (F32.val x) = 0 := by rw [hn]; exact zetaR_trivial n
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases lt_or_ge (F32.val x) (-80) with h2 | h2
    · rw [low x hx h2]
      rcases far_spec hx h2.le with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; exact zero_val
      · exact absurd ⟨n, hn⟩ h
    · have h3 : F32.val x < 32 := by rw [hn]; linarith only [n0]
      have h1 : F32.val x ≠ 1 := by rw [hn]; intro h; linarith only [n0, h]
      rw [main x hx h2 h3 h1]
      obtain ⟨f, -, e⟩ := main_spec fma hx h2 h3 h1
      have e := e hz
      obtain ⟨g1, g2⟩ := rnd_spec f (by rw [e, abs_zero]; positivity)
      rw [e, F32.roundAt_of_onGrid F32.onGrid_zero] at g2
      exact ⟨g1, g2⟩
  · have hb := ((cases_word hx).2.1).2 h1
    rw [run]
    unfold zetaF
    simp only [hb]
    rfl
  · rw [run]; exact one_val.1
  · rw [run]; exact one_val.2
  · rw [run]; cases fma <;> decide +kernel
  · rw [run]
    have hb := F32.bits32_lt x
    have hn : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra h
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000) with h | h
      · exact F32.nan_not_fin hx (F32.fin_of_magword h)
      · rw [(F32.inf_of_magword h).2] at hx; exact absurd hx (by decide)
    have e : zetaF fma tab x = ExecFloat.Binary.ofNatBits 0x7fc00000 := by
      unfold zetaF
      dsimp only
      rw [ite_eq_right, ite_eq_right, ite_eq_right]
      · rfl
      · rw [sub_top _ hb]; change ¬ _ < 0x7f800000; omega
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; change ¬ _ < 0x7f800001; omega
      · rw [sub_top _ hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        intro h; have := (main_iff _ _).1 h; omega
    rw [e]; decide +kernel

end Mathri.Special.RiemannZeta.F32
