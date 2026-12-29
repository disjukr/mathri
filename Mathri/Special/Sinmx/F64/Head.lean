/-
The head of a normal binary64 with its low 39 bits cleared, 14 bits (`Mathri.NoFma.hi`, for which
`Mathri.NoFma.hi_spec` clears 26 to 31 bits): its square and its cube are exact.
-/
module

public import Mathri.F64.Split
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 10000 in
private theorem hi39_aux {a : Binary64} (ha : Fin64 a) (h0 : 2 ^ (-1022 : ℤ) ≤ |val a|) (k : ℕ)
    (hk : k = 39) :
    Fin64 (hi a k) ∧
      (∃ M e : ℤ, val (hi a k) = M * 2 ^ e ∧ |M| < 2 ^ (53 - k) ∧ -1074 + (k : ℤ) ≤ e) ∧
      OnGrid (val a - val (hi a k)) ∧
      |val a - val (hi a k)| ≤ 2 ^ ((k : ℤ) - 52) * |val a| ∧ |val (hi a k)| ≤ |val a| := by
  have hw := toNatBits_lt64 a
  have hfw := (fin_iff_word64 a).1 ha
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hk64 : k < 64 := by omega
  have hW := hiWord_eq a k hk64
  rw [← hwdef] at hW
  set w' := hiWord a k with hw'def
  have hw' : w' < 2 ^ 64 := by omega
  have hb' : ExecFloat.Binary.toNatBits (hi a k) = w' := toNatBits_ofNatBits64 w' hw'
  -- the fields of the high word
  have hE' : w' / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 := by
    rw [hW]; subst hk; omega
  have hF' : w' % 2 ^ 52 = w % 2 ^ 52 - w % 2 ^ 52 % 2 ^ k := by
    rw [hW]; subst hk; omega
  have hS' : w' / 2 ^ 63 = w / 2 ^ 63 := by
    rw [hW]; subst hk; omega
  have hfin : Fin64 (hi a k) := fin_ofNatBits w' hw' (by rw [hE']; exact hfw)
  refine ⟨hfin, ?_⟩
  have hE0 : w / 2 ^ 52 % 2048 ≠ 0 := fun hE0 => by
    have h' := abs_lt_of_word ha (T := 1) le_rfl (by rw [← hwdef]; omega)
    have := h0.trans_lt h'
    norm_num at this
  -- normal
  have hv := val_of_word a ha hE0
  have hv' := val_of_word (hi a k) hfin (by rw [hb', hE']; exact hE0)
  rw [hb', hE', hF', hS'] at hv'
  rw [← hwdef] at hv
  set E := w / 2 ^ 52 % 2048
  set f := w % 2 ^ 52 with hfdef
  have hf : f < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  set g := f % 2 ^ k with hgdef
  have hg : g < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hgf : g ≤ f := Nat.mod_le _ _
  set σ : ℝ := if w / 2 ^ 63 = 1 then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set P : ℝ := (2 : ℝ) ^ ((E : ℤ) - 1075) with hP
  have hP0 : 0 < P := two_zpow_pos _
  -- the low part
  have hlow : val a - val (hi a k) = σ * (g : ℝ) * P := by
    rw [hv, hv']
    have : ((2 ^ 52 + (f - g) : ℕ) : ℝ) = ((2 ^ 52 + f : ℕ) : ℝ) - g := by
      rw [Nat.cast_add, Nat.cast_sub hgf, Nat.cast_add]; ring
    rw [this]; ring
  -- `2^52 + f - g` is a multiple of `2^k`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 ^ 52 + (f - g) = M * 2 ^ k ∧ M < 2 ^ (53 - k) := by
    refine ⟨(2 ^ 52 + f) / 2 ^ k, ?_, ?_⟩ <;>
      (subst hk; omega)
  refine ⟨⟨(if w / 2 ^ 63 = 1 then -1 else 1) * (M : ℤ), (E : ℤ) - 1075 + k, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hv', hM.1, hσ, hP]
    push_cast
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    split_ifs <;> ring
  · have : |(if w / 2 ^ 63 = 1 then (-1 : ℤ) else 1) * (M : ℤ)| = M := by
      split_ifs <;> simp
    rw [this]; exact_mod_cast hM.2
  · have : 1 ≤ E := Nat.one_le_iff_ne_zero.2 hE0
    omega
  · rw [hlow]
    refine ⟨(if w / 2 ^ 63 = 1 then -1 else 1) * (g : ℤ), (E : ℤ) - 1075, ?_, ?_, ?_⟩
    · rw [hσ]; push_cast; split_ifs <;> ring
    · have : |(if w / 2 ^ 63 = 1 then (-1 : ℤ) else 1) * (g : ℤ)| = g := by split_ifs <;> simp
      rw [this]
      have : g < 2 ^ 53 := by omega
      exact_mod_cast this
    · have : 1 ≤ E := Nat.one_le_iff_ne_zero.2 hE0
      omega
  · rw [hlow, hv, abs_mul, abs_mul, abs_mul, abs_mul, hσ1, abs_of_pos hP0, Nat.abs_cast, Nat.abs_cast]
    have hg' : (g : ℝ) ≤ 2 ^ ((k : ℤ) - 52) * ((2 ^ 52 + f : ℕ) : ℝ) := by
      have h1 : (g : ℝ) ≤ 2 ^ k := by exact_mod_cast hg.le
      have h2 : (2 : ℝ) ^ ((k : ℤ) - 52) * 2 ^ 52 = 2 ^ k := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have h3 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + f : ℕ) : ℝ) := by push_cast; linarith only [(Nat.cast_nonneg f : (0 : ℝ) ≤ f)]
      calc (g : ℝ) ≤ 2 ^ k := h1
        _ = 2 ^ ((k : ℤ) - 52) * 2 ^ 52 := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc 1 * (g : ℝ) * P ≤ 1 * (2 ^ ((k : ℤ) - 52) * ((2 ^ 52 + f : ℕ) : ℝ)) * P := by gcongr
      _ = _ := by ring
  · rw [hv, hv', abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hP0, Nat.abs_cast, Nat.abs_cast]
    have hs : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs]
    gcongr
    omega

/-- **The head of 14 bits.** -/
theorem hi39_spec {a : Binary64} (ha : Fin64 a) (h0 : 2 ^ (-1022 : ℤ) ≤ |val a|) :
    Fin64 (hi a 39) ∧ (∃ M e : ℤ, val (hi a 39) = M * 2 ^ e ∧ |M| < 2 ^ 14) ∧
      OnGrid (val a - val (hi a 39)) ∧ |val a - val (hi a 39)| ≤ 1 / 2 ^ 13 * |val a| ∧
      |val (hi a 39)| ≤ |val a| := by
  obtain ⟨f, ⟨M, e, h1, h2, -⟩, h3, h4, h5⟩ := hi39_aux ha h0 39 rfl
  exact ⟨f, ⟨M, e, h1, h2⟩, h3, h4.trans (le_of_eq (by norm_num)), h5⟩

end Mathri.Special.Sinmx.F64
