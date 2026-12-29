/-
**The binary32 Hurwitz zeta function is within one ulp on its whole domain**, with FMA and without
(`fn_spec`).
-/
module

public import Mathri.Special.Zeta.F32.Fn
public import Mathri.Special.Zeta.Spec
import Mathri.Special.Zeta.F32.Sum
import Mathri.Special.F32.RndClose26
import Mathri.Pow.F32.Word
import Mathri.F64.Exact
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Bits
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

private theorem sub_nat {b c : ℕ} (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 b - BitVec.ofNat 32 c).toNat = (b + (2 ^ 32 - c)) % 2 ^ 32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, add_comm]

private theorem nat_of {b : ℕ} (hb : b < 2 ^ 32) : (BitVec.ofNat 32 b).toNat = b := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

private theorem mag_of {b : ℕ} (hb : b < 2 ^ 32) : (BitVec.ofNat 32 b &&& 0x7fffffff#32).toNat = b % 2 ^ 31 := by
  rw [BitVec.toNat_and, nat_of hb, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem eq_of {b c : ℕ} (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) : BitVec.ofNat 32 b = BitVec.ofNat 32 c ↔ b = c := by
  rw [← BitVec.toNat_inj, nat_of hb, nat_of hc]

/-- `coldF` on the words as numbers. -/
private theorem cold_nat {u v : ℕ} (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    coldF (BitVec.ofNat 32 u) (BitVec.ofNat 32 v) =
      if 0x3f800000 ≤ u ∧ u ≤ 0x7f800000 then
        if u = 0x3f800000 then if 0x7f800000 < v % 2 ^ 31 then qnan else pinf
        else if 1 ≤ v ∧ v ≤ 0x7f800000 then
          if v = 0x7f800000 then ExecFloat.Binary.ofNatBits 0
          else if v = 0x3f800000 then ExecFloat.Binary.ofNatBits 0x3f800000
          else if v < 0x3f800000 then pinf else ExecFloat.Binary.ofNatBits 0
        else if v % 2 ^ 31 = 0 then pinf
        else if v % 2 ^ 31 < 0x7f800000 then
          if yIntW (BitVec.ofNat 32 v &&& 0x7fffffff#32) then pinf else qnan
        else qnan
      else qnan := by
  have c1 : (BitVec.ofNat 32 u - 0x3f800000#32).toNat < (0x40000001#32).toNat ↔ 0x3f800000 ≤ u ∧ u ≤ 0x7f800000 := by
    rw [sub_nat hu (by norm_num)]; change _ < 0x40000001 ↔ _; omega
  have c2 : BitVec.ofNat 32 u = 0x3f800000#32 ↔ u = 0x3f800000 := eq_of hu (by norm_num)
  have c3 : (0x7f800000#32).toNat < (BitVec.ofNat 32 v &&& 0x7fffffff#32).toNat ↔ 0x7f800000 < v % 2 ^ 31 := by
    rw [mag_of hv]; rfl
  have c4 : (BitVec.ofNat 32 v - 1#32).toNat < (0x7f800000#32).toNat ↔ 1 ≤ v ∧ v ≤ 0x7f800000 := by
    rw [sub_nat hv (by norm_num)]; change _ < 0x7f800000 ↔ _; omega
  have c5 : BitVec.ofNat 32 v = 0x7f800000#32 ↔ v = 0x7f800000 := eq_of hv (by norm_num)
  have c6 : BitVec.ofNat 32 v = 0x3f800000#32 ↔ v = 0x3f800000 := eq_of hv (by norm_num)
  have c7 : (BitVec.ofNat 32 v).toNat < (0x3f800000#32).toNat ↔ v < 0x3f800000 := by rw [nat_of hv]; rfl
  have c8 : BitVec.ofNat 32 v &&& 0x7fffffff#32 = 0#32 ↔ v % 2 ^ 31 = 0 := by rw [← BitVec.toNat_inj, mag_of hv]; rfl
  have c9 : (BitVec.ofNat 32 v &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ↔ v % 2 ^ 31 < 0x7f800000 := by
    rw [mag_of hv]; rfl
  unfold coldF
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  rfl

/-- `zetaF` by its two cases. -/
private theorem zeta_nat (b : Bool) (s q : Binary32) :
    zetaF b s q = if (0x3f800000 < ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s < 0x7f800000) ∧
        (0 < ExecFloat.Binary.toNatBits q ∧ ExecFloat.Binary.toNatBits q < 0x7f800000) then rndF (sumF b s q)
      else coldF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q)) := by
  have hu := F32.bits32_lt s
  have hv := F32.bits32_lt q
  unfold zetaF
  dsimp only
  generalize ExecFloat.Binary.toNatBits s = u at *
  generalize ExecFloat.Binary.toNatBits q = v at *
  have c1 : (BitVec.ofNat 32 u - 0x3f800001#32).toNat < (0x3fffffff#32).toNat ↔ 0x3f800000 < u ∧ u < 0x7f800000 := by
    rw [sub_nat hu (by norm_num)]; change _ < 0x3fffffff ↔ _; omega
  have c2 : (BitVec.ofNat 32 v - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 0 < v ∧ v < 0x7f800000 := by
    rw [sub_nat hv (by norm_num)]; change _ < 0x7f7fffff ↔ _; omega
  simp only [c1, c2]
  by_cases h1 : 0x3f800000 < u ∧ u < 0x7f800000 <;> by_cases h2 : 0 < v ∧ v < 0x7f800000 <;> simp [h1, h2]

/-- The word of a finite `x` against 1 and 0. -/
private theorem words {x : Binary32} (hx : F32.Fin32 x) :
    let b := ExecFloat.Binary.toNatBits x
    b % 2 ^ 31 < 0x7f800000 ∧ (F32.val x = 1 ↔ b = 0x3f800000) ∧ (1 < F32.val x ↔ 0x3f800000 < b ∧ b < 2 ^ 31) ∧
      (0 < F32.val x ↔ 0 < b ∧ b < 2 ^ 31) ∧ (F32.val x = 0 ↔ b % 2 ^ 31 = 0) := by
  intro b
  have hb : b < 2 ^ 32 := F32.bits32_lt x
  have hf : b % 2 ^ 31 < 0x7f800000 := F32.word_fin hx
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have c3 := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [show F32.wordAbs32 0x3f800000 = 1 by norm_num [F32.wordAbs32]] at c3
  change (b % 2 ^ 31 < _ → _) ∧ (b % 2 ^ 31 = _ → _) ∧ (_ < b % 2 ^ 31 → _) at c3
  change b < 2 ^ 31 → _ at s1
  change 2 ^ 31 ≤ b → _ at s2
  change b % 2 ^ 31 ≠ 0 → _ at s3
  change b % 2 ^ 31 = 0 → _ at s4
  clear_value b
  generalize F32.val x = X at *
  have hz : X = 0 ↔ b % 2 ^ 31 = 0 := ⟨fun h => by by_contra h2; exact s3 h2 h, s4⟩
  refine ⟨hf, ?_⟩
  rcases lt_or_ge b (2 ^ 31) with h | h
  · have X0 := s1 h
    have e : b % 2 ^ 31 = b := Nat.mod_eq_of_lt h
    rw [abs_of_nonneg X0, e] at c3
    refine ⟨⟨fun h1 => ?_, c3.2.1⟩, ⟨fun h1 => ⟨?_, h⟩, fun h1 => c3.2.2 h1.1⟩, ⟨fun h1 => ⟨?_, h⟩, fun h1 => ?_⟩, hz⟩
    · rcases lt_trichotomy b 0x3f800000 with h3 | h3 | h3
      · exact absurd h1 (c3.1 h3).ne
      · exact h3
      · exact absurd h1 (c3.2.2 h3).ne'
    · by_contra h2
      rcases (by omega : b < 0x3f800000 ∨ b = 0x3f800000) with h3 | h3
      · linarith only [c3.1 h3, h1]
      · linarith only [c3.2.1 h3, h1]
    · by_contra h2
      exact h1.ne' (hz.2 (by omega))
    · exact lt_of_le_of_ne X0 (Ne.symm (s3 (by omega)))
  · have X0 := s2 h
    refine ⟨⟨fun h1 => by linarith only [h1, X0], fun h1 => by omega⟩, ⟨fun h1 => by linarith only [h1, X0], fun h1 => by omega⟩,
      ⟨fun h1 => by linarith only [h1, X0], fun h1 => by omega⟩, hz⟩

private theorem inf_word : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 ∧
    ExecFloat.Binary.toNatBits F32.ninf32 = 0xff800000 := by decide +kernel

private theorem nan_word {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  by_contra h
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∨
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000) with h | h
  · exact F32.nan_not_fin hx (F32.fin_of_magword h)
  · rw [(F32.inf_of_magword h).2] at hx; exact absurd hx (by decide)

private theorem one_val32 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = 1 := by
  have := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem zero_val32 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0) ∧ F32.val (ExecFloat.Binary.ofNatBits 0) = 0 := by
  have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at this; exact this

private theorem qnan_nan : ExecFloat.Binary.isNaN qnan = true := by decide +kernel

private theorem above_word {s : Binary32} (h : Above32 s) :
    0x3f800000 < ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s ≤ 0x7f800000 := by
  rcases h with ⟨fs, h⟩ | rfl
  · obtain ⟨h1, -, h2, -, -⟩ := words fs
    have := h2.1 h
    omega
  · rw [inf_word.1]; omega

/-- A large sum rounds to `+∞`. -/
private theorem rnd_big {y : Binary64} (fy : Fin64 y) (h : 2 ^ 128 ≤ val y) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    Close32 (rndF y) v 0 := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have u0 := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge v)
  have m : max32 < 2 ^ 128 := by rw [max32_def]; norm_num
  right
  refine ⟨?_, by rw [abs_of_pos v0, zpow_zero, one_mul]; linarith only [m, hv, u0]⟩
  unfold infOf32
  rw [ite_eq_right (not_lt.2 v0.le)]
  exact rnd_inf fy (le_trans (by norm_num) h)

/-- **`zetaf` within one ulp.** -/
theorem fn_spec (b : Bool) (name : String) : ZetaSpec32 (fn b name).run 0 := by
  have run : ∀ s q, (fn b name).run s q = zetaF b s q := fn_run b name
  have cold : ∀ s q : Binary32, ¬ ((0x3f800000 < ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s < 0x7f800000) ∧
      (0 < ExecFloat.Binary.toNatBits q ∧ ExecFloat.Binary.toNatBits q < 0x7f800000)) → (fn b name).run s q = _ :=
    fun s q h => (run s q).trans ((zeta_nat b s q).trans ((ite_eq_right h).trans
      (cold_nat (F32.bits32_lt s) (F32.bits32_lt q))))
  refine ⟨fun s q hs hq h1 h2 => ?_, fun s q hs h1 hq => ?_, fun s q hs => ?_, fun s q hs hq h1 h2 => ?_,
    fun s q hs hq => ?_, fun s hs => ?_, fun q hq h0 => ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩, fun s q h => ?_⟩
  · -- the domain
    obtain ⟨a1, -, a2, -, -⟩ := words hs
    obtain ⟨b1, -, -, b2, -⟩ := words hq
    have a2 := a2.1 h1
    have b2 := b2.1 h2
    rw [run, zeta_nat, ite_eq_left (by omega)]
    obtain ⟨f, h | ⟨h3, h4⟩⟩ := sum_spec b hs hq h1 h2
    · exact rnd_close26 f h
    · exact rnd_big f h3 h4
  · obtain ⟨-, a2, -⟩ := words hs
    have a2 := a2.1 h1
    have := F32.word_not_nan hq
    rw [cold s q (by omega), ite_eq_left (by omega), ite_eq_left a2, ite_eq_right (by omega)]
    rfl
  · have : ¬ (0x3f800000 ≤ ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s ≤ 0x7f800000) := by
      rcases hs with ⟨fs, h⟩ | rfl
      · obtain ⟨a1, a2, a3, -⟩ := words fs
        intro h5
        rcases (by omega : ExecFloat.Binary.toNatBits s = 0x3f800000 ∨
          (0x3f800000 < ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s < 2 ^ 31)) with h6 | h6
        · linarith only [a2.2 h6, h]
        · linarith only [a3.2 h6, h]
      · rw [inf_word.2]; omega
    rw [cold s q (by omega), ite_eq_right this]
    exact qnan_nan
  · have a := above_word hs
    obtain ⟨b1, -, -, b2, b3⟩ := words hq
    have b2 : ¬ _ := fun h => absurd (b2.2 h) (not_lt.2 h1)
    have hb := F32.bits32_lt q
    rw [cold s q (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h3 : F32.val q = 0
    · rw [ite_eq_left (b3.1 h3)]; rfl
    · have h4 : ¬ _ := fun h => h3 (b3.2 h)
      rw [ite_eq_right h4, ite_eq_left b1, ite_eq_left ((isInt_val_iff hq h3 _ (mag_of hb)).2 h2)]; rfl
  · have a := above_word hs
    have hb := F32.bits32_lt q
    rcases hq with ⟨fq, h1, h2⟩ | rfl
    · obtain ⟨b1, -, -, b2, b3⟩ := words fq
      have b2 : ¬ _ := fun h => absurd (b2.2 h) (not_lt.2 h1.le)
      have h4 : ¬ _ := fun h => h1.ne (b3.2 h)
      rw [cold s q (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
        ite_eq_left b1, ite_eq_right (fun h => h2 ((isInt_val_iff fq h1.ne _ (mag_of hb)).1 h))]
      exact qnan_nan
    · rw [cold _ _ (by rw [inf_word.2]; omega), inf_word.2, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact qnan_nan
  · have a := above_word hs
    rw [cold _ _ (by rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_left rfl]
    exact zero_val32
  · obtain ⟨b1, b4, b5, b2, b3⟩ := words hq
    have b2 := b2.1 h0
    have b4 : ¬ _ := fun h => h1.ne (b4.2 h)
    have b5 : ¬ _ := fun h => absurd (b5.2 h) (not_lt.2 h1.le)
    rw [cold _ _ (by rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right b4, ite_eq_left (by omega)]
    rfl
  · obtain ⟨b1, b4, -, b2, b3⟩ := words hq
    have b4 := b4.1 h1
    rw [cold _ _ (by rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left b4]
    exact one_val32
  · obtain ⟨b1, -, b5, b2, b3⟩ := words hq
    have b5 := b5.1 h1
    rw [cold _ _ (by rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact zero_val32
  · have hs := F32.bits32_lt s
    have hb := F32.bits32_lt q
    rcases h with h | h
    · have := nan_word h
      rw [cold s q (by omega), ite_eq_right (by omega)]
      exact qnan_nan
    · have := nan_word h
      rw [cold s q (by omega)]
      split_ifs <;> first | exact qnan_nan | omega

end Mathri.Special.Zeta.F32
