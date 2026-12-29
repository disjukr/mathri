/-
**The binary64 Hurwitz zeta function is within one ulp on its whole domain**, with FMA and without
(`fn_spec`).
-/
module

public import Mathri.Special.Zeta.F64.Fn
public import Mathri.Special.Zeta.Spec64
import Mathri.Special.Zeta.F64.Cold
import Mathri.Special.Zeta.F64.Far
import Mathri.Pow.F64.Word
import Mathri.Pow.F64.Shell
import Mathri.F64.Class
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.F64.TwoSum
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 3000

private theorem sub_nat {b c : ℕ} (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 b - BitVec.ofNat 64 c).toNat = (b + (2 ^ 64 - c)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, add_comm]

private theorem nat_of {b : ℕ} (hb : b < 2 ^ 64) : (BitVec.ofNat 64 b).toNat = b := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

private theorem mag_of {b : ℕ} (hb : b < 2 ^ 64) : (BitVec.ofNat 64 b &&& 0x7fffffffffffffff#64).toNat = b % 2 ^ 63 := by
  rw [BitVec.toNat_and, nat_of hb, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem eq_of {b c : ℕ} (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) : BitVec.ofNat 64 b = BitVec.ofNat 64 c ↔ b = c := by
  rw [← BitVec.toNat_inj, nat_of hb, nat_of hc]

private abbrev wf (n : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits n

/-- `coldF` on the words as numbers. -/
private theorem cold_nat (b : Bool) {u v : ℕ} (s : Binary64) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    coldF b (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) s =
      if 0x3ff0000000000000 ≤ u ∧ u ≤ 0x7ff0000000000000 then
        if u = 0x3ff0000000000000 then if 0x7ff0000000000000 < v % 2 ^ 63 then wf 0x7ff8000000000000 else wf 0x7ff0000000000000
        else if 1 ≤ v ∧ v ≤ 0x7ff0000000000000 then
          if v = 0x7ff0000000000000 then wf 0
          else if u = 0x7ff0000000000000 then
            if v = 0x3ff0000000000000 then wf 0x3ff0000000000000
            else if v < 0x3ff0000000000000 then wf 0x7ff0000000000000 else wf 0
          else powF b (BitVec.ofNat 64 v) s
        else if v % 2 ^ 63 = 0 then wf 0x7ff0000000000000
        else if v % 2 ^ 63 < 0x7ff0000000000000 then
          if yIntD (BitVec.ofNat 64 v &&& 0x7fffffffffffffff#64) then wf 0x7ff0000000000000 else wf 0x7ff8000000000000
        else wf 0x7ff8000000000000
      else wf 0x7ff8000000000000 := by
  have c1 : (BitVec.ofNat 64 u - 0x3ff0000000000000#64).toNat < (0x4000000000000001#64).toNat ↔
      0x3ff0000000000000 ≤ u ∧ u ≤ 0x7ff0000000000000 := by
    rw [sub_nat hu (by norm_num)]; change _ < 0x4000000000000001 ↔ _; omega
  have c2 : BitVec.ofNat 64 u = 0x3ff0000000000000#64 ↔ u = 0x3ff0000000000000 := eq_of hu (by norm_num)
  have c2' : BitVec.ofNat 64 u = 0x7ff0000000000000#64 ↔ u = 0x7ff0000000000000 := eq_of hu (by norm_num)
  have c3 : (0x7ff0000000000000#64).toNat < (BitVec.ofNat 64 v &&& 0x7fffffffffffffff#64).toNat ↔
      0x7ff0000000000000 < v % 2 ^ 63 := by
    rw [mag_of hv]; rfl
  have c4 : (BitVec.ofNat 64 v - 1#64).toNat < (0x7ff0000000000000#64).toNat ↔ 1 ≤ v ∧ v ≤ 0x7ff0000000000000 := by
    rw [sub_nat hv (by norm_num)]; change _ < 0x7ff0000000000000 ↔ _; omega
  have c5 : BitVec.ofNat 64 v = 0x7ff0000000000000#64 ↔ v = 0x7ff0000000000000 := eq_of hv (by norm_num)
  have c6 : BitVec.ofNat 64 v = 0x3ff0000000000000#64 ↔ v = 0x3ff0000000000000 := eq_of hv (by norm_num)
  have c7 : (BitVec.ofNat 64 v).toNat < (0x3ff0000000000000#64).toNat ↔ v < 0x3ff0000000000000 := by rw [nat_of hv]; rfl
  have c8 : BitVec.ofNat 64 v &&& 0x7fffffffffffffff#64 = 0#64 ↔ v % 2 ^ 63 = 0 := by rw [← BitVec.toNat_inj, mag_of hv]; rfl
  have c9 : (BitVec.ofNat 64 v &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat ↔
      v % 2 ^ 63 < 0x7ff0000000000000 := by
    rw [mag_of hv]; rfl
  unfold coldF
  simp only [c1, c2, c2', c3, c4, c5, c6, c7, c8, c9, yNotIntD_eq]
  by_cases h : yIntD (BitVec.ofNat 64 v &&& 0x7fffffffffffffff#64) = true
  · simp only [h, ite_true, Bool.false_eq_true, ite_false]; rfl
  · simp only [h]; rfl

/-- The gate of the main path. -/
private def Warm (u v : ℕ) : Prop :=
  (0x3ff0000000000000 < u ∧ u < 0x40a0000000000000) ∧ (0x10000000000000 ≤ v ∧ v < 0x7ff0000000000000)

private theorem zeta_warm (b : Bool) (s q : Binary64) (h : Warm (ExecFloat.Binary.toNatBits s) (ExecFloat.Binary.toNatBits q)) :
    zetaF b s q = if (if q < d64 w14 then true else decide (q * d64 w38 < s)) then nearF b s q else farF b s q := by
  have hu := toNatBits_lt64 s
  have hv := toNatBits_lt64 q
  unfold Warm at h
  have c1 : (word64 s - 0x3ff0000000000001#64).toNat < (0xafffffffffffff#64).toNat := by
    change (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) - 0x3ff0000000000001#64).toNat < _
    rw [sub_nat hu (by norm_num)]; change _ < 0xafffffffffffff; omega
  have c2 : (word64 q - 0x10000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    change (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) - 0x10000000000000#64).toNat < _
    rw [sub_nat hv (by norm_num)]; change _ < 0x7fe0000000000000; omega
  unfold zetaF
  rw [ite_eq_left (by rw [ite_eq_left c1]; exact decide_eq_true c2)]

private theorem zeta_cold (b : Bool) (s q : Binary64) (h : ¬ Warm (ExecFloat.Binary.toNatBits s) (ExecFloat.Binary.toNatBits q)) :
    zetaF b s q = coldF b (word64 s) (word64 q) s := by
  have hu := toNatBits_lt64 s
  have hv := toNatBits_lt64 q
  unfold Warm at h
  unfold zetaF
  refine ite_eq_right fun g => h ?_
  have e1 : word64 s = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) := rfl
  have e2 : word64 q = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) := rfl
  by_cases c1 : (word64 s - 0x3ff0000000000001#64).toNat < (0xafffffffffffff#64).toNat
  · rw [ite_eq_left c1] at g
    have c2 := of_decide_eq_true g
    rw [e1, sub_nat hu (by norm_num)] at c1
    rw [e2, sub_nat hv (by norm_num)] at c2
    change _ < 0xafffffffffffff at c1
    change _ < 0x7fe0000000000000 at c2
    omega
  · rw [ite_eq_right c1] at g; exact absurd g (by decide)

/-- A word's bound as a bound of the value. -/
private theorem le_of_word {x : Binary64} (hx : Fin64 x) (x0 : 0 < val x) {c : ℕ} (hc : 2 ^ 52 ≤ c) :
    (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → wordAbs c ≤ val x) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → val x ≤ wordAbs c) := by
  obtain ⟨h1, h2, h3⟩ := word_cmp hx hc
  rw [abs_of_pos x0] at h1 h2 h3
  refine ⟨fun h => ?_, fun h => (h1 h).le⟩
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact (h3 h).le
  · exact (h2 h.symm).ge

private theorem wa1 : wordAbs 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num
private theorem wa2 : wordAbs 0x40a0000000000000 = 2048 := by unfold wordAbs; norm_num
private theorem wa3 : wordAbs 0x10000000000000 = 2 ^ (-1022 : ℤ) := by
  have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (52 : ℤ) * 2 ^ (-1074 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  rw [e]; unfold wordAbs; norm_num

/-- The word of a finite `x` against 1 and 0. -/
private theorem words {x : Binary64} (hx : F64.Fin64 x) :
    let b := ExecFloat.Binary.toNatBits x
    b % 2 ^ 63 < 0x7ff0000000000000 ∧ (F64.val x = 1 ↔ b = 0x3ff0000000000000) ∧ (1 < F64.val x ↔ 0x3ff0000000000000 < b ∧ b < 2 ^ 63) ∧
      (0 < F64.val x ↔ 0 < b ∧ b < 2 ^ 63) ∧ (F64.val x = 0 ↔ b % 2 ^ 63 = 0) := by
  intro b
  have hb : b < 2 ^ 64 := F64.toNatBits_lt64 x
  have hf : b % 2 ^ 63 < 0x7ff0000000000000 := F64.word_fin hx
  obtain ⟨s1, s2, s3, s4⟩ := F64.val_word_sign x hx
  have c3 := F64.word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
  rw [show F64.wordAbs 0x3ff0000000000000 = 1 by norm_num [F64.wordAbs]] at c3
  change (b % 2 ^ 63 < _ → _) ∧ (b % 2 ^ 63 = _ → _) ∧ (_ < b % 2 ^ 63 → _) at c3
  change b < 2 ^ 63 → _ at s1
  change 2 ^ 63 ≤ b → _ at s2
  change b % 2 ^ 63 ≠ 0 → _ at s3
  change b % 2 ^ 63 = 0 → _ at s4
  clear_value b
  generalize F64.val x = X at *
  have hz : X = 0 ↔ b % 2 ^ 63 = 0 := ⟨fun h => by by_contra h2; exact s3 h2 h, s4⟩
  refine ⟨hf, ?_⟩
  rcases lt_or_ge b (2 ^ 63) with h | h
  · have X0 := s1 h
    have e : b % 2 ^ 63 = b := Nat.mod_eq_of_lt h
    rw [abs_of_nonneg X0, e] at c3
    refine ⟨⟨fun h1 => ?_, c3.2.1⟩, ⟨fun h1 => ⟨?_, h⟩, fun h1 => c3.2.2 h1.1⟩, ⟨fun h1 => ⟨?_, h⟩, fun h1 => ?_⟩, hz⟩
    · rcases lt_trichotomy b 0x3ff0000000000000 with h3 | h3 | h3
      · exact absurd h1 (c3.1 h3).ne
      · exact h3
      · exact absurd h1 (c3.2.2 h3).ne'
    · by_contra h2
      rcases (by omega : b < 0x3ff0000000000000 ∨ b = 0x3ff0000000000000) with h3 | h3
      · linarith only [c3.1 h3, h1]
      · linarith only [c3.2.1 h3, h1]
    · by_contra h2
      exact h1.ne' (hz.2 (by omega))
    · exact lt_of_le_of_ne X0 (Ne.symm (s3 (by omega)))
  · have X0 := s2 h
    refine ⟨⟨fun h1 => by linarith only [h1, X0], fun h1 => by omega⟩, ⟨fun h1 => by linarith only [h1, X0], fun h1 => by omega⟩,
      ⟨fun h1 => by linarith only [h1, X0], fun h1 => by omega⟩, hz⟩

private theorem inf_word : ExecFloat.Binary.toNatBits F64.inf64 = 0x7ff0000000000000 ∧
    ExecFloat.Binary.toNatBits F64.ninf64 = 0xfff0000000000000 := by decide +kernel

private theorem nan_word {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra h
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 ∨
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000) with h | h
  · exact F64.nan_not_fin hx (F64.fin_of_magword h)
  · rw [(F64.inf_of_magword h).2] at hx; exact absurd hx (by decide)

private theorem one_val64 : F64.Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) ∧
    F64.val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem zero_val64 : F64.Fin64 (ExecFloat.Binary.ofNatBits 0) ∧ F64.val (ExecFloat.Binary.ofNatBits 0) = 0 := by
  have := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at this; exact this

private theorem qnan_nan : ExecFloat.Binary.isNaN (wf 0x7ff8000000000000) = true := by decide +kernel

private theorem above_word {s : Binary64} (h : Above64 s) :
    0x3ff0000000000000 < ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s ≤ 0x7ff0000000000000 := by
  rcases h with ⟨fs, h⟩ | rfl
  · obtain ⟨h1, -, h2, -, -⟩ := words fs
    have := h2.1 h
    omega
  · rw [inf_word.1]; omega

/-- The slow path is `q^-s`. -/
private theorem cold_pow (b : Bool) {s q : Binary64} (hu : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits s ∧
    ExecFloat.Binary.toNatBits s < 0x7ff0000000000000) (hv : 1 ≤ ExecFloat.Binary.toNatBits q ∧
    ExecFloat.Binary.toNatBits q < 0x7ff0000000000000) : coldF b (word64 s) (word64 q) s = powF b (word64 q) s := by
  refine (cold_nat b s (toNatBits_lt64 s) (toNatBits_lt64 q)).trans ?_
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The whole domain. -/
private theorem dom_ok (b : Bool) {s q : Binary64} (fs : Fin64 s) (fq : Fin64 q) (s1 : 1 < val s) (q0 : 0 < val q) :
    Close64 (zetaF b s q) (hz (val s) (val q)) 0 := by
  obtain ⟨a1, -, a2, -, -⟩ := words fs
  obtain ⟨b1, -, -, b2, -⟩ := words fq
  have a2 := a2.1 s1
  have b2 := b2.1 q0
  have sp : 0 < val s := by linarith only [s1]
  have e : coldF b (word64 s) (word64 q) s = powF b (word64 q) s := cold_pow b (by omega) (by omega)
  have S1 := (le_of_word fs sp (c := 0x3ff0000000000001) (by norm_num)).1 (by omega)
  rw [wa1] at S1
  by_cases h : Warm (ExecFloat.Binary.toNatBits s) (ExecFloat.Binary.toNatBits q)
  · rw [zeta_warm b s q h]
    unfold Warm at h
    have S2 := (le_of_word fs sp (c := 0x40a0000000000000) (by norm_num)).2 (by omega)
    have Q0 := (le_of_word fq q0 (c := 0x10000000000000) (by norm_num)).1 (by omega)
    rw [wa2] at S2
    rw [wa3] at Q0
    have c14 := of_decodes (w := w14) (q := 14) (by decide +kernel)
    have c38 := of_decodes (w := w38) (q := 3 / 8) (by decide +kernel)
    have v14 : val (d64 w14) = 14 := by rw [show val (d64 w14) = ((14 : ℚ) : ℝ) from c14.2]; norm_num
    have v38 : val (d64 w38) = 3 / 8 := by rw [show val (d64 w38) = ((3 / 8 : ℚ) : ℝ) from c38.2]; norm_num
    -- the product `3/8 q`
    have m1 : |val q * val (d64 w38)| ≤ 2 ^ (1023 : ℤ) := by
      have m := abs_val_le_max fq
      have n := max_lt_two_1024
      have e : (2 : ℝ) ^ (1023 : ℤ) = 1 / 2 * 2 ^ 1024 := by norm_num
      rw [abs_mul, v38, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8), e]
      linarith only [m, n, abs_nonneg (val q)]
    have fm := mul_fin fq c38.1 m1
    have em := rerr (val q * val (d64 w38))
    rw [← mul_val fm, v38, abs_of_pos (show 0 < val q * (3 / 8) by positivity)] at em
    obtain ⟨m2, m3⟩ := abs_le.1 em
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 30 := by
      rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have near : Dom s q → Close64 (nearF b s q) (hz (val s) (val q)) 0 := fun D => by
      unfold nearF
      dsimp only
      rcases near_split b D with ⟨g, z⟩ | ⟨g, z⟩
      · rw [ite_eq_left g, e]; exact pow_cold b fs fq s1 q0 (.inl z)
      · rw [ite_eq_right g]; exact z
    by_cases g : q < d64 w14
    · rw [ite_eq_left g, ite_eq_left rfl]
      rw [lt_iff fq c14.1, v14] at g
      exact near ⟨fs, fq, S1, S2, Q0, by linarith only [g], by linarith only [g, s1]⟩
    · rw [ite_eq_right g]
      rw [lt_iff fq c14.1, v14, not_lt] at g
      by_cases k : q * d64 w38 < s
      · rw [ite_eq_left (decide_eq_true k)]
        rw [lt_iff fm fs] at k
        exact near ⟨fs, fq, S1, S2, Q0, by linarith only [k, m2, t, S2], by linarith only [k, m2, t, s1]⟩
      · rw [ite_eq_right (fun h => k (of_decide_eq_true h))]
        rw [lt_iff fm fs, not_lt] at k
        exact far b fs fq S1 S2 g (by linarith only [k, m3, t, g])
  · rw [zeta_cold b s q h, e]
    unfold Warm at h
    refine pow_cold b fs fq s1 q0 ?_
    by_cases g : ExecFloat.Binary.toNatBits s < 0x40a0000000000000
    · left
      have Q1 := (le_of_word fq q0 (c := 0x10000000000000) (by norm_num)).2 (by omega)
      rw [wa3] at Q1
      have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-800 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have p2 : (2 : ℝ) ^ (-800 : ℤ) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-800 : ℤ) ≤ 0 by norm_num)
      have q1 : val q ≤ 1 := by linarith only [Q1, p1, p2]
      refine cold_small S1 q0 q1 ?_
      have r := Real.rpow_le_rpow_of_exponent_ge q0 q1 (by linarith only [s1] : -val s ≤ -1)
      rw [Real.rpow_neg_one] at r
      refine le_trans ?_ r
      have i := inv_anti₀ q0 (Q1.trans p1)
      refine le_trans (le_of_eq ?_) i
      rw [zpow_neg, inv_inv]; norm_cast
    · have S2 := (le_of_word fs sp (c := 0x40a0000000000000) (by norm_num)).1 (by omega)
      rw [wa2] at S2
      exact cold_big S2 q0

/-- **`zeta` within one ulp.** -/
theorem fn_spec (b : Bool) (name : String) : ZetaSpec64 (fn b name).run 0 := by
  have run : ∀ s q, (fn b name).run s q = zetaF b s q := fn_run b name
  have cold : ∀ s q : Binary64, ¬ Warm (ExecFloat.Binary.toNatBits s) (ExecFloat.Binary.toNatBits q) → (fn b name).run s q = _ :=
    fun s q h => (run s q).trans ((zeta_cold b s q h).trans (cold_nat b s (toNatBits_lt64 s) (toNatBits_lt64 q)))
  refine ⟨fun s q hs hq h1 h2 => ?_, fun s q hs h1 hq => ?_, fun s q hs => ?_, fun s q hs hq h1 h2 => ?_,
    fun s q hs hq => ?_, fun s hs => ?_, fun q hq h0 => ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩, fun s q h => ?_⟩
  · rw [run]; exact dom_ok b hs hq h1 h2
  · obtain ⟨-, a2, -⟩ := words hs
    have a2 := a2.1 h1
    have := F64.word_not_nan hq
    rw [cold s q (by unfold Warm; omega), ite_eq_left (by omega), ite_eq_left a2, ite_eq_right (by omega)]
    rfl
  · have : ¬ (0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s ≤ 0x7ff0000000000000) := by
      rcases hs with ⟨fs, h⟩ | rfl
      · obtain ⟨a1, a2, a3, -⟩ := words fs
        intro h5
        rcases (by omega : ExecFloat.Binary.toNatBits s = 0x3ff0000000000000 ∨
          (0x3ff0000000000000 < ExecFloat.Binary.toNatBits s ∧ ExecFloat.Binary.toNatBits s < 2 ^ 63)) with h6 | h6
        · linarith only [a2.2 h6, h]
        · linarith only [a3.2 h6, h]
      · rw [inf_word.2]; omega
    rw [cold s q (by unfold Warm; omega), ite_eq_right this]
    exact qnan_nan
  · have a := above_word hs
    obtain ⟨b1, -, -, b2, b3⟩ := words hq
    have b2 : ¬ _ := fun h => absurd (b2.2 h) (not_lt.2 h1)
    have hb := toNatBits_lt64 q
    rw [cold s q (by unfold Warm; omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h3 : F64.val q = 0
    · rw [ite_eq_left (b3.1 h3)]; rfl
    · have h4 : ¬ _ := fun h => h3 (b3.2 h)
      rw [ite_eq_right h4, ite_eq_left b1, ite_eq_left ((isInt_valD_iff hq h3 _ (mag_of hb)).2 h2)]; rfl
  · have a := above_word hs
    have hb := toNatBits_lt64 q
    rcases hq with ⟨fq, h1, h2⟩ | rfl
    · obtain ⟨b1, -, -, b2, b3⟩ := words fq
      have b2 : ¬ _ := fun h => absurd (b2.2 h) (not_lt.2 h1.le)
      have h4 : ¬ _ := fun h => h1.ne (b3.2 h)
      rw [cold s q (by unfold Warm; omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
        ite_eq_left b1, ite_eq_right (fun h => h2 ((isInt_valD_iff fq h1.ne _ (mag_of hb)).1 h))]
      exact qnan_nan
    · rw [cold _ _ (by unfold Warm; rw [inf_word.2]; omega), inf_word.2, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact qnan_nan
  · have a := above_word hs
    rw [cold _ _ (by unfold Warm; rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_left rfl]
    exact zero_val64
  · obtain ⟨b1, b4, b5, b2, b3⟩ := words hq
    have b2 := b2.1 h0
    have b4 : ¬ _ := fun h => h1.ne (b4.2 h)
    have b5 : ¬ _ := fun h => absurd (b5.2 h) (not_lt.2 h1.le)
    rw [cold _ _ (by unfold Warm; rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right b4, ite_eq_left (by omega)]
    rfl
  · obtain ⟨b1, b4, -, b2, b3⟩ := words hq
    have b4 := b4.1 h1
    rw [cold _ _ (by unfold Warm; rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left b4]
    exact one_val64
  · obtain ⟨b1, -, b5, b2, b3⟩ := words hq
    have b5 := b5.1 h1
    rw [cold _ _ (by unfold Warm; rw [inf_word.1]; omega), inf_word.1, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact zero_val64
  · have hs := toNatBits_lt64 s
    have hb := toNatBits_lt64 q
    rcases h with h | h
    · have := nan_word h
      rw [cold s q (by unfold Warm; omega), ite_eq_right (by omega)]
      exact qnan_nan
    · have := nan_word h
      rw [cold s q (by unfold Warm; omega)]
      split_ifs <;> first | omega | exact qnan_nan

end Mathri.Special.Zeta.F64
