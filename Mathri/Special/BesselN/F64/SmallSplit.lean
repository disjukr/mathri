/-
`x = t·2^e` with `t` in `[1, 2)`, by the word of `x` or of `2^600·x` (`split_ok`), and the exponents that `powB` makes of `n·e`.
-/
module

public import Mathri.Special.BesselN.F64.KLEval
public import Mathri.F64.Ops
import Mathri.Special.BesselN.F64.SmallScale
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Cbrt.Dec
import Mathri.Special.F64.RootScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)
open Mathri.Special.Expint.F64 (bw)

set_option exponentiation.threshold 3000

/-- Below `2^-1000`. -/
def subV (x : Binary64) : Bool := decide (x < word 0x0170000000000000)

/-- The word of `x`, or of `2^600·x`. -/
def uV (x : Binary64) : BitVec 64 := bw (x * if subV x = true then word 0x6570000000000000 else word 0x3ff0000000000000)

def eV (x : Binary64) : BitVec 64 := uV x >>> 52 - if subV x = true then 1623#64 else 1023#64

def tmV (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (uV x &&& 0xfffffffffffff#64 ||| 0x3ff0000000000000#64).toNat

/-- `n·e + 2^20`. -/
def neV (x : Binary64) (n : BitVec 32) : BitVec 64 := eV x * n.setWidth 64 + 0x100000#64

/-- The split of a normal number. -/
private theorem split_norm {y : Binary64} (fy : Fin64 y) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y) : ∃ E : ℕ, 1 ≤ E ∧ E ≤ 2046 ∧ bw y >>> 52 = BitVec.ofNat 64 E ∧
    ∃ t : Binary64, ExecFloat.Binary.ofNatBits (bw y &&& 0xfffffffffffff#64 ||| 0x3ff0000000000000#64).toNat = t ∧ Fin64 t ∧ 1 ≤ val t ∧ val t < 2 ∧ val y = val t * 2 ^ ((E : ℤ) - 1023) := by
  obtain ⟨h1, h2, h3⟩ := pos_word fy h
  have hf := fy
  unfold Fin64 at hf
  rw [fin_iff_word64] at hf
  have e : bw y = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) := rfl
  rw [e]
  generalize ExecFloat.Binary.toNatBits y = w at *
  have w64 : w < 2 ^ 64 := by omega
  obtain ⟨f, v⟩ := Cbrt.cbSig_spec w64
  have r : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have r' : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) < 2 * 2 ^ 52 := by exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 < 2 * 2 ^ 52)
  have r'' : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ 52 ≤ 2 ^ 52 + w % 2 ^ 52)
  refine ⟨w / 2 ^ 52, by omega, by omega, ?_, _, rfl, f, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w64, Nat.mod_eq_of_lt (by omega)]
  · exact (le_of_eq_of_le (div_self (by positivity)).symm (div_le_div_of_nonneg_right r'' (by positivity))).trans v.ge
  · refine v.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]; exact r'
  · refine h3.trans ?_
    refine Eq.trans ?_ (congrArg (· * (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1023)) v.symm)
    rw [wordAbs, show (((w / 2 ^ 52 : ℕ) : ℤ) - 1023) = 52 + (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) by ring, zpow_add₀ two_ne_zero, ← mul_assoc]
    congr 1
    rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; field_simp

/-- The exponent as a word. -/
private theorem ne_word {E c n : ℕ} (h1 : E ≤ 2046) (h2 : c ≤ 1623) (hn : n ≤ 15) (h3 : (n : ℤ) * ((E : ℤ) - c) ≤ 100) :
    (((BitVec.ofNat 64 E - BitVec.ofNat 64 c) * (BitVec.ofNat 32 n).setWidth 64 + 0x100000#64).toNat : ℤ) = n * ((E : ℤ) - c) + 2 ^ 20 := by
  have a : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofInt 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega
  have b : BitVec.ofNat 64 E - BitVec.ofNat 64 c = BitVec.ofInt 64 ((E : ℤ) - c) := by
    rw [show (E : ℤ) - c = E + -(c : ℤ) by ring, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  have d : (0x100000#64) = BitVec.ofInt 64 (2 ^ 20) := by decide
  rw [a, b, d, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, BitVec.toNat_ofInt, mul_comm ((E : ℤ) - c)]
  have l : (-24345 : ℤ) ≤ (n : ℤ) * ((E : ℤ) - c) := by
    have h4 : (-1623 : ℤ) ≤ (E : ℤ) - c := by omega
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℤ) n)
    omega
  generalize (n : ℤ) * ((E : ℤ) - c) = q at *
  rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega), Int.toNat_of_nonneg (by omega)]

/-- **The split.** -/
theorem split_ok {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 32) : ∃ e : ℤ, -1074 ≤ e ∧ e ≤ 4 ∧ Fin64 (tmV x) ∧ 1 ≤ val (tmV x) ∧ val (tmV x) < 2 ∧
    val x = val (tmV x) * 2 ^ e ∧ ∀ n ≤ 15, ((neV x (BitVec.ofNat 32 n)).toNat : ℤ) = n * e + 2 ^ 20 := by
  have k := of_decodes (w := 0x0170000000000000) (q := 1 / 2 ^ 1000) (by decide +kernel)
  have k6 := of_decodes (w := 0x6570000000000000) (q := 2 ^ 600) (by decide +kernel)
  have k3 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have v0 : val (word 0x0170000000000000) = 1 / 2 ^ 1000 := by have := k.2; push_cast at this; exact this
  have v6 : val (word 0x6570000000000000) = 2 ^ (600 : ℤ) := by have := k6.2; push_cast at this; exact this.trans (by norm_cast)
  have v3 : val (word 0x3ff0000000000000) = 1 := by have := k3.2; push_cast at this; exact this
  have mn : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x := by
    obtain ⟨m, e, hm, -, he⟩ := onGrid_val fx
    have pe : (0 : ℝ) < 2 ^ e := by positivity
    have m0 : (0 : ℝ) < m := by rw [hm] at h0; exact pos_of_mul_pos_left h0 pe.le
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (Int.cast_pos.1 m0 : 0 < m)
    rw [hm]
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left pe.le m1)
  -- a power from the bounds
  have pe : ∀ {t : ℝ} {e : ℤ}, 1 ≤ t → t < 2 → val x = t * 2 ^ e → -1074 ≤ e ∧ e ≤ 4 := fun {t e} t1 t2 h => by
    have p : (0 : ℝ) < 2 ^ e := by positivity
    have a : (2 : ℝ) ^ e < 2 ^ (5 : ℤ) := by
      refine lt_of_le_of_lt (le_mul_of_one_le_left p.le t1) ?_
      rw [← h]; exact h1.trans_eq (by norm_num)
    have b : (2 : ℝ) ^ (-1074 : ℤ) < 2 ^ (e + 1) := by
      refine lt_of_le_of_lt mn ?_
      rw [h, zpow_add_one₀ two_ne_zero, mul_comm (2 ^ e)]; exact mul_lt_mul_of_pos_right t2 p
    have a' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 a
    have b' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 b
    omega
  have ne : ∀ {n : ℕ} {e : ℤ}, n ≤ 15 → e ≤ 4 → (n : ℤ) * e ≤ 100 := fun {n e} hn he => by
    have := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℤ) n)
    refine this.trans ?_
    omega
  by_cases s : x < word 0x0170000000000000
  · have s' : subV x = true := by unfold subV; exact decide_eq_true s
    have xs := (lt_iff fx k.1).1 s
    rw [show val (ExecFloat.Binary.ofNatBits 0x0170000000000000) = _ from v0] at xs
    obtain ⟨fy, vy⟩ := RootFaithful.scale_exact fx k6.1 v6 (RootFaithful.onGrid_scale_up (onGrid_val fx) (by norm_num)) (by
      rw [abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_right xs.le (by positivity)).trans ?_
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨E, E1, E2, he, t, ht, ft, t1, t2, vt⟩ := split_norm fy (by
      rw [vy]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right mn (by positivity))
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have eu : uV x = bw (x * ExecFloat.Binary.ofNatBits 0x6570000000000000) := by unfold uV; rw [ite_eq_left s']
    have et : tmV x = t := by unfold tmV; rw [eu]; exact ht
    have ee : eV x = BitVec.ofNat 64 E - BitVec.ofNat 64 1623 := by unfold eV; rw [ite_eq_left s', eu, he]
    have hx : val x = val t * 2 ^ ((E : ℤ) - (1623 : ℕ)) := by
      refine mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (600 : ℤ) ≠ 0) ?_
      rw [← vy, vt, mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; push_cast; ring
    obtain ⟨e1, e2⟩ := pe t1 t2 hx
    rw [et]
    exact ⟨_, e1, e2, ft, t1, t2, hx, fun n hn => by unfold neV; rw [ee]; exact ne_word E2 le_rfl hn (ne hn e2)⟩
  · have s' : ¬ subV x = true := by unfold subV; simpa using s
    have xs := not_lt.1 (fun h => s ((lt_iff fx k.1).2 h))
    rw [show val (ExecFloat.Binary.ofNatBits 0x0170000000000000) = _ from v0] at xs
    obtain ⟨fy, vy⟩ := RootFaithful.scale_exact (m := 0) fx k3.1 (v3.trans (by norm_num)) (by rw [zpow_zero, mul_one]; exact onGrid_val fx) (by
      rw [zpow_zero, mul_one, abs_of_pos h0]; exact h1.le.trans (by norm_num))
    rw [zpow_zero, mul_one] at vy
    obtain ⟨E, E1, E2, he, t, ht, ft, t1, t2, vt⟩ := split_norm fy (by
      rw [vy]
      refine le_trans ?_ xs
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have eu : uV x = bw (x * ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by unfold uV; rw [ite_eq_right s']
    have et : tmV x = t := by unfold tmV; rw [eu]; exact ht
    have ee : eV x = BitVec.ofNat 64 E - BitVec.ofNat 64 1023 := by unfold eV; rw [ite_eq_right s', eu, he]
    have hx : val x = val t * 2 ^ ((E : ℤ) - (1023 : ℕ)) := by rw [← vy, vt]; norm_cast
    obtain ⟨e1, e2⟩ := pe t1 t2 hx
    rw [et]
    exact ⟨_, e1, e2, ft, t1, t2, hx, fun n hn => by unfold neV; rw [ee]; exact ne_word E2 (by norm_num) hn (ne hn e2)⟩

end Mathri.Special.BesselN.F64
