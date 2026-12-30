/-
The promise of `powB` (`powJ_spec`, `powY_spec`): the words of the scalings of `Mathri.Special.BesselN.F64.SmallEval` hold what
`powJ_ok` and `powY_ok` ask of them.
-/
module

public import Mathri.Special.BesselN.F64.SmallEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.BesselN Mathri.Special.BesselJ FloatLib.Floats
open Mathri.IR.SL (word)

private theorem kd_ok {N : BitVec 64} {E : ℤ} (h : (N.toNat : ℤ) = E + 2 ^ 20) (h1 : -16110 ≤ E) (h2 : E ≤ 60) : ((kdV N).toNat : ℤ) = max (E + 2000) 0 := by
  have c : (0xff830#64).toNat = 1046576 := rfl
  unfold kdV
  rw [c]
  by_cases d : N.toNat < 1046576
  · rw [ite_eq_left (decide_eq_true d), BitVec.sub_self, show (0#64).toNat = 0 from rfl]; omega
  · rw [ite_eq_right (by simpa using d), BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c]; omega), c]; omega

private theorem ku_ok {N : BitVec 64} {E : ℤ} (h : (N.toNat : ℤ) = E + 2 ^ 20) (h1 : -16110 ≤ E) (h2 : E ≤ 60) : ((kuV N).toNat : ℤ) = min (-E + 2000) 4000 := by
  have c : (0x1007d0#64).toNat = 1050576 := rfl
  have c' : (4000#64).toNat = 4000 := rfl
  have s : (0x1007d0#64 - N).toNat = 1050576 - N.toNat := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c]; omega), c]
  unfold kuV capV
  rw [s, c']
  by_cases d : 4000 < 1050576 - N.toNat
  · rw [ite_eq_left (decide_eq_true d), c']; omega
  · rw [ite_eq_right (by simpa using d), s]; omega

private theorem e3_ok {N : BitVec 64} {E : ℤ} (h : (N.toNat : ℤ) = E + 2 ^ 20) (h1 : -16110 ≤ E) (h2 : E ≤ 60) :
    Fin64 (pV2 (e3V N)) ∧ val (pV2 (e3V N)) = 2 ^ (max (2 * E) (-1000)) := by
  have c : (0x1ffc18#64).toNat = 2096152 := rfl
  have c' : (0x1ffc01#64).toNat = 2096129 := rfl
  have s : (N <<< 1).toNat = 2 * N.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨M, m1, m2, hM, hv⟩ : ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2046 ∧ (M : ℤ) - 1023 = max (2 * E) (-1000) ∧ (e3V N).toNat = M := by
    unfold e3V
    rw [s, c]
    by_cases d : 2 * N.toNat < 2096152
    · rw [ite_eq_left (decide_eq_true d)]
      exact ⟨23, by omega, by omega, by omega, rfl⟩
    · rw [ite_eq_right (by simpa using d), BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c', s]; omega), c', s]
      exact ⟨_, by omega, by omega, by omega, rfl⟩
  have w : (e3V N <<< 52).toNat = M * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, hv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold pV2
  rw [w, ← hM]
  exact word_pow2 m1 m2

/-- `x^n = t^n·2^(n·e)` and the bounds of the exponent. -/
private theorem split_pow {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 55 / 2) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) :
    ∃ E : ℤ, Fin64 (tmV x) ∧ 1 ≤ val (tmV x) ∧ val (tmV x) < 2 ∧ -16110 ≤ E ∧ E ≤ 60 ∧ val x ^ n = val (tmV x) ^ n * 2 ^ E ∧ val (tmV x) ^ n ≤ 2 ^ 16 ∧
      (1 / 2 ^ 30 ≤ val x → -1000 ≤ 2 * E) ∧ (E < 0 → val x ≤ 1) ∧ ((neV x (BitVec.ofNat 32 n)).toNat : ℤ) = E + 2 ^ 20 := by
  obtain ⟨e, e0, e1, ft, t1, t2, hx, hN⟩ := split_ok fx h0 (by linarith only [h1])
  have n2 : (2 : ℤ) ≤ n := by exact_mod_cast h2
  have n15 : (n : ℤ) ≤ 15 := by exact_mod_cast h15
  have p : (0 : ℝ) < 2 ^ e := by positivity
  have hb : val x < 2 ^ e * 2 := by rw [hx, mul_comm]; exact mul_lt_mul_of_pos_left t2 p
  refine ⟨n * e, ft, t1, t2, by nlinarith only [e0, e1, n2, n15], by nlinarith only [e0, e1, n2, n15], ?_, ?_, fun h => ?_, fun h => ?_, hN n h15⟩
  · rw [hx, mul_pow, ← zpow_natCast ((2 : ℝ) ^ e) n, ← zpow_mul, mul_comm e]
  · calc val (tmV x) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith only [t1]) t2.le n
      _ ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
  · have a : (2 : ℝ) ^ (-30 : ℤ) < 2 ^ (e + 1) := by
      rw [zpow_add₀ two_ne_zero, zpow_one]
      have : (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 := by norm_num
      rw [this]
      exact h.trans_lt hb
    have b := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 a
    nlinarith only [b, n2, n15]
  · have a : e ≤ -1 := by
      by_contra c
      have : 0 ≤ (n : ℤ) * e := mul_nonneg (by omega) (by omega)
      omega
    have b : (2 : ℝ) ^ e ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) a
    have b' : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [b'] at b
    generalize (2 : ℝ) ^ e = q at b hb
    linarith only [b, hb]

theorem powJ_spec (b : Bool) (W : L64Words) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 55 / 2)
    (hx : val x ^ 2 * val (word (smJ n 21)) ≤ 2) :
    F64.CondClose ((powB b false W).evalP F64.rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil))) (jR n (val x)) |val x * deriv (jR n) (val x)| 0 := by
  obtain ⟨E, ft, t1, t2, e0, e1, hn, hX, _, _, hN⟩ := split_pow fx h0 h1 h2 h15
  rw [powJ_eval b W h15 h2 x]
  exact powJ_ok b h2 h15 fx h0 (by linarith only [h1]) hx (ptV_ok b h15 ft t1 t2.le) hX (by omega) hn (kd_ok hN e0 e1)

theorem powY_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 55 / 2)
    (hx : val x ^ 2 * val (word (smJ n 21)) ≤ 2) (hy : val x ^ 2 * val (word (smJ n 23)) ≤ 1) :
    F64.CondClose ((powB b true W).evalP F64.rw32 (.cons x (.cons (t := .u32) (BitVec.ofNat 32 n) .nil))) (yR n (val x)) |val x * deriv (yR n) (val x)| 0 := by
  obtain ⟨E, ft, t1, t2, e0, e1, hn, hX, hs, hs', hN⟩ := split_pow fx h0 h1 h2 h15
  obtain ⟨fp, vp⟩ := e3_ok hN e0 e1
  rw [powY_eval b W h15 h2 x]
  exact powY_ok b hI h2 h15 fx h0 (by linarith only [h1]) hx hy (ptV_ok b h15 ft t1 t2.le) hX (by omega) hn hs hs' (ku_ok hN e0 e1) fp vp

end Mathri.Special.BesselN.F64
