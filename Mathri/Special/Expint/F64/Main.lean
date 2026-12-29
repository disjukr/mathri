/-
The main paths of the binary64 `expint` and `expint_e1` for large `|x|`: `E₁(a)` for `4 ≤ a ≤ 740` (`e1_far`) and `Ei(a)` for
`8 ≤ a ≤ 717` (`ei_far`), from the factor of `farP` and the exponential of `expTimesL`.
-/
module

public import Mathri.Special.Expint.F64.Cells
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem k64 (z : ℤ) {w : ℕ} {q : ℚ} (h : decodes w q = true) (hq : (q : ℝ) = 2 ^ z) : Fin64 (d64 w) ∧ val (d64 w) = 2 ^ z := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [show val (d64 w) = _ from v, hq]⟩

private theorem kKn : Fin64 (d64 wKn) ∧ val (d64 wKn) = 2 ^ (-64 : ℤ) :=
  k64 _ (q := 1 / 2 ^ 64) (by decide +kernel) (by push_cast; norm_num)

private theorem kCn : Fin64 (d64 wCn) ∧ val (d64 wCn) = 2 ^ (64 : ℤ) := k64 _ (q := 2 ^ 64) (by decide +kernel) (by push_cast; norm_num)

theorem kKp : Fin64 (d64 wKp) ∧ val (d64 wKp) = 2 ^ (16 : ℤ) := k64 _ (q := 2 ^ 16) (by decide +kernel) (by push_cast; norm_num)

private theorem kCp : Fin64 (d64 wCp) ∧ val (d64 wCp) = 2 ^ (15 : ℤ) := k64 _ (q := 2 ^ 15) (by decide +kernel) (by push_cast; norm_num)

private theorem kKnN : Fin64 (d64 wKnN) ∧ val (d64 wKnN) = ((-1 : ℤ) : ℝ) * 2 ^ (-64 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wKnN) (q := -(1 / 2 ^ 64)) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wKnN) = _ from v]; push_cast; norm_num⟩

theorem log2_bd : 6931 / 10000 < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := ⟨Mathri.Real.log2_gt, Mathri.Real.log2_lt⟩

/-- A pair within `21/2^59` of `Φ`. -/
def PairOK (P : Binary64 × Binary64) (Φ : ℝ) : Prop :=
  Fin64 P.1 ∧ Fin64 P.2 ∧ |val P.1 + val P.2 - Φ| ≤ 21 / 2 ^ 59 * Φ ∧ |val P.2| ≤ Φ / 2 ^ 8 * (7 / 8) ∧ 1 / 2 ^ 81 ≤ Φ ∧ Φ ≤ 2 ^ 21

/-- The factor for `E₁`. -/
private theorem p_n (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 4 ≤ val a) (h1 : val a ≤ 740) :
    PairOK (farP b Table.T wM6 144#32 (d64 wKn) (d64 wKnN) a) (2 ^ (-64 : ℤ) * phi (-1) (val a)) :=
  farP_spec b (.inr rfl) (n := 6) (j := 144) (w := wM6) (by norm_num) (by norm_num) (by decide +kernel) (by decide) (by decide) far_n
    (X := 17 / 64) (by norm_num) (by norm_num) (fun _ => hn_le) (m := -64) (by norm_num) (by norm_num) kKn.1 kKn.2 kKnN.1 kKnN.2 fa
    (by norm_num; exact h0) (h1.trans (by norm_num))

/-- The factor for `Ei`. -/
theorem p_p (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 740) :
    PairOK (farP b Table.T wM7 161#32 (d64 wKp) (d64 wKp) a) (2 ^ (16 : ℤ) * phi 1 (val a)) :=
  farP_spec b (.inl rfl) (n := 7) (j := 161) (w := wM7) (by norm_num) (by norm_num) (by decide +kernel) (by decide) (by decide) far_p
    (X := 33 / 256) (by norm_num) (by norm_num) (fun _ => hp_le) (m := 16) (by norm_num) (by norm_num) kKp.1 kKp.2 kKp.1
    (by rw [kKp.2]; push_cast; ring) fa (by norm_num; exact h0) (h1.trans (by norm_num))

private theorem slack {x Φ : ℝ} (h : x ≤ Φ / 2 ^ 8 * (7 / 8)) (h0 : 1 / 2 ^ 81 ≤ Φ) : x ≤ Φ / 2 ^ 8 := by
  norm_num at h h0 ⊢; linarith only [h, h0]

private theorem phi_n {a : ℝ} (h : 0 < a) : 2 ^ (-64 : ℤ) * phi (-1) a * Real.exp (-a) * 2 ^ (64 : ℤ) = ExpintE1.expintE1R a := by
  unfold phi
  have e := Real.exp_add a (-a)
  rw [add_neg_cancel, Real.exp_zero] at e
  rw [show ((-1 : ℤ) : ℝ) * a = -a by push_cast; ring, expintR_neg h, neg_neg]
  calc _ = ExpintE1.expintE1R a * (Real.exp a * Real.exp (-a)) := by push_cast; norm_num; ring
    _ = _ := by rw [← e, mul_one]

private theorem small {z : Binary64} {a : ℝ} (h0 : 4 ≤ a) (h : Close64 z (ExpintE1.expintE1R a) 0) :
    Fin64 z ∧ |val z - ExpintE1.expintE1R a| ≤ ulp (ExpintE1.expintE1R a) := by
  rcases h with h | ⟨-, h⟩
  · rwa [zpow_zero, one_mul] at h
  · exfalso
    have p0 : 0 < a := by linarith only [h0]
    have e0 := ExpintE1.expintE1R_nonneg p0
    have e1 : ExpintE1.expintE1R a ≤ 1 := (ExpintE1.expintE1R_le p0).trans
      ((div_le_one p0).2 ((Real.exp_le_one_iff.2 (by linarith only [p0])).trans (by linarith only [h0])))
    have u : ulp (ExpintE1.expintE1R a) ≤ 1 := by
      by_cases hz : ExpintE1.expintE1R a = 0
      · rw [hz]
        refine (Model.ulpAt_mono fmt (x := 0) (y := 1) (by simp)).trans ?_
        exact (ulp_le_of_lt (v := 1) (E := 1) one_ne_zero (by norm_num) (by norm_num)).trans (by norm_num)
      · exact (ulp_le_of_lt (E := 1) hz (by norm_num) (by rw [abs_of_nonneg e0]; norm_num; linarith only [e1])).trans (by norm_num)
    rw [max64_def, zpow_zero, one_mul, abs_of_nonneg e0] at h
    have : (4 : ℝ) ≤ 2 ^ 1024 - 2 ^ 971 := by
      have : (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 := by rw [← pow_add]
      have h2 : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
      rw [this]; norm_num at h2 ⊢
    linarith only [this, h, e1, u]

/-- **`E₁` for large `x`.** -/
theorem e1_far (b : Bool) {K : Ker64} (hK : ChKerGood K) {a y : Binary64} (fa : Fin64 a) (h0 : 4 ≤ val a) (h1 : val a ≤ 740)
    (fy : Fin64 y) (vy : val y = -val a) :
    let P := farP b Table.T wM6 144#32 (d64 wKn) (d64 wKnN) a
    Fin64 (expTimes b K (d64 wCn) P.1 P.2 y) ∧
      |val (expTimes b K (d64 wCn) P.1 P.2 y) - ExpintE1.expintE1R (val a)| ≤ ulp (ExpintE1.expintE1R (val a)) := by
  intro P
  obtain ⟨f1, f2, e1, e2, e3, e4⟩ := p_n b fa h0 h1
  obtain ⟨l1, l2⟩ := log2_bd
  refine small h0 ?_
  rw [← phi_n (by linarith only [h0]), ← vy]
  exact expTimes_spec b hK kCn.1 kCn.2 (by norm_num) f1 f2 fy (by rw [vy]; linarith only [h1, l1]) (by rw [vy]; linarith only [h0, l1])
    (by rw [vy]; push_cast; linarith only [h1, l1]) (by rw [vy]; push_cast; linarith only [h0, l1])
    (le_trans (by norm_num) e3) (e4.trans (by norm_num))
    (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) e3))) (slack e2 e3)

/-- The same through `expTimesL`. -/
theorem e1_farL (b : Bool) {K : Ker64} (hK : ChKerGood K) {a y d : Binary64} (fa : Fin64 a) (h0 : 4 ≤ val a) (h1 : val a ≤ 740)
    (fy : Fin64 y) (vy : val y = -val a) (fd : Fin64 d) (vd : val d = 0) :
    let P := farP b Table.T wM6 144#32 (d64 wKn) (d64 wKnN) a
    Fin64 (expTimesL b K (d64 wCn) P.1 P.2 y d) ∧
      |val (expTimesL b K (d64 wCn) P.1 P.2 y d) - ExpintE1.expintE1R (val a)| ≤ ulp (ExpintE1.expintE1R (val a)) := by
  intro P
  obtain ⟨f1, f2, e1, e2, e3, e4⟩ := p_n b fa h0 h1
  obtain ⟨l1, l2⟩ := log2_bd
  refine small h0 ?_
  rw [← phi_n (by linarith only [h0])]
  exact expTimesL_spec b hK kCn.1 kCn.2 (by norm_num) f1 f2 fy fd (by rw [vy]; linarith only [h1, l1]) (by rw [vy]; linarith only [h0, l1])
    (by rw [vy]; push_cast; linarith only [h1, l1]) (by rw [vy]; push_cast; linarith only [h0, l1])
    (le_trans (by norm_num) e3) (e4.trans (by norm_num))
    (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) e3))) (slack e2 e3) (by rw [vd, abs_zero]; positivity)
    (by rw [vd, vy, sub_self, sub_zero, abs_zero]; positivity)

theorem lh : Fin64 (d64 wLh) ∧ val (d64 wLh) = 189006599426881 * 2 ^ (-43 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wLh) (q := 189006599426881 / 2 ^ 43) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wLh) = _ from v]; push_cast; norm_num⟩

theorem ll : Fin64 (d64 wLl) ∧ |val (d64 wLl)| ≤ 9 / 2 ^ 53 ∧ |val (d64 wLl) - (val (d64 wLh) - 31 * Real.log 2)| ≤ 1 / 2 ^ 90 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLl) (q := 4798970355262945 / 5070602400912917605986812821504) (by decide +kernel)
  have v : val (d64 wLl) = 4798970355262945 / 5070602400912917605986812821504 := by rw [show val (d64 wLl) = _ from v]; push_cast; ring
  refine ⟨f, by rw [v, abs_of_pos (by norm_num)]; norm_num, ?_⟩
  have k := (Rat.cast_le (K := ℝ)).2 (show |(4798970355262945 / 5070602400912917605986812821504 : ℚ) - (189006599426881 / 2 ^ 43 - 31 * (Mathri.Real.ln2N256 / 2 ^ 256))| ≤
    1 / 2 ^ 92 by decide +kernel)
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_256
  have l1' : (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 ≤ Real.log 2 := by rw [div_le_iff₀ (by positivity)]; exact l1
  have l2' : Real.log 2 ≤ (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 + 1 / 2 ^ 255 := by
    rw [show (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 + 1 / 2 ^ 255 = (Mathri.Real.ln2N256 + 2) / 2 ^ 256 by ring, le_div_iff₀ (by positivity)]
    exact l2.le
  push_cast at k
  rw [v, lh.2]
  generalize (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 = N at *
  have k := abs_le.1 k
  rw [abs_le]
  norm_num at k l2' ⊢
  constructor <;> linarith only [k.1, k.2, l1', l2']

/-- The subtraction is exact. -/
theorem sub_lh {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 740) :
    Fin64 (a - d64 wLh) ∧ val (a - d64 wLh) = val a - val (d64 wLh) := by
  obtain ⟨fl, vl⟩ := lh
  have key : ∀ (k : ℕ), k ≤ 6 → (2 : ℝ) ^ (k + 3) ≤ val a → val a < 2 ^ (k + 4) → OnGrid (val a - val (d64 wLh)) := by
    intro k hk g0 g1
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fa) ((k + 3 : ℕ) : ℤ) (by
      rw [abs_of_nonneg (by linarith only [h0]), zpow_natCast]; exact g0)
    have hp := two_zpow_pos ((k : ℤ) - 49)
    have e : val a - val (d64 wLh) = ((m - 189006599426881 * 2 ^ (6 - k) : ℤ) : ℝ) * 2 ^ ((k : ℤ) - 49) := by
      rw [vl, hm]; push_cast
      rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 3 <;> push_cast [Nat.cast_sub hk] <;> ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    have : |((m - 189006599426881 * 2 ^ (6 - k) : ℤ) : ℝ) * 2 ^ ((k : ℤ) - 49)| < 2 ^ 53 * 2 ^ ((k : ℤ) - 49) := by
      rw [← e, vl]
      have e2 : (2 : ℝ) ^ 53 * 2 ^ ((k : ℤ) - 49) = 2 ^ (k + 4) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      rw [e2, abs_lt]
      have : (8 : ℝ) ≤ 2 ^ (k + 3) := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at g1 ⊢
      norm_num
      constructor
      · linarith only [g0, this]
      · linarith only [g1]
    rw [abs_mul, abs_of_pos hp] at this
    exact_mod_cast lt_of_mul_lt_mul_right this hp.le
  refine sub_ex fa fl ?_ (by rw [vl, abs_le]; norm_num; constructor <;> linarith only [h0, h1])
  by_cases a1 : val a < 16
  · exact key 0 (by norm_num) (by norm_num; exact h0) (by norm_num; exact a1)
  by_cases a2 : val a < 32
  · exact key 1 (by norm_num) (by norm_num; exact not_lt.1 a1) (by norm_num; exact a2)
  by_cases a3 : val a < 64
  · exact key 2 (by norm_num) (by norm_num; exact not_lt.1 a2) (by norm_num; exact a3)
  by_cases a4 : val a < 128
  · exact key 3 (by norm_num) (by norm_num; exact not_lt.1 a3) (by norm_num; exact a4)
  by_cases a5 : val a < 256
  · exact key 4 (by norm_num) (by norm_num; exact not_lt.1 a4) (by norm_num; exact a5)
  by_cases a6 : val a < 512
  · exact key 5 (by norm_num) (by norm_num; exact not_lt.1 a5) (by norm_num; exact a6)
  · exact key 6 (by norm_num) (by norm_num; exact not_lt.1 a6) (by norm_num; linarith only [h1])

private theorem phi_p (a : ℝ) : 2 ^ (16 : ℤ) * phi 1 a * Real.exp (a - 31 * Real.log 2) * 2 ^ (15 : ℤ) = expintR a := by
  unfold phi
  have e := Real.exp_add a (-a)
  rw [add_neg_cancel, Real.exp_zero] at e
  have h2 : Real.exp (31 * Real.log 2) = 2 ^ 31 := by
    rw [show 31 * Real.log 2 = Real.log (2 ^ 31) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  rw [Int.cast_one, one_mul, one_mul, Real.exp_sub, h2]
  calc _ = expintR a * (Real.exp a * Real.exp (-a)) := by norm_num; ring
    _ = _ := by rw [← e, mul_one]

/-- **`Ei` for large `x`.** -/
theorem ei_far (b : Bool) {K : Ker64} (hK : ChKerGood K) {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 717) :
    let P := farP b Table.T wM7 161#32 (d64 wKp) (d64 wKp) a
    Close64 (expTimesL b K (d64 wCp) P.1 P.2 (a - d64 wLh) (d64 wLl)) (expintR (val a)) 0 := by
  intro P
  obtain ⟨f1, f2, e1, e2, e3, e4⟩ := p_p b fa h0 (h1.trans (by norm_num))
  obtain ⟨l1, l2⟩ := log2_bd
  obtain ⟨fy, vy⟩ := sub_lh fa h0 (h1.trans (by norm_num))
  obtain ⟨fd, d1, d2⟩ := ll
  have vL : 214 / 10 ≤ val (d64 wLh) ∧ val (d64 wLh) ≤ 215 / 10 := by rw [lh.2]; norm_num
  rw [← phi_p]
  exact expTimesL_spec b hK kCp.1 kCp.2 (by norm_num) f1 f2 fy fd (by rw [vy]; linarith only [h0, l1, vL.2])
    (by rw [vy]; linarith only [h1, l1, vL.1])
    (by rw [vy]; push_cast; linarith only [h0, l1, vL.2]) (by rw [vy]; push_cast; linarith only [h1, l1, vL.1])
    (le_trans (by norm_num) e3) (e4.trans (by norm_num))
    (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) e3))) (slack e2 e3) d1
    (by rw [vy, show val a - 31 * Real.log 2 - (val a - val (d64 wLh)) = val (d64 wLh) - 31 * Real.log 2 by ring]; exact d2)

end Mathri.Special.Expint.F64
