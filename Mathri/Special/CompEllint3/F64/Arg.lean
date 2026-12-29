/-
The parameter `P² = 1 - n` (`|n| ≤ max(k, 2^-90)`) or `1 - k²/n` (elsewhere) in two doubles (`arg_ok`), and `1 - n` scaled (`one_ok`).
-/
module

public import Mathri.Special.CompEllint3.F64.Num
import Mathri.Special.CompEllint3.F64.Init
import Mathri.Special.F64.EllMain
import Mathri.Special.F64.EllInit
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k n : Binary64} {σ : ℝ} {j : ℤ}

/-- Is `n` large? -/
def isFar (k n : Binary64) : Bool := decide ((if decide (d64 0x3a50000000000000 < k) then k else d64 0x3a50000000000000) < (cSc n).an)

theorem far_iff (fk : Fin64 k) (S : ScOk n σ j) : isFar k n = true ↔ val k < |val n| ∧ 1 / 2 ^ 90 < |val n| := by
  have c := of_decodes (w := 0x3a50000000000000) (q := 1 / 2 ^ 90) (by decide +kernel)
  have vc : val (d64 0x3a50000000000000) = 1 / 2 ^ 90 := by rw [c.2]; push_cast; rfl
  unfold isFar
  rw [decide_eq_true_iff]
  rcases kcut_ok fk with ⟨h, -, e⟩ | ⟨h, -, e⟩
  · simp only [e, decide_true, ite_true]
    rw [lt_iff fk S.an.1, S.an.2]
    exact ⟨fun g => ⟨g, h.trans g⟩, fun g => g.1⟩
  · simp only [e, decide_false, Bool.false_eq_true, ite_false]
    rw [lt_iff c.1 S.an.1, S.an.2, vc]
    exact ⟨fun g => ⟨h.trans_lt g, g⟩, fun g => g.2⟩

/-- `1 - n` with the scale of `n`. -/
theorem one_ok (fn : Fin64 n) (S : ScOk n σ j) (n1 : val n < 1) :
    Wp 0 (5 / 4) 54 (t2s (cSc n).r4 (-(n * (cSc n).r4))) (2 ^ (2 * j) * (1 - val n)) ∧ 1 / 2 ^ 53 ≤ 2 ^ (2 * j) * (1 - val n) ∧
      2 ^ (2 * j) * (1 - val n) ≤ 12 := by
  obtain ⟨f4, v4⟩ := S.r4
  have q0 : (0 : ℝ) < 2 ^ (2 * j) := by positivity
  have q4 : (2 : ℝ) ^ (2 * j) ≤ 4 := by
    calc (2 : ℝ) ^ (2 * j) ≤ 2 ^ (2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by have := S.j1; omega)
      _ = 4 := by norm_num
  -- the product is exact, as that of `|n|`
  have e : val n * val (cSc n).r4 = σ * val (cSc n).h := by rw [v4, S.h.2, ← mul_assoc, ← S.sn]
  have g : OnGrid (σ * val (cSc n).h) := by
    rcases S.σ1 with s | s <;> rw [s]
    · rw [one_mul]; exact onGrid_val S.h.1
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val S.h.1)
  have h8 : 0 ≤ val (cSc n).h ∧ val (cSc n).h ≤ 8 := by
    rw [S.h.2]
    refine ⟨by positivity, ?_⟩
    rcases lt_or_ge |val n| 1 with t | t
    · rw [S.low t]; norm_num; linarith only [t]
    · exact (S.high t).2.le
  have b8 : (8 : ℝ) ≤ 2 ^ 900 := by norm_num
  have B : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := by norm_num
  have aσ : |σ * val (cSc n).h| ≤ 8 := by
    have : |σ * val (cSc n).h| = |val (cSc n).h| := by rcases S.σ1 with h | h <;> rw [h] <;> simp
    rw [this, abs_of_nonneg h8.1]; exact h8.2
  obtain ⟨fp, vp, -⟩ := op_mul fn f4 (by rw [e]; linarith only [aσ, b8, B])
  rw [e, roundAt_of_onGrid g] at vp
  have vq := val_neg fp
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec f4 (neg_fin fp) (by rw [v4, abs_of_pos q0]; linarith only [q4, b8]) (by rw [vq, abs_neg, vp]; linarith only [aσ, b8])
  have s : val (cSc n).r4 + val (-(n * (cSc n).r4)) = 2 ^ (2 * j) * (1 - val n) := by rw [vq, vp, ← e, v4]; ring
  rw [s] at v1 v2
  have R := rerr (2 ^ (2 * j) * (1 - val n))
  rw [← v1] at R
  have Y0 : 1 / 2 ^ 53 ≤ 2 ^ (2 * j) * (1 - val n) := by
    rcases lt_or_ge |val n| 1 with t | t
    · have := (le_abs_self _).trans (lt_one_le fn t)
      rw [S.low t]; norm_num at this ⊢; linarith only [this]
    · have u := (S.high t).1
      have : val n = -|val n| := by
        rcases abs_choice (val n) with h | h
        · rw [h] at t; linarith only [t, n1]
        · linarith only [h]
      rw [this]; norm_num at u ⊢; linarith only [u, q0]
  have Yp : 0 < 2 ^ (2 * j) * (1 - val n) := lt_of_lt_of_le (by positivity) Y0
  have Y1 : 2 ^ (2 * j) * (1 - val n) ≤ 12 := by
    rw [← s, v4, vq, vp]; linarith only [(abs_le.1 aσ).1, q4]
  rw [abs_of_pos Yp] at R
  refine ⟨⟨f1, f2, .inr (by rw [abs_of_pos Yp]; exact le_trans (by norm_num) Y0), by rw [abs_of_pos Yp]; exact Y1.trans (by norm_num), ?_, ?_⟩, Y0, Y1⟩
  · rw [abs_of_pos Yp, show val (t2s (cSc n).r4 (-(n * (cSc n).r4))).2 = -(val (t2s (cSc n).r4 (-(n * (cSc n).r4))).1 - 2 ^ (2 * j) * (1 - val n)) by linarith only [v2], abs_neg]
    linarith only [R, Y0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 53))]
  · rw [v2]; simp

/-- The parameter `P²`. -/
noncomputable def argX (far : Bool) (k n : Binary64) : ℝ := if far then 1 - val k ^ 2 / val n else 1 - val n

/-- **The parameter and its numerator.** -/
theorem arg_ok (b : Bool) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) (fn : Fin64 n) (S : ScOk n σ j) (far : Bool) (hf : isFar k n = far) :
    let N := cSel far (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4)))
    let H := if far then |val n| * 2 ^ (2 * j) else 1
    Wp (2 ^ 15) (5 / 4) 143 N (H * argX far k n) ∧ Wp (2 ^ 18) (11 / 2) 55 (pDiv b N (if far then (cSc n).h else d64 0x3ff0000000000000, d64 0)) (argX far k n) ∧
      0 < argX far k n ∧ 1 - val k ^ 2 ≤ 2 * argX far k n ∧ argX far k n ≤ 2 ∧ 1 / 2 ^ 90 ≤ H ∧ H ≤ 8 := by
  have O := (oneSub_pr b fk k0 k1).lo
  have kk : val k ^ 2 ≤ val k := by have := mul_le_mul_of_nonneg_left k1.le k0; rw [sq]; linarith only [this]
  have fi := far_iff fk S
  rw [hf] at fi
  dsimp only
  suffices h : Wp (2 ^ 15) (5 / 4) 143 (cSel far (cNm b (kcut k) (cSc n).sr (cSc n).h).2 (t2s (cSc n).r4 (-(n * (cSc n).r4))))
      ((if far then |val n| * 2 ^ (2 * j) else 1) * argX far k n) ∧
      Wp 0 0 90 (if far then (cSc n).h else d64 0x3ff0000000000000, d64 0) (if far then |val n| * 2 ^ (2 * j) else 1) ∧
      1 - val k ^ 2 ≤ 2 * argX far k n ∧ argX far k n ≤ 2 ∧ 1 / 2 ^ 90 ≤ (if far then |val n| * 2 ^ (2 * j) else 1) ∧ (if far then |val n| * 2 ^ (2 * j) else 1) ≤ 8 by
    obtain ⟨hN, hH, X1, X2, H0, H1⟩ := h
    have X0 : 0 < argX far k n := by linarith only [O, X1, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
    have Hp := lt_of_lt_of_le (by positivity) H0
    have d := hN.div b hH (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mul_pos Hp X0).ne' Hp.ne'
    rw [mul_div_cancel_left₀ _ Hp.ne'] at d
    refine ⟨hN, ((d.size (n' := 55) (.inr ?_) ?_).mono (by norm_num) ?_ le_rfl), X0, X1, X2, H0, H1⟩
    · rw [abs_of_pos X0]; norm_num at O ⊢; linarith only [O, X1]
    · rw [abs_of_pos X0]; exact X2.trans (by norm_num)
    · norm_num
  cases far
  · have nf : ¬ (val k < |val n| ∧ 1 / 2 ^ 90 < |val n|) := fun h => Bool.false_ne_true (fi.2 h)
    have a1 : |val n| < 1 := by
      by_contra h
      have h := not_lt.1 h
      exact nf ⟨k1.trans_le h, lt_of_lt_of_le (by norm_num) h⟩
    have n1 : val n < 1 := (le_abs_self _).trans_lt a1
    obtain ⟨w, w0, w1⟩ := one_ok fn S n1
    rw [S.low a1, mul_zero, zpow_zero, one_mul] at w w0
    have hn : 1 - val k ^ 2 ≤ 2 * (1 - val n) := by
      rcases le_or_gt |val n| (val k) with t | t
      · have a := (le_abs_self _).trans t
        have s := sq_nonneg (1 - val k)
        linarith only [a, s]
      · have a := (le_abs_self _).trans (not_lt.1 fun h => nf ⟨t, h⟩)
        norm_num at a; linarith only [a, sq_nonneg (val k)]
    simp only [Bool.false_eq_true, ite_false, cSel, argX]
    rw [one_mul]
    exact ⟨w.mono (by norm_num) le_rfl (by norm_num), wp_one, hn, by linarith only [(abs_lt.1 a1).1], by norm_num, by norm_num⟩
  · obtain ⟨h1, h2⟩ := fi.1 rfl
    obtain ⟨H0, H8, -, -⟩ := num_sizes S h1 h2
    have N0 : 0 < |val n| := lt_of_lt_of_le (by positivity) h2.le
    have σσ : σ * σ = 1 := by rcases S.σ1 with s | s <;> rw [s] <;> norm_num
    have n0 : val n ≠ 0 := abs_pos.1 N0
    have iv : (val n)⁻¹ = σ * |val n|⁻¹ := by
      rcases S.σ1 with s | s
      · have := S.sn; rw [s, one_mul] at this; rw [s, one_mul, ← this]
      · have := S.sn; rw [s] at this; rw [s]; nth_rewrite 1 [this]; rw [neg_one_mul, neg_one_mul, inv_neg]
    have M0 : 0 ≤ val k ^ 2 * |val n|⁻¹ := by positivity
    have M1 : val k ^ 2 * |val n|⁻¹ ≤ val k := by
      rw [← div_eq_mul_inv, div_le_iff₀ N0, sq]; exact mul_le_mul_of_nonneg_left h1.le k0
    have w := cNm_ok b fk k0 k1 S h1 h2
    have ex : |val n| * 2 ^ (2 * j) - σ * (val k ^ 2 * 2 ^ (2 * j)) = |val n| * 2 ^ (2 * j) * (1 - val k ^ 2 / val n) := by
      rw [div_eq_mul_inv, iv]; field_simp
    rw [ex] at w
    simp only [ite_true, cSel, argX]
    refine ⟨w, ?_, ?_, ?_, H0, H8⟩
    · have a : |val (cSc n).h| = |val n| * 2 ^ (2 * j) := by rw [S.h.2]; exact abs_of_nonneg (le_trans (by positivity) H0)
      have := wp_dbl (n := 90) S.h.1 (by rw [a]; exact H0) (by rw [a]; exact H8.trans (by norm_num))
      rwa [S.h.2] at this
    · rw [div_eq_mul_inv, iv]
      rcases S.σ1 with s | s <;> rw [s]
      · linarith only [M1, sq_nonneg (1 - val k)]
      · linarith only [M0, sq_nonneg (val k)]
    · rw [div_eq_mul_inv, iv]
      rcases S.σ1 with s | s <;> rw [s]
      · linarith only [M0]
      · linarith only [M1, k1]

end Mathri.Special.CompEllint3.F64
