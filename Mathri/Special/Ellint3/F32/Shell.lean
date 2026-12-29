/-
From `redV` to `Π(ν, X)` before the last rounding: `s·V` for `|X| < π/2` (`smV_spec`), and `2n·K ± s·V` beyond (`bgV`, `bgV_spec`), `n` the
multiple of `π` nearest to `X` and `K` the complete integral.
-/
module

public import Mathri.Special.Ellint1.F32.Shell
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

def bgV (X s c K V : Binary64) : Binary64 :=
  d64 0x4000000000000000 * nF X (if c < d64 0 then d64 0x3ff0000000000000 else d64 0) * K + sgF c s * V

/-- The product `s·V`. -/
theorem smV_spec {s A : Binary64} {S V e : ℝ} (fs : Fin64 s) (hs : |val s - S| ≤ 1 / 2 ^ 42 * |S|) (S1 : |S| ≤ 1)
    (fA : Fin64 A) (bA : |val A| ≤ 2 ^ 1001) (hA : |S| * |val A - V| ≤ e) :
    Fin64 (s * A) ∧ |val (s * A)| ≤ 2 ^ 1003 ∧ |val (s * A) - S * V| ≤ 101 / 100 * e + 1 / 2 ^ 41 * |S * V| + 1 / 2 ^ 200 := by
  have a1 := abs_sub_abs_le_abs_sub (val s) S
  have bs : |val s| ≤ 2 := by norm_num at hs; linarith only [a1, hs, S1]
  have bp : |val s * val A| ≤ 2 ^ 1002 := by
    rw [abs_mul, pow_succ' (2 : ℝ) 1001]; exact mul_le_mul bs bA (abs_nonneg _) (by norm_num)
  have f := mul_fin fs fA (bp.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have v := mul_val f
  refine ⟨f, ?_, ?_⟩
  · rw [v]
    refine (rn_abs _).trans ?_
    rw [pow_succ (2 : ℝ) 1002]
    have t2 : (1 : ℝ) ≤ 2 ^ 1002 := one_le_pow₀ (by norm_num)
    generalize (2 : ℝ) ^ 1002 = H at *
    norm_num [-abs_mul]
    linarith only [bp, t2]
  · have r := rn_err (val s * val A)
    rw [← v] at r
    have t := abs_sub_abs_le_abs_sub (val A) V
    have S0 := abs_nonneg S
    have h1 : |(val s - S) * val A| ≤ 1 / 2 ^ 42 * (|S * V| + e) := by
      rw [abs_mul, abs_mul]
      have a := mul_le_mul_of_nonneg_right hs (abs_nonneg (val A))
      have b := mul_le_mul_of_nonneg_left t S0
      linarith only [a, b, hA]
    have h2 : |S * (val A - V)| ≤ e := by rw [abs_mul]; exact hA
    have h3 : |val s * val A - S * V| ≤ 1 / 2 ^ 42 * (|S * V| + e) + e := by
      rw [show val s * val A - S * V = (val s - S) * val A + S * (val A - V) by ring]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have h4 := abs_sub_abs_le_abs_sub (val s * val A) (S * V)
    have h5 := abs_sub_le (val (s * A)) (val s * val A) (S * V)
    have e0 : 0 ≤ e := (abs_nonneg _).trans h2
    have p0 := abs_nonneg (S * V)
    norm_num [-abs_mul] at r h3 ⊢
    linarith only [r, h3, h4, h5, e0, p0]

/-- The reduced amplitude. -/
theorem bg_trig {x r : ℝ} {n : ℤ} (hr : x = n * Real.pi + r) (hr2 : |r| ≤ Real.pi / 2) (neg : Real.cos x < 0 → n % 2 = 1 ∧ Real.sin r = -Real.sin x)
    (pos : 0 < Real.cos x → n % 2 = 0 ∧ Real.sin r = Real.sin x) (c0 : Real.cos x ≠ 0) (hX : Real.pi / 2 < |x|) :
    n ≠ 0 ∧ Real.sin r ^ 2 = Real.sin x ^ 2 ∧ Real.cos r ^ 2 = Real.cos x ^ 2 := by
  have s : Real.sin r ^ 2 = Real.sin x ^ 2 := by
    rcases lt_or_gt_of_ne c0 with t | t
    · rw [(neg t).2, neg_sq]
    · rw [(pos t).2]
  refine ⟨fun h0 => ?_, s, by rw [Real.cos_sq', Real.cos_sq', s]⟩
  rw [h0, Int.cast_zero, zero_mul, zero_add] at hr
  rw [hr] at hX; exact absurd hr2 (not_le.2 hX)

/-- **Beyond `π/2`.** -/
theorem bgV_spec {X s c K A : Binary64} {Kc V e r : ℝ} {n : ℤ} (hr : val X = n * Real.pi + r) (hr2 : |r| ≤ Real.pi / 2)
    (neg : Real.cos (val X) < 0 → n % 2 = 1 ∧ Real.sin r = -Real.sin (val X)) (pos : 0 < Real.cos (val X) → n % 2 = 0 ∧ Real.sin r = Real.sin (val X))
    (fX : Fin64 X) (h : SC s c (val X)) (hX : Real.pi / 2 < |val X|) (hX2 : |val X| ≤ 2 ^ 128)
    (fK : Fin64 K) (hK : |val K - Kc| ≤ 3 / 10 ^ 11 * |Kc|) (bK : |Kc| ≤ 2 ^ 60)
    (fA : Fin64 A) (bA : |val A| ≤ 2 ^ 1001) (hA : |Real.sin (val X)| * |val A - V| ≤ e) :
    Fin64 (bgV X s c K A) ∧
      |val (bgV X s c K A) - (2 * n * Kc + Real.sin r * V)| ≤ 121 / 10 ^ 12 * (|(n : ℝ)| * |Kc|) + 102 / 100 * e + 1 / 2 ^ 40 * |Real.sin r * V| + 1 / 2 ^ 190 := by
  have hp := Real.pi_pos
  obtain ⟨f0, e0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨f1, e1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f2, e2⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  have e0' : val (d64 0) = 0 := by exact_mod_cast e0
  have e1' : val (d64 0x3ff0000000000000) = 1 := by exact_mod_cast e1
  have e2' : val (d64 0x4000000000000000) = 2 := by exact_mod_cast e2
  have n0 := (bg_trig hr hr2 neg pos (fun h0 => by have := h.lc; rw [h0, abs_zero] at this; norm_num at this) hX).1
  have hn : |val X / Real.pi - n| ≤ 1 / 2 := by
    rw [hr, show (n * Real.pi + r) / Real.pi - n = r / Real.pi by field_simp; ring, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hr2]
  have hc := abs_ap h.fc h.ec h.lc (Real.abs_cos_le_one _)
  have cc : (c < d64 0 ↔ Real.cos (val X) < 0) ∧ Real.cos (val X) ≠ 0 := by
    have : Real.cos (val X) ≠ 0 := fun h0 => by have := h.lc; rw [h0, abs_zero] at this; norm_num at this
    refine ⟨?_, this⟩
    rw [lt_iff h.fc f0, e0']
    rcases lt_or_gt_of_ne this with t | t
    · exact ⟨fun _ => t, fun _ => (hc.2 t).2⟩
    · exact ⟨fun u => absurd (hc.1 t).2 (not_lt.2 u.le), fun u => absurd t (not_lt.2 u.le)⟩
  obtain ⟨p, P, hpe, fp, vp, hP, S, hS, hS2, fS, eS⟩ : ∃ (p : Binary64) (P : ℤ),
      (if c < d64 0 then d64 0x3ff0000000000000 else d64 0) = p ∧ Fin64 p ∧ val p = P ∧ P = n % 2 ∧
        ∃ S : ℝ, S = Real.sin r ∧ Real.sin r ^ 2 = Real.sin (val X) ^ 2 ∧ Fin64 (sgF c s) ∧ |val (sgF c s) - S| ≤ 1 / 2 ^ 42 * |S| := by
    unfold sgF
    by_cases t : c < d64 0
    · obtain ⟨a, b⟩ := neg (cc.1.1 t)
      refine ⟨_, 1, ite_eq_left t, f1, by rw [e1']; norm_num, a.symm, _, rfl, by rw [b, neg_sq], ?_⟩
      rw [ite_eq_left t, b, val_neg h.fs]
      refine ⟨neg_fin h.fs, ?_⟩
      rw [show -val s - -Real.sin (val X) = -(val s - Real.sin (val X)) by ring, abs_neg, abs_neg]; exact h.es
    · obtain ⟨a, b⟩ := pos (lt_of_le_of_ne (not_lt.1 (mt cc.1.2 t)) cc.2.symm)
      refine ⟨_, 0, ite_eq_right t, f0, by rw [e0']; norm_num, a.symm, _, rfl, by rw [b], ?_⟩
      rw [ite_eq_right t, b]; exact ⟨h.fs, h.es⟩
  obtain ⟨fN, eN⟩ := nF_spec fX hX2 hn n0 fp vp hP
  unfold bgV
  rw [hpe]
  set N := nF X p
  have aS : |S| = |Real.sin (val X)| := by rw [hS]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hS2
  have S1 : |S| ≤ 1 := by rw [hS]; exact Real.abs_sin_le_one r
  obtain ⟨fg, bg, eg⟩ := smV_spec (V := V) (e := e) fS eS S1 fA bA (by rw [aS]; exact hA)
  rw [← hS]
  set g := sgF c s * A
  have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  have n128 : |(n : ℝ)| ≤ 2 ^ 128 := by
    have h1 := abs_sub_abs_le_abs_sub (n : ℝ) (val X / Real.pi)
    rw [abs_sub_comm] at h1
    have h2 : |val X / Real.pi| ≤ 2 ^ 128 / 3 := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div₀ (by positivity) hX2 (by norm_num) Real.pi_gt_three.le
    have : (2 : ℝ) ^ 128 / 3 + 1 / 2 ≤ 2 ^ 128 := by norm_num
    linarith only [h1, h2, hn, this]
  have K0 := abs_nonneg Kc
  set Q := |(n : ℝ)| * |Kc| with hQ
  have Q0 : 0 ≤ Q := by positivity
  have Qb : Q ≤ 2 ^ 188 := (mul_le_mul n128 bK K0 (by positivity)).trans (by norm_num)
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 200 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h =>
    h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have aN := abs_sub_abs_le_abs_sub (val N) n
  have aK := abs_sub_abs_le_abs_sub (val K) Kc
  have t2 : |2 * val N| = 2 * |val N| := by rw [abs_mul, abs_two]
  have g1 : Fin64 (d64 0x4000000000000000 * N) := mul_fin f2 fN (big _ (by
    rw [e2', t2]; norm_num at n128 eN ⊢; linarith only [aN, eN, n128]))
  have v1 := mul_val g1
  rw [e2'] at v1
  have r1 := rn_err (2 * val N)
  rw [← v1, t2] at r1
  set M := d64 0x4000000000000000 * N
  have eM : |val M - 2 * n| ≤ 1 / 2 ^ 34 * |(n : ℝ)| := by
    have h1 : |2 * val N - 2 * n| = 2 * |val N - n| := by rw [← mul_sub, abs_mul, abs_two]
    have := abs_sub_le (val M) (2 * val N) (2 * n)
    linarith only [this, h1, r1, eN, aN, n1, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 by norm_num]
  have e3 : |val M * val K - 2 * n * Kc| ≤ 1185 / 10 ^ 13 * Q := by
    rw [show val M * val K - 2 * n * Kc = (val M - 2 * n) * val K + 2 * n * (val K - Kc) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (2 * (n : ℝ)), abs_mul 2, abs_two]
    have h1 := mul_le_mul eM (show |val K| ≤ (1 + 3 / 10 ^ 11) * |Kc| by linarith only [aK, hK]) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 2 * |(n : ℝ)|)
    have h4 : 1 / 2 ^ 34 * |(n : ℝ)| * ((1 + 3 / 10 ^ 11) * |Kc|) = 1 / 2 ^ 34 * (1 + 3 / 10 ^ 11) * Q := by rw [hQ]; ring
    have h5 : 2 * |(n : ℝ)| * (3 / 10 ^ 11 * |Kc|) = 6 / 10 ^ 11 * Q := by rw [hQ]; ring
    rw [h4] at h1
    rw [h5] at h2
    norm_num [-abs_mul] at h1 ⊢
    linarith only [h1, h2, Q0]
  have Qn : |2 * (n : ℝ) * Kc| = 2 * Q := by rw [abs_mul, abs_mul, abs_two, hQ]; ring
  have a3 := abs_sub_abs_le_abs_sub (val M * val K) (2 * n * Kc)
  rw [Qn] at a3
  have g3 : Fin64 (M * K) := mul_fin g1 fK (big _ (by norm_num [-abs_mul] at Qb ⊢; linarith only [a3, e3, Qb, Q0]))
  have r3 := rn_err (val M * val K)
  rw [← mul_val g3] at r3
  have a7 := abs_sub_abs_le_abs_sub (val (M * K)) (2 * n * Kc)
  rw [Qn] at a7
  have e5 : |val (M * K) - 2 * n * Kc| ≤ 1187 / 10 ^ 13 * Q + 1 / 2 ^ 200 := by
    have := abs_sub_le (val (M * K)) (val M * val K) (2 * n * Kc)
    norm_num [-abs_mul] at r3 ⊢
    linarith only [this, r3, e3, a3, Q0]
  have mb : |val (M * K)| ≤ 2 ^ 1003 := by
    refine le_trans ?_ (show (2 : ℝ) ^ 200 ≤ 2 ^ 1003 from pow_le_pow_right₀ one_le_two (by norm_num))
    norm_num [-abs_mul] at Qb e5 ⊢; linarith only [a7, e5, Qb, Q0]
  have g5 : Fin64 (M * K + g) := add_fin g3 fg (by
    refine (abs_add_le _ _).trans ((add_le_add mb bg).trans ?_)
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast, ← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨g5, ?_⟩
  have r5 := rn_err (val (M * K) + val g)
  rw [← add_val g5] at r5
  have a4 := abs_sub_abs_le_abs_sub (val g) (S * V)
  have a6 := abs_add_le (val (M * K)) (val g)
  have e0 : 0 ≤ e := (by positivity : 0 ≤ |Real.sin (val X)| * |val A - V|).trans hA
  have p0 := abs_nonneg (S * V)
  have e6 : |val (M * K) + val g - (2 * n * Kc + S * V)| ≤ |val (M * K) - 2 * n * Kc| + |val g - S * V| := by
    rw [show val (M * K) + val g - (2 * n * Kc + S * V) = (val (M * K) - 2 * n * Kc) + (val g - S * V) by ring]; exact abs_add_le _ _
  have := abs_sub_le (val (M * K + g)) (val (M * K) + val g) (2 * n * Kc + S * V)
  norm_num [-abs_mul] at r5 e5 eg ⊢
  linarith only [this, r5, e5, eg, e6, a4, a6, a7, Q0, e0, p0]

end Mathri.Special.Ellint3.F32
