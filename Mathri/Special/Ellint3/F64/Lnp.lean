/-
The logarithm of a pair (`lnp`, `lnp_ok`).
-/
module

public import Mathri.Special.F64.WpMore
public import Mathri.Special.F64.LnPair
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `log` of a pair. -/
def lnp (b : Bool) (W : L64Words) (Y : Pair) : Pair :=
  let l := lnPair b W Y.1
  pF2 l.1 (l.2 + Y.2 / Y.1)

/-- `log(d₁ + d₂)` from `log d₁`. -/
private theorem log_two {d1 d2 q δ : ℝ} (q0 : 0 < q) (h : |d1 + d2 - q| ≤ δ * q) (hδ : δ ≤ 1 / 2 ^ 50) (h2 : |d2| ≤ 1 / 2 ^ 45 * q) :
    0 < d1 ∧ |d2 / d1| ≤ 1 / 2 ^ 44 ∧ |Real.log d1 + d2 / d1 - Real.log q| ≤ (1 + 1 / 2 ^ 40) * δ + 1 / 2 ^ 86 := by
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) q0
  have dd : δ * q ≤ 1 / 2 ^ 50 * q := mul_le_mul_of_nonneg_right hδ q0.le
  have a := abs_le.1 h
  have c := abs_le.1 h2
  have dq : q ≤ (1 + 1 / 2 ^ 41) * d1 := by linarith only [a.1, c.2, q0, dd]
  have d0 : 0 < d1 := by linarith only [a.1, c.2, q0, dd]
  have b2 : |d2 / d1| ≤ 1 / 2 ^ 44 := by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]; linarith only [h2, dq, d0]
  refine ⟨d0, b2, ?_⟩
  have e : Real.log d1 - Real.log q = -Real.log (q / d1) := by rw [Real.log_div q0.ne' d0.ne']; ring
  obtain ⟨v, hv⟩ : ∃ v, v = q / d1 - 1 := ⟨_, rfl⟩
  have v1 : |v - d2 / d1| ≤ (1 + 1 / 2 ^ 41) * δ := by
    have : v - d2 / d1 = -((d1 + d2 - q) / d1) := by rw [hv]; field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    linarith only [h, mul_le_mul_of_nonneg_left dq δ0]
  have v1' := abs_le.1 v1
  have b2' := abs_le.1 b2
  have v2 : |v| ≤ 102 / 100 / 2 ^ 44 := by rw [abs_le]; constructor <;> linarith only [v1'.1, v1'.2, b2'.1, b2'.2, hδ]
  have v2' := abs_le.1 v2
  have p : 0 < 1 + v := by linarith only [v2'.1]
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  have vv : v ^ 2 ≤ 105 / 100 / 2 ^ 88 := by
    have := pow_le_pow_left₀ (abs_nonneg v) v2 2; rw [sq_abs] at this; exact this.trans (by norm_num)
  have lo' : v - 2 * v ^ 2 ≤ 1 - (1 + v)⁻¹ := by
    have : 1 - (1 + v)⁻¹ = v - v ^ 2 / (1 + v) := by field_simp; ring
    rw [this]
    have : v ^ 2 / (1 + v) ≤ 2 * v ^ 2 := by
      rw [div_le_iff₀ p]; have := mul_le_mul_of_nonneg_left v2'.1 (sq_nonneg v); linarith only [this, sq_nonneg v]
    linarith only [this]
  have hq : q / d1 = 1 + v := by rw [hv]; ring
  rw [show Real.log d1 + d2 / d1 - Real.log q = d2 / d1 - Real.log (1 + v) by rw [← hq]; linarith only [e]]
  rw [abs_le]; constructor <;> linarith only [up, lo, lo', vv, v1'.1, v1'.2, δ0]

variable {k l : ℝ} {n : ℕ} {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **The logarithm of a pair**, off 1. -/
theorem lnp_ok (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {Y : Pair} {Q Λ : ℝ} (h : Wp k l n Y Q) (Q0 : 0 < Q) (k0 : 0 ≤ k)
    (hk : k ≤ 2 ^ 46) (hl : l ≤ 2 ^ 8) (hn : n ≤ 470) (Λ0 : 1 / 2 ^ 7 ≤ Λ) (hL : Λ ≤ Real.log Q) :
    Wp ((k + 2 ^ 16) * (1 / Λ) + 2 ^ 40) (9 / 8) 10 (lnp b W Y) (Real.log Q) := by
  set F := Real.log Q with hF
  have F0 : 1 / 2 ^ 7 ≤ F := Λ0.trans hL
  have hδ : k / 2 ^ 100 ≤ 1 / 2 ^ 54 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have e := h.err
  have ln := h.ln
  rw [abs_of_pos Q0] at e ln
  obtain ⟨d0, d1, d2⟩ := log_two Q0 e (hδ.trans (by norm_num)) (ln.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hl ⊢; linarith only [hl]) Q0.le))
  obtain ⟨-, Q1, Q2⟩ := h.nz Q0.ne'
  rw [abs_of_pos Q0] at Q1 Q2
  have w := wp_two hn
  obtain ⟨-, s⟩ := h.head_size (hk.trans (by norm_num)) (hl.trans (by norm_num))
  rw [abs_of_pos d0, abs_of_pos Q0] at s
  have F1 : F ≤ 330 := by
    have a := Real.log_le_log Q0 (Q2.trans w.2)
    rw [Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a
    linarith only [a, this]
  have d1' := abs_le.1 d1
  have kd : 0 ≤ k / 2 ^ 100 := by positivity
  have L1 : |Real.log (val Y.1) - F| ≤ 1 / 2 ^ 43 := by
    have d2' := abs_le.1 d2
    rw [abs_le]; constructor <;> linarith only [d1'.1, d1'.2, d2'.1, d2'.2, hδ]
  have L2 := abs_le.1 L1
  have L3 : |Real.log (val Y.1)| ≤ (1 + 1 / 2 ^ 36) * F ∧ (1 - 1 / 2 ^ 36) * F ≤ |Real.log (val Y.1)| := by
    rw [abs_of_pos (by linarith only [L2.1, F0])]; constructor <;> linarith only [L2.1, L2.2, F0]
  obtain ⟨l1, l2, l3, l4⟩ := lnPair_spec b hI h.fh (le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * (1 / 2 ^ 470)) (by linarith only [s, Q1, w.1, Q0]))
    (by linarith only [L3.2, F0])
  obtain ⟨g1, g2⟩ := op_quo h.fl h.fh d0.ne' (d1.trans (by norm_num))
  have bg : (400 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have bg' : (1000 : ℝ) ≤ 2 ^ 900 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have l5 : |val (lnPair b W Y.1).2| ≤ 1001 / 1000 / 2 ^ 11 * F := by linarith only [l4, L3.1, F0]
  have g3 := abs_add_le (val (Y.2 / Y.1) - val Y.2 / val Y.1) (val Y.2 / val Y.1)
  rw [sub_add_cancel] at g3
  have s1 := abs_add_le (val (lnPair b W Y.1).2) (val (Y.2 / Y.1))
  have s2 : |val (lnPair b W Y.1).2| + |val (Y.2 / Y.1)| ≤ 1 / 2 ^ 10 * F := by linarith only [l5, g3, g2, d1, t0, F0]
  obtain ⟨k1, -, k2⟩ := op_add l2 g1 (s1.trans (by linarith only [s2, F1, bg]))
  set c := val ((lnPair b W Y.1).2 + Y.2 / Y.1) with hc
  have c1 : |c| ≤ 1 / 2 ^ 9 * F := by
    have := abs_add_le (c - (val (lnPair b W Y.1).2 + val (Y.2 / Y.1))) (val (lnPair b W Y.1).2 + val (Y.2 / Y.1))
    rw [sub_add_cancel] at this
    linarith only [this, k2, s1, s2, t0, F0]
  -- the sum
  have tot : |val (lnPair b W Y.1).1 + c - F| ≤ (1 + 1 / 2 ^ 40) * (k / 2 ^ 100) + 1 / 2 ^ 85 + 1 / 2 ^ 61 * (13 / 10 * F) := by
    have l3 := abs_le.1 l3
    have g2 := abs_le.1 g2
    have k2 := abs_le.1 k2
    have d2 := abs_le.1 d2
    rw [abs_le]
    constructor <;> linarith only [k2.1, k2.2, s1, s2, g2.1, g2.2, d1, l3.1, l3.2, L3.1, d2.1, d2.2, F0, t0]
  have m1 : |val (lnPair b W Y.1).1| ≤ 2 * F ∧ 1 / 2 * F ≤ |val (lnPair b W Y.1).1| := by
    have a := abs_sub_abs_le_abs_sub (val (lnPair b W Y.1).1) F
    have a' := abs_sub_abs_le_abs_sub F (val (lnPair b W Y.1).1)
    rw [abs_sub_comm F] at a'
    have k := abs_sub (val (lnPair b W Y.1).1 + c - F) c
    rw [show val (lnPair b W Y.1).1 + c - F - c = val (lnPair b W Y.1).1 - F by ring] at k
    rw [abs_of_pos (by linarith only [F0] : 0 < F)] at a a'
    constructor <;> linarith only [a, a', k, c1, tot, hδ, F0]
  obtain ⟨r1, r2, r3, r4⟩ := wp_f2s l1 k1 (m1.1.trans (by linarith only [F1, bg'])) (c1.trans (by linarith only [m1.2, F0]))
  have aF : |F| = F := abs_of_pos (by linarith only [F0])
  refine ⟨r1, r2, .inr (by rw [aF]; linarith only [F0]), by rw [aF]; linarith only [F1], ?_, ?_⟩
  · rw [aF]
    have := abs_add_le (val (lnPair b W Y.1).1 + c - F) F
    rw [sub_add_cancel, aF] at this
    refine r4.trans ?_
    linarith only [this, tot, hδ, F0, t0]
  · change |val (pF2 _ _).1 + val (pF2 _ _).2 - F| ≤ _
    rw [r3, aF]
    refine tot.trans ?_
    have Λp : 0 < Λ := lt_of_lt_of_le (by positivity) Λ0
    have q : 1 ≤ 1 / Λ * F := by rw [one_div_mul_eq_div, le_div_iff₀ Λp]; linarith only [hL]
    have q1 := mul_le_mul_of_nonneg_left q kd
    have u : (1 : ℝ) / 2 ^ 40 * (k / 2 ^ 100) ≤ 1 / 2 ^ 90 := by linarith only [hδ]
    rw [show ((k + 2 ^ 16) * (1 / Λ) + 2 ^ 40) / 2 ^ 100 * F = k / 2 ^ 100 * (1 / Λ * F) + 1 / 2 ^ 84 * (1 / Λ * F) + 1 / 2 ^ 60 * F by ring]
    linarith only [q1, q, u, F0]

end Mathri.Special.Ellint3.F64
