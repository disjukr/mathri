/-
`|w|`, `w = 1 - ν sin²φ`, for the pole's logarithm: the sum of two pairs that may cancel, made a pair again by an exact sum, its modulus, and a
lower bound `f` for it (`wAbs_ok`, `wP_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.Sum
public import Mathri.Special.Ellint3.F64.AtTab
public import Mathri.Special.CompEllint3.F64.Pair
import Mathri.Special.F64.NearU
import Mathri.Special.CompEllint3.F64.Init
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `max(|w|, f)`. -/
def wAbs (f : Binary64) (w : Pair) : Pair :=
  let r := t2s w.1 w.2
  let r := cSel (decide (r.1 < d64 0)) (pNeg r) r
  cSel (decide (r.1 < f)) (f, d64 0) r

variable {f : Binary64} {w : Pair}

theorem wAbs_ok (f1 : Fin64 w.1) (f2 : Fin64 w.2) (b1 : |val w.1| ≤ 2 ^ 300) (b2 : |val w.2| ≤ 2 ^ 300) (ff : Fin64 f) (h0 : 1 / 2 ^ 200 ≤ val f) (h1 : val f ≤ 1) :
    ∃ v, Wp 0 (9 / 8) 302 (wAbs f w) v ∧ (v = val f ∧ |val w.1 + val w.2| ≤ (1 + 1 / 2 ^ 50) * val f ∨
      v = |val w.1 + val w.2| ∧ (1 - 1 / 2 ^ 50) * val f ≤ v) := by
  obtain ⟨g1, g2, e1, e2⟩ := t2s_spec f1 f2 (b1.trans (by norm_num)) (b2.trans (by norm_num))
  obtain ⟨z, vz⟩ := zero_val
  have r := rerr (val w.1 + val w.2)
  rw [← e1] at r
  have F0 : 0 < val f := lt_of_lt_of_le (by positivity) h0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * val f := by linarith only [h0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200))]
  have B : |val w.1 + val w.2| ≤ 2 ^ 301 := (abs_add_le _ _).trans (by linarith only [b1, b2])
  unfold wAbs
  extract_lets s p
  -- the modulus
  obtain ⟨q1, q2, q3, q4⟩ : Fin64 p.1 ∧ Fin64 p.2 ∧ (val p.1 + val p.2 = |val w.1 + val w.2| ∨ |val w.1 + val w.2| ≤ 1 / 2 ^ 998) ∧
      abs (val p.1 - |val w.1 + val w.2|) ≤ 1 / 2 ^ 53 * |val w.1 + val w.2| + 1 / 2 ^ 997 := by
    change Fin64 (t2s w.1 w.2).1 at g1
    generalize hs : t2s w.1 w.2 = s' at *
    have hp : p = cSel (decide (s'.1 < d64 0)) (pNeg s') s' := by rw [← hs]
    rw [hp]
    clear_value p
    clear hp hs e1
    generalize val w.1 + val w.2 = V at *
    have a := abs_le.1 r
    have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 998 / 2 := by norm_num
    have T' : (1 : ℝ) / 2 ^ 998 = 1 / 2 ^ 997 / 2 := by norm_num
    have T0 : (0 : ℝ) < 1 / 2 ^ 998 := by positivity
    by_cases c : s'.1 < d64 0
    · rw [decide_eq_true c]
      rw [lt_iff g1 z, vz] at c
      refine ⟨neg_fin g1, neg_fin g2, ?_, ?_⟩
      · change val (-s'.1) + val (-s'.2) = _ ∨ _; rw [val_neg g1, val_neg g2]
        rcases abs_cases V with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] at a ⊢
        · right; linarith only [a.1, c, T, k']
        · left; linarith only [e2]
      · change abs (val (-s'.1) - _) ≤ _; rw [val_neg g1]
        rcases abs_cases V with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] at a ⊢ <;> rw [abs_le] <;> constructor <;> linarith only [a.1, a.2, c, T, T', T0, k']
    · rw [decide_eq_false c]
      rw [lt_iff g1 z, vz, not_lt] at c
      refine ⟨g1, g2, ?_, ?_⟩
      · change val s'.1 + val s'.2 = _ ∨ _
        rcases abs_cases V with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] at a ⊢
        · left; linarith only [e2]
        · right; linarith only [a.2, c, T, k']
      · change abs (val s'.1 - _) ≤ _
        rcases abs_cases V with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] at a ⊢ <;> rw [abs_le] <;> constructor <;> linarith only [a.1, a.2, c, T, T', T0, k']
  clear_value p
  clear r e1 e2 g1 g2 s
  have A0 := abs_nonneg (val w.1 + val w.2)
  generalize |val w.1 + val w.2| = V at *
  have a := abs_le.1 q4
  have t : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 60 * val f := by linarith only [h0, (by norm_num : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200))]
  have t' : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 60 * val f := by linarith only [h0, (by norm_num : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200))]
  by_cases c : p.1 < f
  · rw [decide_eq_true c]
    rw [lt_iff q1 ff] at c
    refine ⟨val f, (wp_dbl ff (n := 302) ?_ ?_).mono le_rfl (by norm_num) le_rfl, .inl ⟨rfl, ?_⟩⟩
    · rw [abs_of_pos F0]; exact le_trans (by norm_num) h0
    · rw [abs_of_pos F0]; exact h1.trans (by norm_num)
    · linarith only [a.1, c, t, F0, A0]
  · rw [decide_eq_false c]
    rw [lt_iff q1 ff, not_lt] at c
    have L : (1 - 1 / 2 ^ 50) * val f ≤ V := by linarith only [a.2, c, t, F0, A0]
    have V0 : 0 < V := lt_of_lt_of_le (mul_pos (by norm_num) F0) L
    have q3 := q3.resolve_right (by linarith only [L, t', F0])
    refine ⟨V, ⟨q1, q2, .inr ?_, ?_, ?_, ?_⟩, .inr ⟨rfl, L⟩⟩
    · rw [abs_of_pos V0]; linarith only [L, h0, (by norm_num : (1 : ℝ) / 2 ^ 302 ≤ (1 - 1 / 2 ^ 50) * (1 / 2 ^ 200))]
    · rw [abs_of_pos V0]; exact B.trans (by norm_num)
    · change |val p.2| ≤ _
      rw [abs_of_pos V0, show val p.2 = -(val p.1 - V) by linarith only [q3], abs_neg]
      linarith only [q4, t, L, F0, V0]
    · change |val p.1 + val p.2 - V| ≤ _; rw [q3, sub_self, abs_zero]; positivity

end Mathri.Special.Ellint3.F64
