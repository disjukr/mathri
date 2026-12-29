/-
The exponent for `a ≤ 1` from the reduction: `-a·ln x` for `x ≤ 1`, `x - a·ln x` for `x > 1` (`eSAll_near`).
-/
module

public import Mathri.Special.GammaInc.ExpS
import Mathri.Special.GammaInc.SmallK
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `one` is the double 1, `X` is `x` for `x > 1` and 0 otherwise. -/
def eSAll (b : Bool) (a one x X xs kd : Binary64) (i : ℕ) : Binary64 × Binary64 :=
  let s := ePair b one one x xs kd i
  eSm b a x X s.1 s.2

private theorem r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))

private theorem t2s_zero {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 1) (hs : val x + val y = 0) :
    Fin64 (t2s x y).1 ∧ Fin64 (t2s x y).2 ∧ val (t2s x y).1 = 0 ∧ val (t2s x y).2 = 0 := by
  have hy : |val y| ≤ 1 := by rw [show val y = -val x by linarith only [hs], abs_neg]; exact hx
  obtain ⟨h1, h2, h3, h4⟩ := t2s_spec fx fy (hx.trans (by norm_num)) (hy.trans (by norm_num))
  rw [hs, r0] at h3
  exact ⟨h1, h2, h3, by linarith only [h3, h4, hs]⟩

private theorem mul_zero' {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x * val y = 0) : Fin64 (x * y) ∧ val (x * y) = 0 := by
  obtain ⟨f, e, -⟩ := op_mul fx fy (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [e, h, r0]⟩
private theorem add_zero' {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x + val y = 0) : Fin64 (x + y) ∧ val (x + y) = 0 := by
  obtain ⟨f, e, -⟩ := op_add fx fy (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [e, h, r0]⟩
private theorem sub_zero' {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x - val y = 0) : Fin64 (x - y) ∧ val (x - y) = 0 := by
  obtain ⟨f, e, -⟩ := op_sub fx fy (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [e, h, r0]⟩

/-- At `x = 1` everything is 0. -/
private theorem eSm_one (b : Bool) {a x X s o : Binary64} (fa : Fin64 a) (fx : Fin64 x) (fX : Fin64 X) (fs : Fin64 s) (fo : Fin64 o) (a0 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a) (a1 : val a ≤ 1)
    (v1 : val x = 1) (vX : val X = 0) (vs : val s = 0) (vo : val o = 0) : ENear (eSm b a x X s o).1 (eSm b a x X s o).2 0 := by
  obtain ⟨fm, vm⟩ : Fin64 (SL.word 13830554455654793216) ∧ val (SL.word 13830554455654793216) = -1 := by
    have := of_decodes (w := 13830554455654793216) (q := -1) (by decide +kernel); push_cast at this; exact this
  obtain ⟨h1, h2, h3, h4⟩ := t2s_zero fx fm (by rw [v1, abs_one]) (by rw [v1, vm]; norm_num)
  have ns : val (-s) = 0 := by rw [val_neg fs, vs, neg_zero]
  unfold eSm lnP
  simp only
  generalize t2s x (SL.word 13830554455654793216) = h at *
  obtain ⟨k1, k2, k3, k4⟩ := t2s_zero h1 (neg_fin fs) (by rw [h3, abs_zero]; exact zero_le_one) (by rw [h3, ns, add_zero])
  generalize t2s h.1 (-s) = k at *
  obtain ⟨l1, l2⟩ := sub_zero' h2 fo (by rw [h4, vo, sub_zero])
  obtain ⟨m1, m2⟩ := add_zero' k2 l1 (by rw [k4, l2, add_zero])
  generalize k.2 + (h.2 - o) = l at *
  obtain ⟨⟨L1, L2⟩, e1, e2⟩ := mulE_zero b fa (lt_of_lt_of_le (by positivity) a0) a0 (a1.trans (by norm_num)) k1 k3
  obtain ⟨n1, n2⟩ := mul_zero' fa m1 (by rw [m2, mul_zero])
  generalize mulE b a k.1 (a * k.1) = e at *
  generalize a * k.1 = L at *
  generalize a * l = n at *
  obtain ⟨p1, p2⟩ := add_zero' e1 n1 (by rw [e2, n2, add_zero])
  generalize e + n = p at *
  obtain ⟨d1, d2, d3, d4⟩ := t2s_zero fX (neg_fin L1) (by rw [vX, abs_zero]; exact zero_le_one) (by rw [vX, val_neg L1, L2]; norm_num)
  generalize t2s X (-L) = d at *
  obtain ⟨q1, q2⟩ := sub_zero' d2 p1 (by rw [d4, p2, sub_zero])
  generalize d.2 - p = r at *
  obtain ⟨E1, E2⟩ := add_zero' d1 q1 (by rw [d3, q2, add_zero])
  generalize d.1 + r = E at *
  obtain ⟨w1, w2⟩ := sub_zero' d1 E1 (by rw [d3, E2, sub_zero])
  obtain ⟨z1, z2⟩ := add_zero' w1 q1 (by rw [w2, q2, add_zero])
  refine ⟨E1, z1, ?_, ?_, ?_⟩ <;> simp [E2, z2]

/-- `|ln x| ≤ 2^10` in the range of the reduction. -/
private theorem log_le {x : ℝ} (x0 : 1 / 2 ^ 1090 ≤ x) (_x1 : x ≤ 1) : -Real.log x ≤ 2 ^ 11 := by
  have h := Real.log_le_log (by positivity) x0
  rw [one_div, Real.log_inv, Real.log_pow] at h
  have := Real.log_two_lt_d9
  push_cast at h
  linarith only [h, this]

/-- **The exponent for `a ≤ 1`.** -/
theorem eSAll_near (b : Bool) {a one x X xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed one one x xs kd i k) (v1 : val one = 1) (fa : Fin64 a) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1)
    (x0 : 1 / 2 ^ 1090 ≤ val x) (fX : Fin64 X) (hX : val X = if 1 < val x then val x else 0) :
    ENear (eSAll b a one x X xs kd i).1 (eSAll b a one x X xs kd i).2 (val X - val a * Real.log (val x)) := by
  obtain ⟨s1, s2, s3, s4⟩ := ePair_near b H
  rw [v1, div_one] at s3 s4
  unfold eSAll
  simp only
  generalize ePair b one one x xs kd i = s at *
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have a0' : (2 : ℝ) ^ (-484 : ℤ) ≤ val a := le_trans (by norm_num) a0
  have xp := H.x0
  rcases lt_trichotomy (val x) 1 with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le)] at hX
    have d : 1 / 2 ^ 53 ≤ 1 - val x := by
      by_contra hc
      rw [not_le] at hc
      obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val H.fx) (-1) (by
        rw [abs_of_pos xp, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [hc, (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2)])
      rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hm
      have h1 : (m : ℝ) < 2 ^ 53 := by rw [hm] at h; rwa [mul_one_div, div_lt_one (by positivity)] at h
      have h2 : (2 ^ 53 - 1 : ℝ) < m := by
        rw [hm] at hc
        have : (2 ^ 53 - 1 : ℝ) * (1 / 2 ^ 53) < m * (1 / 2 ^ 53) := by linarith only [hc]
        exact lt_of_mul_lt_mul_right this (by positivity)
      have h1' : m < 2 ^ 53 := by exact_mod_cast h1
      have h2' : 2 ^ 53 - 1 < m := by exact_mod_cast h2
      omega
    have l1 : 1 - val x ≤ -Real.log (val x) := by have := Real.log_le_sub_one_of_pos xp; linarith only [this]
    have l0 : 1 / 2 ^ 53 ≤ -Real.log (val x) := d.trans l1
    have l2 := log_le x0 h.le
    have w := mul_le_mul a0 l0 (by positivity) ap.le
    have w2 := mul_le_mul a1 l2 (le_trans (by positivity) l0) zero_le_one
    have e : val X - val a * Real.log (val x) = val a * -Real.log (val x) := by rw [hX]; ring
    exact eSm_near b (R := -Real.log (val x)) fa H.fx fX s1 s2 a0' a1 s3 s4 xp h.ne rfl (by unfold expT; linarith only [h])
      (by rw [abs_of_nonpos (by linarith only [l0, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)])]) (le_trans (by norm_num) l0) (l2.trans (by norm_num)) e.ge
      (by rw [hX, abs_zero]; positivity) (by rw [e]; exact le_trans (by norm_num) w) (by rw [e]; exact w2.trans (by norm_num))
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl _)] at hX
    have z : expT (val x) = 0 := by unfold expT; rw [h]; simp
    rw [z, mul_zero] at s3 s4
    have vs : val s.1 = 0 := by have := abs_nonpos_iff.1 s4; linarith only [this]
    have vo : val s.2 = 0 := by have := abs_nonpos_iff.1 s3; linarith only [this, vs]
    rw [hX, h, Real.log_one, mul_zero, sub_zero]
    exact eSm_one b fa H.fx fX s1 s2 a0' a1 h hX vs vo
  · rw [ite_eq_left h] at hX
    have hh := half_le_W le_rfl h.le
    rw [one_mul] at hh
    have L0 := Real.log_nonneg h.le
    have aL := mul_le_mul_of_nonneg_right a1 L0
    have ax := mul_le_mul_of_nonneg_right a1 xp.le
    have x2 := H.x2
    exact eSm_near b (R := val x - Real.log (val x)) fa H.fx fX s1 s2 a0' a1 s3 s4 xp h.ne' rfl (by unfold expT; linarith only [h])
      (by rw [abs_of_nonneg L0]; linarith only [hh]) (le_trans (by norm_num) (by linarith only [hh, h] : 1 / 2 ≤ val x - Real.log (val x)))
      (by linarith only [x2, L0, (by norm_num : (2 : ℝ) ^ 498 ≤ 2 ^ 499)]) (by rw [hX]; linarith only [ax]) (by rw [hX, abs_of_pos xp]; exact x2.trans (by norm_num))
      (le_trans (by norm_num) (by rw [hX]; linarith only [hh, h, aL] : 1 / 2 ≤ val X - val a * Real.log (val x)))
      (by rw [hX]; linarith only [x2, mul_nonneg ap.le L0, (by norm_num : (2 : ℝ) ^ 498 ≤ 2 ^ 500)])

end Mathri.Special.GammaInc
