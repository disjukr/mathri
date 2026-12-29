/-
`Mathri.Special.BetaincReg.Near` with a weight: a rest `|c_n|/q_n² ≤ ε·(t/x0)^(2m)` makes an error of `κ·ε·D` once
`κ·(a - (a+b)·x0 + 2m·(1-x0)) ≥ 1` (`frac_wt`), which is at most `κ·ε·a·I` (`dn_le`): for a small `a`, where the rest grows
like `1/a`.
-/
module

public import Mathri.Special.BetaincReg.Near
public import Mathri.Special.BetaincReg.Closed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set

theorem qn_at0 {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) : 0 < qn a b 0 n := by
  rw [qn_eq ha, Finset.sum_range_succ', tc_zero]
  have : ∀ n, 0 < ka a n := fun n => by
    induction n with
    | zero => exact one_pos
    | succ n ih => rw [ka]; positivity
  simpa using this n

theorem frac_wt {a b x0 ε κ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) (n m : ℕ) (hκ : 0 ≤ κ)
    (hw : 1 ≤ κ * (a - (a + b) * x0 + 2 * m * (1 - x0)))
    (ht : ∀ t, 0 < t → t ≤ x0 → 0 < qn a b t n ∧ |cn a b t n| ≤ ε * (t / x0) ^ (2 * m) * qn a b t n ^ 2) :
    |betainc a b x0 - dn a b x0 * (pn a b x0 n / qn a b x0 n)| ≤ dn a b x0 * (κ * ε) := by
  have hq : ∀ t ∈ Icc 0 x0, qn a b t n ≠ 0 := fun t h => by
    rcases h.1.eq_or_lt with e | e
    · rw [← e]; exact (qn_at0 ha b n).ne'
    · exact (ht t e h.2).1.ne'
  have hd := fun t : Icc 0 x0 => frac_der ha b n (hq t.1 t.2)
  choose d hd1 hd2 using hd
  have hG : ∀ t, HasDerivAt (fun t : ℝ => κ * ε * (t / x0) ^ (2 * m)) (κ * ε * ((2 * m : ℕ) * (t / x0) ^ (2 * m - 1) * (1 / x0))) t :=
    fun t => (((hasDerivAt_id t).div_const x0).pow (2 * m)).const_mul (κ * ε)
  have key := near ha hb h0 h1 (C := fun t => pn a b t n / qn a b t n)
    (C' := fun t => if ht : t ∈ Icc 0 x0 then d ⟨t, ht⟩ else 0) (G := fun t => κ * ε * (t / x0) ^ (2 * m))
    (fun t ht => (hd1 ⟨t, ht⟩).continuousAt.continuousWithinAt) (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      simp only [dite_eq_left ht']; exact hd1 ⟨t, ht'⟩) (fun t _ => hG t) fun t h => ?_
  · simpa [div_self h0.ne'] using key
  · have ht' := Ioo_subset_Icc_self h
    obtain ⟨q1, q2⟩ := ht t h.1 h.2.le
    have q0 := pow_pos q1 2
    have e := hd2 ⟨t, ht'⟩
    simp only [dite_eq_left ht']
    rw [e, show 1 - cn a b t n / qn a b t n ^ 2 - 1 = -(cn a b t n / qn a b t n ^ 2) by ring, abs_neg, abs_div, abs_of_pos q0]
    have k1 : |cn a b t n| / qn a b t n ^ 2 ≤ ε * (t / x0) ^ (2 * m) := (div_le_iff₀ q0).2 q2
    have k0 : 0 ≤ ε * (t / x0) ^ (2 * m) := (div_nonneg (abs_nonneg _) q0.le).trans k1
    have k2 : t * ((2 * m : ℕ) * (t / x0) ^ (2 * m - 1) * (1 / x0)) = (2 * m : ℕ) * (t / x0) ^ (2 * m) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 1 := ⟨2 * m - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, pow_succ]; field_simp
    have k3 : 1 ≤ κ * (a - (a + b) * t + 2 * m * (1 - t)) := hw.trans (mul_le_mul_of_nonneg_left (by
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_nonneg (by linarith only [ha, hb, m0] : (0 : ℝ) ≤ a + b + 2 * m) (sub_nonneg.2 h.2.le)
      linarith only [this]) hκ)
    have k4 := mul_le_mul_of_nonneg_right k3 k0
    refine k1.trans ?_
    rw [one_mul] at k4
    refine k4.trans (le_of_eq ?_)
    push_cast at k2
    push_cast
    linear_combination (-(κ * ε) * (1 - t)) * k2

/-- `D ≤ a·I`. -/
theorem dn_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : dn a b x ≤ a * betainc a b x := by
  have mono : MonotoneOn (fun t => a * betainc a b t - dn a b t) (Icc 0 x) := by
    have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => a * betainc a b t - dn a b t) (dn a b t / (t * (1 - t)) * ((a + b) * t)) t := fun t ht => by
      have t1 : t < 1 := ht.2.trans h1
      refine (((inc_der (b := b) ha ht.1 t1).const_mul a).sub (dn_der ht.1 t1)).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (((inc_cont (b := b) ha h0.le h1).const_mul a).sub (dn_cont ha h1)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      have t1 : 0 < 1 - t := by linarith only [ht.2.trans h1]
      have := (dn_pos ha hb ht.1 (ht.2.trans h1)).le
      have := ht.1
      positivity
  have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
  simp only [dn_zero ha b, betainc_zero, mul_zero, sub_zero] at m
  linarith only [m]

/-- The error relative to `I`. -/
theorem frac_wt_rel {a b x0 ε κ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) (n m : ℕ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hw : 1 ≤ κ * (a - (a + b) * x0 + 2 * m * (1 - x0)))
    (ht : ∀ t, 0 < t → t ≤ x0 → 0 < qn a b t n ∧ |cn a b t n| ≤ ε * (t / x0) ^ (2 * m) * qn a b t n ^ 2) :
    |betainc a b x0 - dn a b x0 * (pn a b x0 n / qn a b x0 n)| ≤ a * (κ * ε) * betainc a b x0 := by
  refine (frac_wt ha hb h0 h1 n m hκ hw ht).trans ?_
  have := mul_le_mul_of_nonneg_right (dn_le ha hb h0 h1) (mul_nonneg hκ hε)
  linarith only [this]

end Mathri.Special.BetaincReg
