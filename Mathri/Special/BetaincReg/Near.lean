/-
The convergents `p_n/q_n` (`Mathri.Special.BetaincReg.Frac`) as an approximation of `I_x(a, b)/D`: within the bound `ε` of the rest
`|c_n|/q_n²` on `(0, x]`, relatively (`frac_near`).
-/
module

public import Mathri.Special.BetaincReg.Frac
public import Mathri.Special.BetaincReg.Cmp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set

/-- The comparison with a relative bound. -/
theorem near_rel {a b x0 ε : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) {C C' : ℝ → ℝ}
    (cC : ContinuousOn C (Icc 0 x0)) (dC : ∀ t ∈ Ioo 0 x0, HasDerivAt C (C' t) t)
    (h : ∀ t ∈ Ioo 0 x0, |t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1| ≤ ε) :
    |betainc a b x0 - dn a b x0 * C x0| ≤ ε * betainc a b x0 := by
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ ε * betainc a b x0 + s * (betainc a b x0 - dn a b x0 * C x0) := by
    intro s hs
    have mono : MonotoneOn (fun t => ε * betainc a b t + s * (betainc a b t - dn a b t * C t)) (Icc 0 x0) := by
      have cI := inc_cont (b := b) ha h0.le h1
      have hd : ∀ t ∈ Ioo 0 x0, HasDerivAt (fun t => ε * betainc a b t + s * (betainc a b t - dn a b t * C t))
          (dn a b t / (t * (1 - t)) * (ε - s * (t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1))) t := fun t ht => by
        have t1 : t < 1 := ht.2.trans h1
        have y0 : 1 - t ≠ 0 := by intro h; linarith only [h, t1]
        have t0 := ht.1.ne'
        have d := dn_der (a := a) (b := b) ht.1 t1
        have i := inc_der (b := b) ha ht.1 t1
        refine ((i.const_mul ε).add ((i.sub (d.mul (dC t ht))).const_mul s)).congr_deriv ?_
        field_simp; ring
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
        ((cI.const_mul ε).add ((cI.sub ((dn_cont (b := b) ha h1).mul cC)).const_mul s)) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have t1 : t < 1 := ht.2.trans h1
        refine mul_nonneg (div_nonneg (dn_pos ha hb ht.1 t1).le (mul_nonneg ht.1.le (by linarith only [t1]))) ?_
        have k := h t ht
        have k2 := le_abs_self (s * (t * (1 - t) * C' t + (a - (a + b) * t) * C t - 1))
        rw [abs_mul, hs, one_mul] at k2
        linarith only [k, k2]
    have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
    simp only [dn_zero ha b, betainc_zero, zero_mul, sub_zero, mul_zero, add_zero] at m
    exact m
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

/-- **The convergents.** -/
theorem frac_near {a b x0 ε : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) (n : ℕ)
    (hq : ∀ t ∈ Icc 0 x0, qn a b t n ≠ 0) (he : ∀ t ∈ Ioo 0 x0, |cn a b t n| ≤ ε * qn a b t n ^ 2) :
    |betainc a b x0 - dn a b x0 * (pn a b x0 n / qn a b x0 n)| ≤ ε * betainc a b x0 := by
  have hd := fun t : Icc 0 x0 => frac_der ha b n (hq t.1 t.2)
  choose d hd1 hd2 using hd
  refine near_rel ha hb h0 h1 (C := fun t => pn a b t n / qn a b t n)
    (C' := fun t => if ht : t ∈ Icc 0 x0 then d ⟨t, ht⟩ else 0)
    (fun t ht => (hd1 ⟨t, ht⟩).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · have ht' := Ioo_subset_Icc_self ht
    simp only [dite_eq_left ht']; exact hd1 ⟨t, ht'⟩
  · have ht' := Ioo_subset_Icc_self ht
    have q0 : 0 < qn a b t n ^ 2 := by have := hq t ht'; positivity
    have e := hd2 ⟨t, ht'⟩
    simp only [dite_eq_left ht']
    rw [e, show 1 - cn a b t n / qn a b t n ^ 2 - 1 = -(cn a b t n / qn a b t n ^ 2) by ring, abs_neg, abs_div, abs_of_pos q0,
      div_le_iff₀ q0]
    exact he t ht

end Mathri.Special.BetaincReg
