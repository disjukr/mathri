/-
A lower bound of `Q(a, x)` for `x ≥ a`: the second convergent of the continued fraction,

    x·p(x)·(x + 3 - a)/((x + 1 - a)(x + 3 - a) + a - 1),

is below `Q` for `a ≥ 2` and within 1/24 of it for `1 ≤ a ≤ 2` (`q_low`). It bounds the terms of Temme's form, relatively to their sum.
-/
module

public import Mathri.Special.GammaInc.Frac
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology

/-- The convergents are below `Q` where `c_n ≥ 0`. -/
theorem frac_low {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (n : ℕ) (hc : 0 ≤ fc a (n + 1)) : x * dens a x * (fA a x (n + 1) / fB a x (n + 1)) ≤ igammac a x := by
  have hda := fun t => fA_der a t (n + 1)
  have hdb := fun t => fB_der a t (n + 1)
  choose da ha1 ha2 using hda
  choose db hb1 hb2 using hdb
  set h := fun t => igammac a t - t * dens a t * (fA a t (n + 1) / fB a t (n + 1)) with hh
  have hB : ∀ t ∈ Ici a, 1 ≤ fB a t (n + 1) := fun t ht => (fB_grow ha ht (n + 1)).1
  have hd : ∀ t ∈ Ici a, HasDerivAt h (-(dens a t * (fc a (n + 1) / fB a t (n + 1) ^ 2))) t := fun t ht => by
    have t0 : 0 < t := ha.trans_le ht
    have b0 : 0 < fB a t (n + 1) := zero_lt_one.trans_le (hB t ht)
    refine (((hasDerivAt_igamma_right ha t0).const_sub 1).sub ((hasDerivAt_xdens t0).mul ((ha1 t).div (hb1 t) b0.ne'))).congr_deriv ?_
    have e1 := ha2 t
    have e2 := hb2 t
    have e3 := fr_det a t (n + 1)
    have e4 : t * (da t * fB a t (n + 1) - fA a t (n + 1) * db t) =
        fc a (n + 1) + (t - a) * fA a t (n + 1) * fB a t (n + 1) - fB a t (n + 1) ^ 2 := by
      linear_combination fB a t (n + 1) * e1 - fA a t (n + 1) * e2 + e3
    have e5 : t * dens a t * ((da t * fB a t (n + 1) - fA a t (n + 1) * db t) / fB a t (n + 1) ^ 2) =
        dens a t * ((fc a (n + 1) + (t - a) * fA a t (n + 1) * fB a t (n + 1) - fB a t (n + 1) ^ 2) / fB a t (n + 1) ^ 2) := by rw [← e4]; ring
    simp only [Pi.div_apply]
    rw [e5]
    change -dens a t - _ = _
    field_simp
    ring
  have anti : AntitoneOn h (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv, neg_nonpos]
    exact mul_nonneg (dens_pos ha (ha.trans_le (interior_subset ht))).le (div_nonneg hc (sq_nonneg _))
  -- it goes to 0
  have low : ∀ t ∈ Ici a, -(|fc a (n + 1)| / (t + 1 - a)) ≤ h t := fun t ht => by
    have t0 : 0 < t := ha.trans_le ht
    have k := (abs_le.1 (frac_near ha ht (n + 1))).2
    have b : t + 1 - a ≤ fB a t (n + 1) := by
      induction n with
      | zero => rw [fB_one]
      | succ m _ =>
        have : ∀ m : ℕ, t + 1 - a ≤ fB a t (m + 1) := fun m => by
          induction m with
          | zero => rw [fB_one]
          | succ m ih =>
            obtain ⟨g1, g2⟩ := fB_grow ha ht (m + 1)
            refine ih.trans ((le_mul_of_one_le_left (by linarith only [g1]) ?_).trans g2)
            push_cast; have := Nat.cast_nonneg (α := ℝ) m; linarith only [this]
        exact this _
    have d1 : 1 ≤ t + 1 - a := by have : a ≤ t := ht; linarith only [this]
    have b1 := hB t ht
    have q1 : igammac a t ≤ 1 := by have := igamma_nonneg ha t0.le; unfold igammac; linarith only [this]
    have q0 : 0 ≤ igammac a t := by have := igamma_le_one ha t0.le; unfold igammac; linarith only [this]
    have e : |fc a (n + 1)| / fB a t (n + 1) ^ 2 ≤ |fc a (n + 1)| / (t + 1 - a) := by
      refine div_le_div_of_nonneg_left (abs_nonneg _) (by linarith only [d1]) (b.trans ?_)
      rw [sq]; exact le_mul_of_one_le_left (by linarith only [b1]) b1
    have := mul_le_mul e q1 q0 (by positivity)
    simp only [hh]; linarith only [this, k]
  have lim : Tendsto (fun t : ℝ => -(|fc a (n + 1)| / (t + 1 - a))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (tendsto_const_nhds.div_atTop ?_).neg
    simpa only [add_sub_assoc] using tendsto_atTop_add_const_right atTop (1 - a) (f := fun t : ℝ => t) tendsto_id
  have : 0 ≤ h x := le_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop x] with t ht
    exact (low t (hx.trans ht)).trans (anti hx (hx.trans ht) ht))
  simp only [hh] at this; linarith only [this]

/-- The denominator over the numerator of the second convergent. -/
noncomputable def cfD (a d : ℝ) : ℝ := d + 1 + (a - 1) / (d + 3)

/-- **The lower bound.** -/
theorem q_low {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) : 24 / 25 * (x * dens a x) ≤ igammac a x * cfD a (x - a) ∧ (2 ≤ a → x * dens a x ≤ igammac a x * cfD a (x - a)) := by
  have a0 : 0 < a := by linarith only [ha]
  have x0 : 0 < x := by linarith only [a0, hx]
  have c3 : 0 < x - a + 3 := by linarith only [hx]
  have A2 : fA a x 2 = x + 3 - a := by rw [fA_two, fA_one, fA_zero]; push_cast; ring
  have B2 : fB a x 2 = (x + 3 - a) * (x + 1 - a) + (a - 1) := by rw [fB_two, fB_one, fB_zero]; push_cast; ring
  have C2 : fc a 2 = 2 * ((a - 1) * (a - 2)) := by simp only [fc]; push_cast; ring
  have B0 : 0 < fB a x 2 := by rw [B2]; have := mul_pos (by linarith only [hx] : 0 < x + 3 - a) (by linarith only [hx] : 0 < x + 1 - a); linarith only [this, ha]
  have D : cfD a (x - a) = fB a x 2 / fA a x 2 := by
    have : x + 3 - a ≠ 0 := by linarith only [c3]
    rw [A2, B2, cfD, show x - a + 3 = x + 3 - a by ring]; field_simp; ring
  have A0 : 0 < fA a x 2 := by rw [A2]; linarith only [c3]
  have D0 : 0 < cfD a (x - a) := by rw [D]; positivity
  have back : ∀ {k Q : ℝ}, k * (x * dens a x * (fA a x 2 / fB a x 2)) ≤ Q → k * (x * dens a x) ≤ Q * cfD a (x - a) := fun {k Q} h => by
    have := mul_le_mul_of_nonneg_right h D0.le
    rwa [show k * (x * dens a x * (fA a x 2 / fB a x 2)) * cfD a (x - a) = k * (x * dens a x) by rw [D]; field_simp] at this
  have two : 2 ≤ a → x * dens a x ≤ igammac a x * cfD a (x - a) := fun h2 => by
    have := frac_low a0 hx 1 (by rw [C2]; exact mul_nonneg zero_le_two (mul_nonneg (by linarith only [ha]) (by linarith only [h2])))
    have := back (k := 1) (Q := igammac a x) (by rw [one_mul]; exact this)
    rwa [one_mul] at this
  refine ⟨?_, two⟩
  have xd : 0 < x * dens a x := mul_pos x0 (dens_pos a0 x0)
  rcases le_total 2 a with h2 | h2
  · linarith only [two h2, xd]
  · have k := (abs_le.1 (frac_near a0 hx 2)).2
    have q0 : 0 ≤ igammac a x := by have := igamma_le_one a0 x0.le; unfold igammac; linarith only [this]
    have c : |fc a 2| / fB a x 2 ^ 2 ≤ 1 / 24 := by
      have b1 : 3 + (a - 1) ≤ fB a x 2 := by
        rw [B2]; have := mul_le_mul (by linarith only [hx] : 3 ≤ x + 3 - a) (by linarith only [hx] : 1 ≤ x + 1 - a) zero_le_one (by linarith only [c3]); linarith only [this]
      have b2 := mul_le_mul b1 b1 (by linarith only [ha]) B0.le
      rw [div_le_div_iff₀ (by positivity) (by norm_num), C2, abs_mul, abs_two, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith only [ha]) (by linarith only [h2]))]
      nlinarith only [b2, sq_nonneg (7 * (a - 1) - 3), ha, h2]
    refine back ?_
    have := mul_le_mul_of_nonneg_right c q0
    linarith only [k, this]

end Mathri.Special.GammaInc
