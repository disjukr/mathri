/-
Bounds of the Hurwitz zeta function by the integral of its terms, for `s > 1`, `x > 0`:

    x^(1-s)/(s-1) ≤ ζ(s, x) ≤ x^-s + x^(1-s)/(s-1)
-/
module

public import Mathri.Special.Zeta.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Mathri.Special.Zeta

open Filter Finset

/-- One step: `t^p ≥ 1 + p(t - 1)` for `p ≤ 0`. -/
private theorem step {a p t : ℝ} (ha : 0 < a) (hp : p ≤ 0) (ht : 0 < t) : a ^ p * (1 + p * (t - 1)) ≤ (a * t) ^ p := by
  rw [Real.mul_rpow ha.le ht.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
  rw [Real.rpow_def_of_pos ht]
  have h1 := Real.add_one_le_exp (Real.log t * p)
  have h2 := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos ht) hp
  linarith only [h1, h2]

private theorem step_bounds {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    (s - 1) * (a + 1) ^ (-s) ≤ a ^ (1 - s) - (a + 1) ^ (1 - s) ∧ a ^ (1 - s) - (a + 1) ^ (1 - s) ≤ (s - 1) * a ^ (-s) := by
  have a1 : 0 < a + 1 := by linarith only [ha]
  have e : ∀ b : ℝ, 0 < b → b ^ (1 - s) = b * b ^ (-s) := fun b hb => by
    rw [show 1 - s = 1 + -s by ring, Real.rpow_add hb, Real.rpow_one]
  have h1 := step (p := 1 - s) (t := (a + 1) / a) ha (by linarith only [hs]) (by positivity)
  have h2 := step (p := 1 - s) (t := a / (a + 1)) a1 (by linarith only [hs]) (by positivity)
  rw [show a * ((a + 1) / a) = a + 1 by field_simp] at h1
  rw [show (a + 1) * (a / (a + 1)) = a by field_simp] at h2
  have e1 : a ^ (1 - s) * (1 + (1 - s) * ((a + 1) / a - 1)) = a ^ (1 - s) + (1 - s) * a ^ (-s) := by
    rw [e a ha]; field_simp; ring
  have e2 : (a + 1) ^ (1 - s) * (1 + (1 - s) * (a / (a + 1) - 1)) = (a + 1) ^ (1 - s) + (s - 1) * (a + 1) ^ (-s) := by
    rw [e _ a1]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> linarith only [h1, h2]

private theorem tele {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    HasSum (fun i : ℕ => ((i : ℝ) + x) ^ (1 - s) - ((i : ℝ) + x + 1) ^ (1 - s)) (x ^ (1 - s)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have e : ∀ n : ℕ, ∑ i ∈ range n, (((i : ℝ) + x) ^ (1 - s) - ((i : ℝ) + x + 1) ^ (1 - s)) =
        x ^ (1 - s) - ((n : ℝ) + x) ^ (1 - s) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, show ((n + 1 : ℕ) : ℝ) + x = (n : ℝ) + x + 1 by push_cast; ring]; ring
    simp only [e]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + x) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (show 0 < s - 1 by linarith only [hs])).comp h1
    have h3 := (tendsto_const_nhds (x := x ^ (1 - s))).sub h2
    simpa [Function.comp_def, neg_sub] using h3
  · intro i
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h := (step_bounds hs (show 0 < (i : ℝ) + x by linarith only [i0, hx])).1
    have : 0 ≤ (s - 1) * ((i : ℝ) + x + 1) ^ (-s) :=
      mul_nonneg (by linarith only [hs]) (Real.rpow_nonneg (by linarith only [i0, hx]) _)
    exact this.trans h

theorem le_hz {s x : ℝ} (hs : 1 < s) (hx : 0 < x) : x ^ (1 - s) / (s - 1) ≤ hz s x := by
  rw [div_le_iff₀ (by linarith only [hs])]
  refine hasSum_le (fun i => ?_) (tele hs hx) ((FloatLib.Numerics.hasSum_zeta hs hx).mul_right (s - 1))
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h := (step_bounds hs (show 0 < (i : ℝ) + x by linarith only [i0, hx])).2
  linarith only [h]

theorem hz_split {s x : ℝ} (hs : 1 < s) (hx : 0 < x) : hz s x = x ^ (-s) + hz s (x + 1) := by
  have := FloatLib.Numerics.zeta_eq_sum_add hs hx 1
  simpa using this

theorem hz_le {s x : ℝ} (hs : 1 < s) (hx : 0 < x) : hz s x ≤ x ^ (-s) + x ^ (1 - s) / (s - 1) := by
  rw [hz_split hs hx]
  refine add_le_add_right ?_ _
  rw [le_div_iff₀ (by linarith only [hs])]
  refine hasSum_le (fun i => ?_) ((FloatLib.Numerics.hasSum_zeta hs (show 0 < x + 1 by linarith only [hx])).mul_right (s - 1))
    (tele hs hx)
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h := (step_bounds hs (show 0 < (i : ℝ) + x by linarith only [i0, hx])).1
  rw [show (i : ℝ) + (x + 1) = i + x + 1 by ring]
  linarith only [h]

theorem hz_pos {s x : ℝ} (hs : 1 < s) (hx : 0 < x) : 0 < hz s x := FloatLib.Numerics.zeta_pos hs hx

end Mathri.Special.Zeta
