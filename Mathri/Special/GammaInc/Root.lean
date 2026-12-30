/-
What the two kinds of pieces (`Mathri.Special.GammaInc.Centre`, `Mathri.Special.GammaInc.Tail`) need to compare a polynomial
with `g(λ) = |λ-1|/√(2φ(λ))`: a square root from its square (`root_near`), a lower bound of a polynomial (`plow`), and
the logarithm by its series at `1` and by that of `atanh`.
-/
module

public import Mathri.Real.ListPoly
public import Mathri.Real.PieceBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.Real Finset

/-- `p ≈ g` from `p²·h ≈ g²·h`. -/
theorem root_near {p g h d h0 p0 : ℝ} (hg : 0 ≤ g) (hp0 : 0 < p0) (hp : p0 ≤ p) (hh0 : 0 < h0) (hh : h0 ≤ h)
    (hd : |p ^ 2 * h - g ^ 2 * h| ≤ d) : |p - g| ≤ d / (h0 * p0) := by
  have h1 : p0 ≤ p + g := by linarith only [hp, hg]
  have h2 : h0 * p0 ≤ h * (p + g) := mul_le_mul hh h1 hp0.le (hh0.le.trans hh)
  have h3 : 0 < h0 * p0 := mul_pos hh0 hp0
  rw [le_div_iff₀ h3]
  have e : p ^ 2 * h - g ^ 2 * h = (p - g) * (h * (p + g)) := by ring
  rw [e, abs_mul, abs_of_pos (h3.trans_le h2)] at hd
  exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans hd

/-- A lower bound on `[-r, r]`, from `m` pieces and a value `c` near the middle. -/
def plow (p : List ℚ) (c r : ℚ) (m : ℕ) : ℚ := c - pbnd (padd p [-c]) (-r) (2 * r / m) m

theorem plow_le {p : List ℚ} {c r : ℚ} {m : ℕ} (hr : 0 ≤ r) (hm : 0 < m) {v : ℝ} (hv : |v| ≤ r) :
    (plow p c r m : ℝ) ≤ pv p v := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := abs_pv_le_pbnd (padd p [-c]) (w := 2 * r / m) (by positivity) m (-r) (s := v) (by push_cast; exact h1)
    (by push_cast; rw [mul_div_cancel₀ _ hm'.ne']; linarith only [h2])
  rw [pv_padd] at h
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at h
  push_cast at h
  unfold plow
  push_cast
  linarith only [neg_abs_le (pv p v + -(c : ℝ)), h]

/-- The coefficients of `log (1 + t)` from `t` on: `n` terms. -/
def logT (n : ℕ) : List ℚ := (List.range n).map fun i : ℕ => (-1) ^ i / ((i : ℚ) + 1)

theorem log1p_near (n : ℕ) {t r : ℝ} (ht : |t| ≤ r) (hr : r < 1) :
    |Real.log (1 + t) - t * pv (logT n) t| ≤ r ^ (n + 1) / (1 - r) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith only [ht, hr]) n
  rw [sub_neg_eq_add, abs_neg] at h
  have e : ∑ i ∈ range n, (-t) ^ (i + 1) / ((i : ℝ) + 1) = -(t * pv (logT n) t) := by
    unfold logT
    rw [pv_map_range, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [neg_pow, pow_succ, pow_succ]
    ring
  rw [e, neg_add_eq_sub] at h
  refine h.trans ?_
  have t0 : 0 ≤ |t| := abs_nonneg t
  exact div_le_div₀ (pow_nonneg (t0.trans ht) _) (pow_le_pow_left₀ t0 ht _) (by linarith only [hr]) (by linarith only [ht])

/-- `A(w) = (log((1+w)/(1-w)) - 2w)/(2w³) = 1/3 + w²/5 + …`. -/
noncomputable def atA (w : ℝ) : ℝ := (Real.log (1 + w) - Real.log (1 - w) - 2 * w) / (2 * w ^ 3)

theorem log_atA {w : ℝ} (h : w ≠ 0) : Real.log (1 + w) - Real.log (1 - w) = 2 * w + 2 * w ^ 3 * atA w := by
  unfold atA; field_simp; ring

/-- The `n` first coefficients of `A` in `w²`. -/
def atT (n : ℕ) : List ℚ := (List.range n).map fun i : ℕ => 1 / (2 * (i : ℚ) + 3)

theorem atA_near (n : ℕ) {w r : ℝ} (h0 : w ≠ 0) (hw : |w| ≤ r) (hr : r < 1) :
    |atA w - pv (atT n) (w ^ 2)| ≤ (r ^ 2) ^ n / (1 - r ^ 2) := by
  have a0 := abs_nonneg w
  have hw1 : |w| < 1 := hw.trans_lt hr
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hw1
  have hw2 : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith only [hw1, a0]
  have w20 : 0 < w ^ 2 := by positivity
  -- the terms from the second on, divided by `2w³`
  have hs2 : HasSum (fun i : ℕ => 1 / (2 * (i : ℝ) + 3) * (w ^ 2) ^ i) (atA w) := by
    have h1 := (hasSum_nat_add_iff' 1).2 hs
    have h2 := h1.div_const (2 * w ^ 3)
    simp only [sum_range_one] at h2
    unfold atA
    convert h2 using 1
    · funext i
      push_cast
      field_simp
      ring
    · norm_num
  have b := norm_sub_le_of_geometric_bound_of_hasSum (C := 1) hw2 (fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith only [this]) hs2 n
  have e : ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 3) * (w ^ 2) ^ i = pv (atT n) (w ^ 2) := by
    unfold atT; rw [pv_map_range]; exact sum_congr rfl fun i _ => by push_cast; ring
  rw [e, Real.norm_eq_abs, abs_sub_comm, one_mul] at b
  have hr2 : w ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; gcongr
  have r1 : r ^ 2 < 1 := by nlinarith only [hr, a0, hw]
  refine b.trans ?_
  gcongr

end Mathri.Special.GammaInc
