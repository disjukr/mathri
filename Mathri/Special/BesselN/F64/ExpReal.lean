/-
Real numbers for the program below the transition: what its region gives for `r`, `w`, `g` and `η` (`Rg`), and `x` far below `n` (`eta_far`).
-/
module

public import Mathri.Special.BesselN.F64.Border
public import Mathri.Special.BesselN.F64.ExpBudget
import Mathri.Special.BesselN.F32.ExpArg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Border (Ph)

/-- What the region gives. -/
structure Rg (n : ℕ) (x : ℝ) : Prop where
  xn : x < n
  r0 : 69 / 5 ≤ rE n x
  rn : rE n x ≤ n
  rs : rE n x ^ 2 = (n : ℝ) ^ 2 - x ^ 2
  g : gE n x ≤ 1 / 10
  r₁ : 510 * gE n x ^ 2 < 5 * wE n x + 1
  r₂ : 255 * (gE n x ^ 2 * wE n x ^ 3) < 1
  X1 : 1 ≤ (n + rE n x) / x
  η0 : 0 ≤ etaE n x
  pe : (n : ℝ) * Real.log ((n + rE n x) / x) = etaE n x + rE n x
  np : (n : ℝ) ≤ 2 ^ 14 * (etaE n x + rE n x)
  ηs : rE n x ≤ 159 / 10 → etaE n x ≤ 290

theorem rg {n : ℕ} (hn : 16 ≤ n) (n1 : n ≤ 2 ^ 31) {x : ℝ} (x0 : 0 < x) (xn : x < n) (h : n ^ 6 * 510 < Ph n x) : Rg n x := by
  have nr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have nr1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast n1
  have rp := rE_pos x0 xn
  have rs := rE_sq x0 xn
  have g := (Border.below hn x0 xn h).2
  have h' := h
  rw [Ph, ← rs] at h'
  have r0 := r_ge nr rp h'
  have we := wE_eq x0 xn
  have ge : gE n x = (n : ℝ) ^ 2 / rE n x ^ 3 := rfl
  have η : etaE n x = n * (Real.log (n + rE n x) - Real.log x) - rE n x := rfl
  have E0 := F32.etaE_nn x0 xn
  have g0 := gE_pos x0 xn
  have w0 := wE_pos x0 xn
  have id := wgr x0 xn
  suffices q : (69 / 5 ≤ rE n x ∧ rE n x ≤ n) ∧ 510 * gE n x ^ 2 < 5 * wE n x + 1 ∧ 255 * (gE n x ^ 2 * wE n x ^ 3) < 1 ∧ 1 ≤ (n + rE n x) / x ∧ 0 ≤ etaE n x ∧
      (n : ℝ) * Real.log ((n + rE n x) / x) = etaE n x + rE n x ∧ (n : ℝ) ≤ 2 ^ 14 * (etaE n x + rE n x) ∧ (rE n x ≤ 159 / 10 → etaE n x ≤ 290) from
    ⟨xn, q.1.1, q.1.2, rs, g, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2⟩
  generalize gE n x = G at *
  generalize wE n x = w at *
  generalize etaE n x = E at *
  generalize rE n x = r at *
  have n0 : (0 : ℝ) < n := by linarith only [nr]
  have rn : r ≤ n := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) n0.le ?_
    rw [rs]; linarith only [sq_nonneg x]
  have pe : (n : ℝ) * Real.log ((n + r) / x) = E + r := by rw [η, Real.log_div (by positivity) x0.ne']; ring
  have X1 : 1 ≤ (n + r) / x := by rw [le_div_iff₀ x0]; linarith only [xn, rp]
  have X0 : 0 < (n + r) / x := by linarith only [X1]
  -- `n - x ≤ r`
  have nx : n - x ≤ r := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) rp.le ?_
    have := mul_pos x0 (sub_pos.2 xn)
    rw [rs]; linarith only [this]
  refine ⟨⟨r0, rn⟩, ?_, ?_, X1, ?_, pe, ?_, ?_⟩
  · rw [ge, we, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : (5 * (r ^ 2 / (n : ℝ) ^ 2) + 1) * (r ^ 3) ^ 2 = (r ^ 2) ^ 3 * (5 * r ^ 2 + n ^ 2) / n ^ 2 := by field_simp
    rw [this, lt_div_iff₀ (by positivity)]; linarith only [h']
  · have : G ^ 2 * w ^ 3 = 1 / n ^ 2 := by rw [ge, we]; field_simp
    rw [this, ← mul_div_assoc, div_lt_one₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) nr 2
    norm_num at this ⊢; linarith only [this]
  · exact E0
  · by_contra c
    have c := not_le.1 c
    have c : 2 ^ 14 * r < n := by linarith only [c, E0]
    have a := pow_lt_pow_left₀ c (by positivity) (n := 6) (by norm_num)
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le rn 2) (by positivity : 0 ≤ 5 * (r ^ 2) ^ 3)
    have d := pow_le_pow_left₀ n0.le nr1 2
    have e : (n : ℝ) ^ 6 = n ^ 2 * (n ^ 2 * n ^ 2) := by ring
    have n2 : (0 : ℝ) < n ^ 2 := by positivity
    have k : 85 * ((n : ℝ) ^ 2 * n ^ 2) < r ^ 6 := by
      refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ 6 * n ^ 2)
      rw [e] at h'; linarith only [h', b]
    have f := mul_le_mul_of_nonneg_right d (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * n ^ 2)
    rw [mul_pow, e] at a
    have m : (0 : ℝ) < (n : ℝ) ^ 2 * n ^ 2 := by positivity
    norm_num at a f
    linarith only [a, k, f, m]
  · intro hr
    have n9 : (n : ℝ) ≤ 9 * x := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      have a := pow_le_pow_left₀ rp.le hr 2
      have b := pow_le_pow_left₀ (by norm_num) nr 2
      norm_num at a b
      rw [mul_pow, show x ^ 2 = (n : ℝ) ^ 2 - r ^ 2 by rw [rs]; ring]; linarith only [a, b]
    have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos X0) n0.le
    rw [pe] at a
    have b : (n + r) / x - 1 ≤ 2 * r / x := by rw [sub_le_iff_le_add, div_add_one x0.ne', div_le_div_iff_of_pos_right x0]; linarith only [nx]
    have c := mul_le_mul_of_nonneg_left b n0.le
    have d : n * (2 * r / x) ≤ 18 * r := by rw [← mul_div_assoc, div_le_iff₀ x0]; linarith only [mul_le_mul_of_nonneg_right n9 rp.le]
    linarith only [a, c, d, hr]

/-- Far below `n`: `η ≥ 760`. -/
theorem eta_far {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (h : x ≤ 1 / 2 ^ 75) : 760 ≤ etaE n x := by
  have nr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith only [nr]
  have xn : x < n := by linarith only [h, nr, (by norm_num : (1 : ℝ) / 2 ^ 75 ≤ 1)]
  have rp := rE_pos x0 xn
  have rn : rE n x ≤ n := Real.sqrt_le_iff.2 ⟨n0.le, by linarith only [sq_nonneg x]⟩
  have a : Real.log (2 ^ 79) ≤ Real.log ((n + rE n x) / x) := by
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ x0]
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2 ^ 79)
    norm_num at this ⊢; linarith only [this, nr, rp]
  rw [Real.log_pow, Real.log_div (by positivity) x0.ne'] at a
  push_cast at a
  have l2 := Real.log_two_gt_d9
  have b := mul_le_mul_of_nonneg_left (by linarith only [a, l2] : (54 : ℝ) ≤ Real.log (n + rE n x) - Real.log x) n0.le
  rw [etaE]; linarith only [b, rn, nr]

/-- The region at `2^-75`. -/
theorem ph_far {n : ℕ} (hn : 16 ≤ n) : (n : ℝ) ^ 6 * 510 < Ph n (1 / 2 ^ 75) := by
  have nr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have a := pow_le_pow_left₀ (by norm_num) nr 2
  have t : ((1 : ℝ) / 2 ^ 75) ^ 2 ≤ 1 := by norm_num
  norm_num at a
  have b : (n : ℝ) ^ 2 * (99 / 100) ≤ n ^ 2 - (1 / 2 ^ 75) ^ 2 := by linarith only [a, t]
  rw [Ph]
  have c := pow_le_pow_left₀ (by positivity) b 3
  have d := mul_le_mul c (by linarith only [b] : (n : ℝ) ^ 2 * (594 / 100) ≤ 5 * (n ^ 2 - (1 / 2 ^ 75) ^ 2) + n ^ 2) (by positivity)
    (pow_nonneg (le_trans (by positivity) b) 3)
  refine lt_of_lt_of_le ?_ d
  have e := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6)
  have f : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
  rw [show ((n : ℝ) ^ 2 * (99 / 100)) ^ 3 * (n ^ 2 * (594 / 100)) = (n : ℝ) ^ 6 * n ^ 2 * ((99 / 100) ^ 3 * (594 / 100)) by ring]
  norm_num at e ⊢; linarith only [e, f]

end Mathri.Special.BesselN.F64
