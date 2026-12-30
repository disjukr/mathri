/-
`Mathri.Real.lgTM` with the terms of the Hurwitz `ζ(k, c)` summed at `2^-B` instead of `2^-100`
(`zEnclK`, `lgCoefK`, `lgTMK`, `tm_lgTMK`): the Taylor models of `log Γ(c + h) - log Γ(c)` to
`2^-150` and below, for the accurate path of the correctly rounded binary64 `tgamma` and `lgamma`.
The proofs are those of `Mathri/Real/LogGammaTM.lean` with `B` for `100`.
-/
module

public import Mathri.Real.LogGammaTM

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics

/-- The coefficient `(-1)^j ζ(j+2, c)/(j+2)` from its enclosure: midpoint and radius. -/
def lgCoefK (B : ℕ) (c : ℚ) (hc : 0 < c) (n K j : ℕ) : ℚ × ℚ :=
  let z := imid K (zEnclK B c hc n (j + 2))
  ((-1) ^ j * z.1 / (j + 2), z.2 / (j + 2))

/-- The Taylor model of `log Γ(c + h) - log Γ(c)` on `[-r, r]`, from `N` terms of the expansion
and enclosures at precision `n`. -/
def lgTMK (B : ℕ) (c r : ℚ) (hc : 0 < c) (N n K : ℕ) : TMod :=
  let d := imid K (Enclosure.digamma c n)
  let cs := (List.range N).map (lgCoefK B c hc n K)
  ⟨0 :: d.1 :: cs.map Prod.fst,
    r * d.2 + ((List.range N).map fun j => (lgCoefK B c hc n K j).2 * r ^ (j + 2)).sum +
      r ^ (N + 2) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c)⟩

private theorem sum_map_range' (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem tm_lgTMK (B : ℕ) {c r : ℚ} (hc : 0 < c) (hr : 0 ≤ r) (hrc : r < c) (N n K : ℕ) :
    TM r (fun h => Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c))
      (lgTMK B c r hc N n K) := by
  intro h hh
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hrcR : (r : ℝ) < c := by exact_mod_cast hrc
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hexp := abs_logGamma_expand_le hcR hh hrcR N
  -- ψ(c)
  have hpole : ∀ m : ℕ, c ≠ -(m : ℚ) := fun m e => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith
  have hd := abs_sub_imid (K := K) (Enclosure.digamma_spec hpole n).1
  set d := imid K (Enclosure.digamma c n) with hdd
  -- ζ(j+2, c)
  have hzj : ∀ j : ℕ, |(-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)| ≤
      (lgCoefK B c hc n K j).2 := by
    intro j
    have hzz := abs_sub_imid (K := K) (zEnclK_contains B hc n (k := j + 2) (by omega))
    simp only [lgCoefK]
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have e : (-1 : ℝ) ^ j * hz (j + 2) c / (j + 2) -
        (-1) ^ j * ((imid K (zEnclK B c hc n (j + 2))).1 : ℝ) / (j + 2) =
        (-1) ^ j * (hz (j + 2) c - (imid K (zEnclK B c hc n (j + 2))).1) / (j + 2) := by ring
    rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hzz) hj.le
  -- the polynomial
  have hpv : pv (lgTMK B c r hc N n K).p h = (d.1 : ℝ) * h +
      ∑ j ∈ range N, ((lgCoefK B c hc n K j).1 : ℝ) * h ^ (j + 2) := by
    have hs : h * (h * ∑ i ∈ range N, ((lgCoefK B c hc n K i).1 : ℝ) * h ^ i) =
        ∑ i ∈ range N, ((lgCoefK B c hc n K i).1 : ℝ) * h ^ (i + 2) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [lgTMK, pv_cons, List.map_map]
    rw [← hdd]
    have := pv_map_range (fun j => (lgCoefK B c hc n K j).1) h N
    simp only [Function.comp_def] at this ⊢
    rw [this]
    push_cast
    linear_combination hs
  rw [hpv]
  -- the bound
  have hzN : hz (N + 2) c ≤ (zEnclK B c hc n (N + 2)).hi := (zEnclK_contains B hc n (by omega)).2
  have hden : (0 : ℝ) < 1 - r / c := by
    have : (r : ℝ) / c < 1 := (div_lt_one hcR).2 hrcR; linarith
  have hrem : (r : ℝ) ^ (N + 2) * hz (N + 2) c / (1 - r / c) ≤
      (r : ℝ) ^ (N + 2) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN (by positivity)) hden.le
  have hhr : |h| ≤ r := hh
  have t1 : |(FloatLib.Numerics.digamma c - d.1) * h| ≤ r * d.2 := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hhr (by exact_mod_cast hd) (abs_nonneg _) hrR
  have t2 : |∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)) *
      h ^ (j + 2)| ≤ ∑ j ∈ range N, ((lgCoefK B c hc n K j).2 : ℝ) * r ^ (j + 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hzj j) (pow_le_pow_left₀ (abs_nonneg h) hhr _) (by positivity)
      ((abs_nonneg _).trans (hzj j))
  simp only [lgTMK]
  rw [sum_map_range', ← hdd]
  push_cast
  have e : Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      ((d.1 : ℝ) * h + ∑ j ∈ range N, ((lgCoefK B c hc n K j).1 : ℝ) * h ^ (j + 2)) =
      (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2)) +
      (FloatLib.Numerics.digamma c - d.1) * h +
      ∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)) *
        h ^ (j + 2) := by
    simp only [sub_mul, sum_sub_distrib]; ring
  rw [e]
  have t3 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2))
    ((FloatLib.Numerics.digamma c - d.1) * h)
  have t4 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2) +
      (FloatLib.Numerics.digamma c - d.1) * h)
    (∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)) *
      h ^ (j + 2))
  linarith only [t3, t4, t1, t2, hexp, hrem]

end Mathri.Real
