/-
A Taylor model of `log Γ(c + h) - log Γ(c)` on `|h| ≤ r < c`, at a rational `c > 0`, from the
expansion `Mathri.Real.abs_logGamma_expand_le`, FloatLib's enclosure of `ψ(c)` and that of
`ζ(k, c)` (`zEnclK`) at precision `n` (`lgTM`, `tm_lgTM`): the coefficients are the enclosures' midpoints
rounded to multiples of `2^-K`, and the error holds their radii and the remainder of the expansion.
-/
module

public import Mathri.Real.LogGamma
public import Mathri.Real.TaylorModel
public import Mathri.Real.HzEncl
public import FloatLib.Numerics.Enclosure.Special.Digamma

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics

/-- A midpoint of an enclosure, a multiple of `2^-K`, and the radius around it. -/
def imid (K : ℕ) (I : RationalInterval) : ℚ × ℚ :=
  let m := rdK K ((I.lo + I.hi) / 2)
  (m, max (I.hi - m) (m - I.lo))

theorem abs_sub_imid {K : ℕ} {I : RationalInterval} {x : ℝ} (h : I.Contains x) :
    |x - (imid K I).1| ≤ (imid K I).2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [imid]
  push_cast
  rw [abs_le]; constructor
  · have := le_max_right ((I.hi : ℝ) - (rdK K ((I.lo + I.hi) / 2) : ℚ))
      ((rdK K ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith
  · have := le_max_left ((I.hi : ℝ) - (rdK K ((I.lo + I.hi) / 2) : ℚ))
      ((rdK K ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith

theorem rdK_le (K : ℕ) (q : ℚ) : rdK K q ≤ q := by
  unfold rdK
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_rdK_add (K : ℕ) (q : ℚ) : q < rdK K q + 1 / 2 ^ K := by
  unfold rdK
  have h := Int.lt_floor_add_one (q * 2 ^ K)
  have h2 : (0 : ℚ) < 2 ^ K := by positivity
  rw [← add_div, lt_div_iff₀ h2]
  linarith

/-- The shift that carries `c` past `k + 2·(n/5 + 2)`, where the Euler–Maclaurin formula of that
order holds. -/
def zShift (c : ℚ) (n k : ℕ) : ℕ := (⌈(k : ℚ) + 2 * ((n / 5 + 2 : ℕ) : ℚ) - c⌉).toNat

/-- The enclosure of `ζ(k, c)`: the first `S` terms, each rounded down to a multiple of `2^-B`, and
the Euler–Maclaurin formula of the order `n/5 + 2` (45 at most) at `c + S`, from the literal list of
its coefficients (`tailL`): FloatLib's enclosure computes the Bernoulli numbers anew. -/
def zEnclK (B : ℕ) (c : ℚ) (_ : 0 < c) (n k : ℕ) : RationalInterval :=
  let S := zShift c n k
  let s := (sumT B c.den k c.num.toNat S : ℚ) / 2 ^ B
  let N := min (n / 5 + 2) 45
  let t := rdK B (tailL (bernT.take N) k (c + S))
  let e : ℚ := 4 / 6 ^ (2 * N)
  ⟨s + t - e, s + S / 2 ^ B + t + 1 / 2 ^ B + e⟩

theorem zEnclK_contains (B : ℕ) {c : ℚ} (hc : 0 < c) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (zEnclK B c hc n k).Contains (hz k c) := by
  set S := zShift c n k with hSd
  set N := min (n / 5 + 2) 45 with hN
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hC : (k : ℚ) + 2 * N ≤ c + S := by
    have h1 : (k : ℚ) + 2 * ((n / 5 + 2 : ℕ) : ℚ) - c ≤ S := by
      have := Int.self_le_toNat ⌈(k : ℚ) + 2 * ((n / 5 + 2 : ℕ) : ℚ) - c⌉
      exact (Int.le_ceil _).trans (by rw [hSd, zShift]; exact_mod_cast (Int.cast_le (R := ℚ)).2 this)
    have h2 : (N : ℚ) ≤ (n / 5 + 2 : ℕ) := by exact_mod_cast min_le_left _ _
    linarith only [h1, h2]
  have hZ := tailL_spec (N := N) (by omega) (min_le_right _ _) hk hC
  set T := tailL (bernT.take N) k (c + S) with hT
  have hsplit := hz_split hk hcR S
  -- the rounded terms
  have hn : 0 < c.num.toNat := by have := Rat.num_pos.2 hc; omega
  have ec : ((c.num.toNat : ℕ) : ℝ) / c.den = c := by
    rw [Rat.cast_def c]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hc).le
  obtain ⟨s1, s2⟩ := sumT_spec B k c.den_pos hn S
  rw [ec] at s1 s2
  have hB : (0 : ℝ) < 2 ^ B := by positivity
  rw [← div_le_iff₀' hB] at s1
  rw [← le_div_iff₀' hB, add_div] at s2
  have t1 := (Rat.cast_le (K := ℝ)).2 (rdK_le B T)
  have t2 := (Rat.cast_le (K := ℝ)).2 (lt_rdK_add B T).le
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  unfold zEnclK RationalInterval.Contains
  simp only []
  rw [← hSd, ← hN, ← hT]
  push_cast at t2 z1 z2 ⊢
  constructor <;> linarith only [hsplit, s1, s2, t1, t2, z1, z2]

/-- `zEnclK` with the terms at `2^-100`. -/
def zEncl : (c : ℚ) → 0 < c → ℕ → ℕ → RationalInterval := zEnclK 100

theorem zEncl_contains {c : ℚ} (hc : 0 < c) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (zEncl c hc n k).Contains (hz k c) :=
  zEnclK_contains 100 hc n hk

/-- The coefficient `(-1)^j ζ(j+2, c)/(j+2)` from its enclosure: midpoint and radius. -/
def lgCoef (c : ℚ) (hc : 0 < c) (n K j : ℕ) : ℚ × ℚ :=
  let z := imid K (zEncl c hc n (j + 2))
  ((-1) ^ j * z.1 / (j + 2), z.2 / (j + 2))

/-- The Taylor model of `log Γ(c + h) - log Γ(c)` on `[-r, r]`, from `N` terms of the expansion
and enclosures at precision `n`. -/
def lgTM (c r : ℚ) (hc : 0 < c) (N n K : ℕ) : TMod :=
  let d := imid K (Enclosure.digamma c n)
  let cs := (List.range N).map (lgCoef c hc n K)
  ⟨0 :: d.1 :: cs.map Prod.fst,
    r * d.2 + ((List.range N).map fun j => (lgCoef c hc n K j).2 * r ^ (j + 2)).sum +
      r ^ (N + 2) * (zEncl c hc n (N + 2)).hi / (1 - r / c)⟩

private theorem sum_map_range' (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem tm_lgTM {c r : ℚ} (hc : 0 < c) (hr : 0 ≤ r) (hrc : r < c) (N n K : ℕ) :
    TM r (fun h => Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c)) (lgTM c r hc N n K) := by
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
  have hzj : ∀ j : ℕ, |(-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)| ≤
      (lgCoef c hc n K j).2 := by
    intro j
    have hzz := abs_sub_imid (K := K) (zEncl_contains hc n (k := j + 2) (by omega))
    simp only [lgCoef]
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have e : (-1 : ℝ) ^ j * hz (j + 2) c / (j + 2) -
        (-1) ^ j * ((imid K (zEncl c hc n (j + 2))).1 : ℝ) / (j + 2) =
        (-1) ^ j * (hz (j + 2) c - (imid K (zEncl c hc n (j + 2))).1) / (j + 2) := by ring
    rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hzz) hj.le
  -- the polynomial
  have hpv : pv (lgTM c r hc N n K).p h = (d.1 : ℝ) * h +
      ∑ j ∈ range N, ((lgCoef c hc n K j).1 : ℝ) * h ^ (j + 2) := by
    have hs : h * (h * ∑ i ∈ range N, ((lgCoef c hc n K i).1 : ℝ) * h ^ i) =
        ∑ i ∈ range N, ((lgCoef c hc n K i).1 : ℝ) * h ^ (i + 2) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [lgTM, pv_cons, List.map_map]
    rw [← hdd]
    have := pv_map_range (fun j => (lgCoef c hc n K j).1) h N
    simp only [Function.comp_def] at this ⊢
    rw [this]
    push_cast
    linear_combination hs
  rw [hpv]
  -- the bound
  have hzN : hz (N + 2) c ≤ (zEncl c hc n (N + 2)).hi := (zEncl_contains hc n (by omega)).2
  have hden : (0 : ℝ) < 1 - r / c := by
    have : (r : ℝ) / c < 1 := (div_lt_one hcR).2 hrcR; linarith
  have hrem : (r : ℝ) ^ (N + 2) * hz (N + 2) c / (1 - r / c) ≤
      (r : ℝ) ^ (N + 2) * (zEncl c hc n (N + 2)).hi / (1 - r / c) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN (by positivity)) hden.le
  have hhr : |h| ≤ r := hh
  have t1 : |(FloatLib.Numerics.digamma c - d.1) * h| ≤ r * d.2 := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hhr (by exact_mod_cast hd) (abs_nonneg _) hrR
  have t2 : |∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) *
      h ^ (j + 2)| ≤ ∑ j ∈ range N, ((lgCoef c hc n K j).2 : ℝ) * r ^ (j + 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hzj j) (pow_le_pow_left₀ (abs_nonneg h) hhr _) (by positivity)
      ((abs_nonneg _).trans (hzj j))
  simp only [lgTM]
  rw [sum_map_range', ← hdd]
  push_cast
  have e : Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      ((d.1 : ℝ) * h + ∑ j ∈ range N, ((lgCoef c hc n K j).1 : ℝ) * h ^ (j + 2)) =
      (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2)) +
      (FloatLib.Numerics.digamma c - d.1) * h +
      ∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) *
        h ^ (j + 2) := by
    simp only [sub_mul, sum_sub_distrib]; ring
  rw [e]
  have t3 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2))
    ((FloatLib.Numerics.digamma c - d.1) * h)
  have t4 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2) +
      (FloatLib.Numerics.digamma c - d.1) * h)
    (∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) * h ^ (j + 2))
  linarith only [t3, t4, t1, t2, hexp, hrem]

end Mathri.Real
