/-
The Euler–Maclaurin formula of `ζ(s)` for every real `s > 1 - 2k`, `s ≠ 1`, by analytic continuation:

    ζ(s) = Σ_{n<N} n^-s + N^(1-s)/(s-1) + N^-s/2 + Σ_{j<2k-1} B_{j+2}/(j+2)!·(s)_{j+1}·N^(-s-j-1) - R(s),
    R(s) = (s)_{2k}/(2k)!·∫_N^∞ B_{2k}({t})·t^(-s-2k) dt

(`zeta_eq_em`). For `s > 1` it is the limit of FloatLib's finite formula. `R` is a Mellin transform at
`1 - s - 2k`, so it is differentiable for `Re s > 1 - 2k`, and `(s - 1)·ζ(s)` is entire: the identity
theorem carries the formula to the half plane. The bound (`zeta_em_le`) is that of the Bernoulli
polynomials (`FloatLib.Numerics.abs_bernoulliFun_two_mul_le`).
-/
module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import FloatLib.Numerics.SpecialFunctions.Zeta
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace Mathri.Special.RiemannZeta

open MeasureTheory Set Filter Finset FloatLib.Numerics
open scoped Nat Topology

/-- `ζ(s)` at a real `s`. -/
noncomputable def zetaR (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

/-- The rising product `s(s+1)…(s+j-1)`. -/
noncomputable def rise (s : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (s + (i : ℝ))

/-- The derivatives of `t^-s`. -/
private noncomputable def ker (s : ℝ) (j : ℕ) (t : ℝ) : ℝ := (-1) ^ j * rise s j * t ^ (-s - (j : ℝ))

private theorem hasDerivAt_ker (s : ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (ker s j) (ker s (j + 1) t) t := by
  have h := (Real.hasDerivAt_rpow_const (p := -s - (j : ℝ)) (Or.inl ht.ne')).const_mul
    ((-1 : ℝ) ^ j * rise s j)
  have e : (-1 : ℝ) ^ j * rise s j * ((-s - (j : ℝ)) * t ^ (-s - (j : ℝ) - 1)) = ker s (j + 1) t := by
    have e1 : -s - ((j + 1 : ℕ) : ℝ) = -s - (j : ℝ) - 1 := by push_cast; ring
    rw [ker, e1, rise, rise, prod_range_succ, pow_succ]; ring
  rw [e] at h; exact h

/-- The periodic Bernoulli polynomial of degree `2k`. -/
private noncomputable def bp (k : ℕ) (t : ℝ) : ℝ := bernoulliFun (2 * k) (Int.fract t)

private theorem bp_le {k : ℕ} (hk : k ≠ 0) (t : ℝ) :
    |bp k t| ≤ 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) :=
  abs_bernoulliFun_two_mul_le hk ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

private theorem bp_meas (k : ℕ) : Measurable (bp k) := by
  have : Continuous (bernoulliFun (2 * k)) := by unfold bernoulliFun; fun_prop
  exact this.measurable.comp measurable_fract

private theorem ker_int {s : ℝ} {k N : ℕ} (hk : k ≠ 0) (hN : 0 < N) (hs : 1 - 2 * (k : ℝ) < s) :
    IntegrableOn (fun t : ℝ => t ^ (-s - ((2 * k : ℕ) : ℝ)) * bp k t) (Ioi (N : ℝ)) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -s - ((2 * k : ℕ) : ℝ)) (by push_cast; linarith)
    (by exact_mod_cast hN : (0 : ℝ) < N)
  refine h.mul_bdd (c := 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k))
    (bp_meas k).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]; exact bp_le hk t

/-- The remainder's integral. -/
noncomputable def emInt (N k : ℕ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (N : ℝ), t ^ (-s - ((2 * k : ℕ) : ℝ)) * bernoulliFun (2 * k) (Int.fract t)

private theorem rem_eq (s : ℝ) (N L k : ℕ) (hN : 0 < N) :
    remainder (ker s) N L (2 * k) =
      rise s (2 * k) * ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), t ^ (-s - ((2 * k : ℕ) : ℝ)) * bp k t := by
  have hii : ∀ i < L, IntervalIntegrable (fun t : ℝ => t ^ (-s - ((2 * k : ℕ) : ℝ)) * bp k t) volume
      ((N + i : ℕ) : ℝ) ((N + (i + 1) : ℕ) : ℝ) := by
    intro i _
    have h1 : (0 : ℝ) < ((N + i : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hN i
    have hle : ((N + i : ℕ) : ℝ) ≤ ((N + (i + 1) : ℕ) : ℝ) := by push_cast; linarith
    have hc : IntervalIntegrable (fun t : ℝ => t ^ (-s - ((2 * k : ℕ) : ℝ))) volume
        ((N + i : ℕ) : ℝ) ((N + (i + 1) : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (h1.trans_le ht.1).ne')).continuousWithinAt
    have hb : Continuous (bernoulliFun (2 * k)) := by unfold bernoulliFun; fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb.continuousOn
    rw [intervalIntegrable_iff] at hc ⊢
    exact hc.mul_bdd (c := C) (bp_meas k).aestronglyMeasurable (Eventually.of_forall fun t =>
      hC _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => ((N + i : ℕ) : ℝ))
    (n := L) hii
  simp only [Nat.add_zero] at hadj
  rw [remainder, ← hadj, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hend : ((N + i : ℕ) : ℝ) + 1 = ((N + (i + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [← hend, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ ((N + i : ℕ) : ℝ) + 1 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t ht hmem
  rw [uIoc_of_le (by linarith)] at hmem
  have hfl : Int.fract t = t - ((N + i : ℕ) : ℝ) := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hmem.1], ?_, ((N + i : ℕ) : ℤ), by push_cast; ring⟩
    have := lt_of_le_of_ne hmem.2 ht; linarith
  unfold ker bp
  rw [hfl, pow_mul]; norm_num; ring

/-- The corrections of the formula at `N`, over `N^-s`. -/
noncomputable def emCorr (N k : ℕ) (s : ℝ) : ℝ :=
  1 / 2 + ∑ j ∈ range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) * rise s (j + 1) / (N : ℝ) ^ (j + 1)

/-- **The formula for `s > 1`**, the limit of the finite one. -/
private theorem em_gt {s : ℝ} (hs : 1 < s) {N k : ℕ} (hN : 0 < N) (hk : k ≠ 0) :
    FloatLib.Numerics.zeta s N = (N : ℝ) ^ (1 - s) / (s - 1) + (N : ℝ) ^ (-s) * emCorr N k s -
      rise s (2 * k) / ((2 * k)! : ℝ) * emInt N k s := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hks : 1 - 2 * (k : ℝ) < s := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hS := (hasSum_zeta hs hNR).tendsto_sum_nat
  -- the end terms vanish
  have hend : ∀ p : ℝ, p < 0 → Tendsto (fun L : ℕ => (((N + L : ℕ) : ℝ)) ^ p) atTop (𝓝 0) := by
    intro p hp
    have h1 : Tendsto (fun L : ℕ => (((N + L : ℕ) : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun L => Nat.le_add_left L N) tendsto_id)
    have h2 := tendsto_rpow_neg_atTop (y := -p) (by linarith)
    rw [neg_neg] at h2
    exact h2.comp h1
  have hI : Tendsto (fun L : ℕ => ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ),
      t ^ (-s - ((2 * k : ℕ) : ℝ)) * bp k t) atTop (𝓝 (emInt N k s)) :=
    intervalIntegral_tendsto_integral_Ioi _ (ker_int hk hN hks)
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun L => Nat.le_add_left L N) tendsto_id))
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have hfin : ∀ L : ℕ, ∑ i ∈ range L, ((i : ℝ) + N) ^ (-s) =
      ((N : ℝ) ^ (1 - s) - ((N + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) +
      ((N : ℝ) ^ (-s) - ((N + L : ℕ) : ℝ) ^ (-s)) / 2 +
      (∑ j ∈ range (2 * k - 1), (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
        (ker s (j + 1) ((N + L : ℕ) : ℝ) - ker s (j + 1) N)) -
      1 / ((2 * k)! : ℝ) * (rise s (2 * k) *
        ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), t ^ (-s - ((2 * k : ℕ) : ℝ)) * bp k t) := by
    intro L
    have h := sum_eq_integral_add (F := ker s) N L (2 * k - 1) fun j t ht =>
      hasDerivAt_ker s (hNR.trans_le ht.1) j
    have hk0 : ∀ t : ℝ, ker s 0 t = t ^ (-s) := fun t => by simp [ker, rise]
    have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := Odd.neg_one_pow (by rw [hm]; exact ⟨k - 1, by omega⟩)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, rem_eq s N L k hN, hodd] at h
    simp only [hk0] at h
    have hint : ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), t ^ (-s) =
        ((N : ℝ) ^ (1 - s) - ((N + L : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      have hle : (N : ℝ) ≤ ((N + L : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
      rw [integral_rpow (Or.inr ⟨by linarith, by
        rw [uIcc_of_le hle]; intro h0; exact absurd h0.1 (not_le.2 hNR)⟩)]
      have : s - 1 ≠ 0 := by linarith
      have h2 : -s + 1 ≠ 0 := by intro h0; apply this; linarith
      rw [show -s + 1 = 1 - s by ring] at h2 ⊢
      field_simp; ring
    rw [hint] at h
    have hl : ∑ i ∈ range L, ((i : ℝ) + N) ^ (-s) = ∑ i ∈ range L, (((N + i : ℕ) : ℝ)) ^ (-s) :=
      sum_congr rfl fun i _ => by push_cast; rw [add_comm]
    rw [hl, h]; ring
  have hker : ∀ j, Tendsto (fun L : ℕ => ker s (j + 1) ((N + L : ℕ) : ℝ)) atTop (𝓝 0) := by
    intro j
    have := (hend (-s - ((j + 1 : ℕ) : ℝ)) (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])).const_mul
      ((-1 : ℝ) ^ (j + 1) * rise s (j + 1))
    rw [mul_zero] at this; exact this
  have hlim : Tendsto (fun L : ℕ => ∑ i ∈ range L, ((i : ℝ) + N) ^ (-s)) atTop
      (𝓝 (((N : ℝ) ^ (1 - s) - 0) / (s - 1) + ((N : ℝ) ^ (-s) - 0) / 2 +
        (∑ j ∈ range (2 * k - 1), (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (0 - ker s (j + 1) N)) - 1 / ((2 * k)! : ℝ) * (rise s (2 * k) * emInt N k s))) := by
    simp only [hfin]
    refine Tendsto.sub (Tendsto.add (Tendsto.add ?_ ?_) (tendsto_finsetSum _ fun j _ => ?_)) ?_
    · exact ((tendsto_const_nhds.sub (hend _ (by linarith))).div_const _)
    · exact ((tendsto_const_nhds.sub (hend _ (by linarith))).div_const _)
    · exact ((hker j).sub_const _).const_mul _
    · exact (hI.const_mul _).const_mul _
  rw [tendsto_nhds_unique hS hlim, emCorr, mul_add, mul_sum]
  have hj : ∀ j ∈ range (2 * k - 1), (-1 : ℝ) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
      (0 - ker s (j + 1) N) = (N : ℝ) ^ (-s) *
        ((bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) * rise s (j + 1) / (N : ℝ) ^ (j + 1)) := by
    intro j _
    have e1 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [ker, Real.rpow_sub hNR, Real.rpow_natCast, pow_succ]
    linear_combination ((bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) * rise s (j + 1) *
      ((N : ℝ) ^ (-s) / (N : ℝ) ^ (j + 1))) * e1
  rw [sum_congr rfl hj]; ring

/-! ## The continuation -/

/-- The integrand of the remainder as a function whose Mellin transform is taken. -/
private noncomputable def mf (N k : ℕ) (t : ℝ) : ℂ := ((Ioi (N : ℝ)).indicator (bp k) t : ℝ)

private theorem mf_diff {N k : ℕ} (hN : 0 < N) (hk : k ≠ 0) {z : ℂ} (hz : 1 - 2 * (k : ℝ) < z.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin (mf N k) (1 - z - 2 * (k : ℂ))) z := by
  have hb : ∀ t, ‖mf N k t‖ ≤ 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) := by
    intro t
    unfold mf
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases h : t ∈ Ioi (N : ℝ)
    · rw [indicator_of_mem h]; exact bp_le hk t
    · rw [indicator_of_notMem h, abs_zero]; positivity
  have hm : Measurable (mf N k) :=
    Complex.measurable_ofReal.comp ((bp_meas k).indicator measurableSet_Ioi)
  have h : DifferentiableAt ℂ (mellin (mf N k)) (1 - z - 2 * (k : ℂ)) := by
    have hre : (1 - z - 2 * (k : ℂ)).re = 1 - z.re - 2 * (k : ℝ) := by simp
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (1 - z - 2 * (k : ℂ)).re - 1) ?_ ?_ ?_
      ?_ (by linarith)
    · refine LocallyIntegrable.locallyIntegrableOn ?_ _
      refine (locallyIntegrable_const (4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k))).mono
        hm.aestronglyMeasurable (Eventually.of_forall fun t => (hb t).trans (le_abs_self _))
    · refine Asymptotics.IsBigO.of_bound (4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k))
        (Eventually.of_forall fun t => ?_)
      simpa using hb t
    · rw [hre]; linarith
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      have h1 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
      filter_upwards [h1] with t ht
      have : t ∉ Ioi (N : ℝ) := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        intro h; exact absurd (lt_of_le_of_lt this h) (not_lt.2 ht.2.le)
      unfold mf
      rw [indicator_of_notMem this]; simp
  exact DifferentiableAt.comp (g := mellin (mf N k)) (f := fun z : ℂ => 1 - z - 2 * (k : ℂ)) z h (by fun_prop)

private theorem mf_eq {N k : ℕ} (hN : 0 < N) (s : ℝ) :
    mellin (mf N k) (1 - (s : ℂ) - 2 * (k : ℂ)) = (emInt N k s : ℝ) := by
  unfold mellin emInt
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← integral_complex_ofReal, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [mf]
  by_cases h : t ∈ Ioi (N : ℝ)
  · have h0 : (0 : ℝ) < t := hNR.trans h
    rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h0), indicator_of_mem h, indicator_of_mem h]
    have e : (1 - (s : ℂ) - 2 * (k : ℂ) - 1) = ((-s - ((2 * k : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow h0.le, smul_eq_mul, ← Complex.ofReal_mul]; rfl
  · rw [indicator_of_notMem h]
    refine indicator_apply_eq_zero.2 fun _ => ?_
    rw [indicator_of_notMem h, Complex.ofReal_zero, smul_zero]

/-- The formula times `s - 1`, on complex numbers. -/
private noncomputable def emC (N k : ℕ) (z : ℂ) : ℂ :=
  (z - 1) * (∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℂ) ^ (-z) +
    (N : ℂ) ^ (-z) * (1 / 2 + ∑ j ∈ range (2 * k - 1), ((bernoulli (j + 2) : ℚ) : ℂ) / ((j + 2)! : ℂ) *
      (∏ i ∈ range (j + 1), (z + (i : ℂ))) / (N : ℂ) ^ (j + 1)) -
    (∏ i ∈ range (2 * k), (z + (i : ℂ))) / ((2 * k)! : ℂ) * mellin (mf N k) (1 - z - 2 * (k : ℂ))) +
  (N : ℂ) ^ (1 - z)

private theorem emC_diff {N k : ℕ} (hN : 0 < N) (hk : k ≠ 0) {z : ℂ} (hz : 1 - 2 * (k : ℝ) < z.re) :
    DifferentiableAt ℂ (emC N k) z := by
  have h1 := mf_diff hN hk hz
  have hp : ∀ n : ℕ, 0 < n → DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) z := fun n hn =>
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn.ne'))
  have hp2 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (1 - z)) z :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hN.ne'))
  have h2 := hp N hN
  have h3 : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℂ) ^ (-z)) z :=
    DifferentiableAt.fun_sum fun n _ => hp (n + 1) n.succ_pos
  have h4 : ∀ m : ℕ, DifferentiableAt ℂ (fun z : ℂ => ∏ i ∈ range m, (z + (i : ℂ))) z := fun m =>
    by fun_prop
  have h5 : DifferentiableAt ℂ (fun z : ℂ => ∑ j ∈ range (2 * k - 1),
      ((bernoulli (j + 2) : ℚ) : ℂ) / ((j + 2)! : ℂ) *
        (∏ i ∈ range (j + 1), (z + (i : ℂ))) / (N : ℂ) ^ (j + 1)) z :=
    DifferentiableAt.fun_sum fun j _ => ((h4 (j + 1)).const_mul _).div_const _
  unfold emC
  exact (((differentiableAt_id.sub_const 1).mul ((h3.add (h2.mul (h5.const_add _))).sub
    (((h4 (2 * k)).div_const _).mul h1))).add hp2)

private theorem emC_ofReal {N k : ℕ} (hN : 0 < N) (s : ℝ) :
    emC N k (s : ℂ) = (((s - 1) * (∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-s) +
      (N : ℝ) ^ (-s) * emCorr N k s - rise s (2 * k) / ((2 * k)! : ℝ) * emInt N k s) +
      (N : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
  have hp : ∀ (n : ℕ) (p : ℝ), (((n : ℝ) ^ p : ℝ) : ℂ) = (n : ℂ) ^ (p : ℂ) := fun n p => by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  unfold emC emCorr rise
  rw [mf_eq hN]
  push_cast [hp]
  have e : ∀ n : ℕ, (((n : ℝ) + 1) ^ (-s) : ℝ) = (((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) := fun n => by push_cast; rfl
  simp only [e, hp]
  push_cast
  ring

/-- **The formula for every real `s > 1 - 2k`.** -/
theorem zeta_eq_em {s : ℝ} {N k : ℕ} (hN : 0 < N) (hk : k ≠ 0) (hs : 1 - 2 * (k : ℝ) < s) (h1 : s ≠ 1) :
    zetaR s = ∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-s) + (N : ℝ) ^ (1 - s) / (s - 1) +
      (N : ℝ) ^ (-s) * emCorr N k s - rise s (2 * k) / ((2 * k)! : ℝ) * emInt N k s := by
  set U : Set ℂ := {z | 1 - 2 * (k : ℝ) < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hA : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUo
  have hB : AnalyticOnNhd ℂ (emC N k) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (emC_diff hN hk hz).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 1 < x → riemannZeta₁ (x : ℂ) = emC N k (x : ℂ) := by
    intro x hx
    have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
    have hx0 : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hx1
    have hzr : riemannZeta (x : ℂ) = ((FloatLib.Numerics.zeta x 1 : ℝ) : ℂ) := by
      rw [zeta_one_eq_riemannZeta hx]
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]; exact riemannZeta_im_eq_zero_of_one_lt hx
    have h2 : riemannZeta₁ (x : ℂ) = ((x : ℂ) - 1) * riemannZeta x := by
      rw [riemannZeta_eq_inv_sub_mul hx1]; field_simp
    have h3 := zeta_eq_sum_add hx one_pos (N - 1)
    have h4 : (1 : ℝ) + ((N - 1 : ℕ) : ℝ) = N := by rw [Nat.cast_sub hN]; push_cast; ring
    rw [h4, em_gt hx hN hk] at h3
    rw [h2, hzr, h3, emC_ofReal hN]
    have hx0' : x - 1 ≠ 0 := by linarith
    have e : ∑ i ∈ range (N - 1), ((i : ℝ) + 1) ^ (-x) = ∑ i ∈ range (N - 1), ((i + 1 : ℕ) : ℝ) ^ (-x) :=
      sum_congr rfl fun i _ => by push_cast; rfl
    rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    field_simp; ring
  have h2U : (2 : ℂ) ∈ U := by simp only [hU, mem_ofPred_eq]; norm_num; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₁ z = emC N k z := by
    have ht : Tendsto (fun n : ℕ => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
        rw [add_zero] at this
        exact (Complex.continuous_ofReal.tendsto 2).comp this
      · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have : (2 + 1 / ((n : ℝ) + 1) : ℝ) = 2 := by exact_mod_cast h
        linarith
    refine ht.frequently (Frequently.of_forall fun n => hreal _ ?_)
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have key := hA.eqOn_of_preconnected_of_frequently_eq hB hUc h2U hfreq
    (show (s : ℂ) ∈ U by simpa [hU] using hs)
  have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast h1
  have h0 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have h5 : riemannZeta (s : ℂ) = (((s - 1)⁻¹ * ((s - 1) * (∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-s) +
      (N : ℝ) ^ (-s) * emCorr N k s - rise s (2 * k) / ((2 * k)! : ℝ) * emInt N k s) +
      (N : ℝ) ^ (1 - s)) : ℝ) : ℂ) := by
    rw [riemannZeta_eq_inv_sub_mul hs1, key, emC_ofReal hN]; push_cast; ring
  rw [zetaR, h5, Complex.ofReal_re]
  field_simp; ring

/-- **The formula with its bound.** -/
theorem zeta_em_le {s : ℝ} {N k : ℕ} (hN : 0 < N) (hk : k ≠ 0) (hs : 1 - 2 * (k : ℝ) < s) (h1 : s ≠ 1) :
    |zetaR s - (∑ n ∈ range (N - 1), ((n + 1 : ℕ) : ℝ) ^ (-s) + (N : ℝ) ^ (1 - s) / (s - 1) +
      (N : ℝ) ^ (-s) * emCorr N k s)| ≤
      4 / (2 * Real.pi) ^ (2 * k) * |rise s (2 * k)| * ((N : ℝ) ^ (1 - s - 2 * (k : ℝ)) / (s + 2 * k - 1)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [zeta_eq_em hN hk hs h1]
  have hint := integral_Ioi_rpow_of_lt (a := -s - ((2 * k : ℕ) : ℝ)) (by push_cast; linarith) hNR
  have hb : |emInt N k s| ≤ 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
      ((N : ℝ) ^ (1 - s - 2 * (k : ℝ)) / (s + 2 * k - 1)) := by
    have hi := integrableOn_Ioi_rpow_of_lt (a := -s - ((2 * k : ℕ) : ℝ)) (by push_cast; linarith) hNR
    have h := norm_integral_le_of_norm_le (f := fun t : ℝ => t ^ (-s - ((2 * k : ℕ) : ℝ)) * bp k t)
      (hi.const_mul (4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k)))
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
        have ht0 : (0 : ℝ) < t := hNR.trans ht
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right (bp_le hk t) (Real.rpow_nonneg ht0.le _)))
    rw [integral_const_mul, hint, Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    have e1 : -s - ((2 * k : ℕ) : ℝ) + 1 = 1 - s - 2 * (k : ℝ) := by push_cast; ring
    have e2 : (s + 2 * k - 1 : ℝ) = -(1 - s - 2 * (k : ℝ)) := by ring
    rw [e1, e2, div_neg, neg_div]
  have e : ∀ a b c d : ℝ, a + b + c - d - (a + b + c) = -d := fun a b c d => by ring
  rw [e, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2 * k)! : ℝ))]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  have : ((2 * k)! : ℝ) ≠ 0 := by positivity
  field_simp

end Mathri.Special.RiemannZeta
