/-
**The elliptic integral of the third kind** of the characteristic `n` and the parameter `m = k²`, with the sign of C++17,

    Π(n, φ) = ∫₀^φ dθ/((1 - n sin²θ)√(1 - m sin²θ))        (`incP n m φ`),

a principal value where `n sin²θ = 1` on the way: the limit of the integral over `|1 - n sin²θ| ≥ ε`. Where `n sin²θ < 1` it is the
integral (`incP_reg`). Beyond the pole (`incP_pv`), for `0 ≤ m < 1 < n`,

    Π(n, φ) = F(φ) - Π(m/n, φ) + (1/(2p))·log|(Δ cos φ + p sin φ)/(Δ cos φ - p sin φ)|,   p² = (n - 1)(1 - m/n),

as the last term has the derivative `1/(1 - n s²)Δ + 1/(1 - (m/n) s²)Δ - 1/Δ` (`pL_deriv`), and its values at the two ends of the
part left out differ by nothing in the limit.
-/
module

public import Mathri.Special.Real.EllInc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Filter Topology

/-- The integrand. -/
noncomputable def piI (n m θ : ℝ) : ℝ := ((1 - n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹

/-- The integral without the neighbourhoods `|1 - n sin²θ| < ε` of the poles. -/
noncomputable def cutP (n m φ ε : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, if |1 - n * sin θ ^ 2| < ε then 0 else piI n m θ

/-- `Π(n, φ)` of the parameter `m`, a principal value. -/
noncomputable def incP (n m φ : ℝ) : ℝ := limUnder (𝓝[>] (0 : ℝ)) (cutP n m φ)

theorem incP_eq {n m φ I : ℝ} (h : Tendsto (cutP n m φ) (𝓝[>] 0) (𝓝 I)) : incP n m φ = I := h.limUnder_eq

/-- Without a pole the limit is the integral. -/
theorem cutP_reg {n m φ d : ℝ} (d0 : 0 < d) (h : ∀ θ ∈ Set.uIcc 0 φ, d ≤ 1 - n * sin θ ^ 2) :
    Tendsto (cutP n m φ) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..φ, piI n m θ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT d0] with ε hε
  refine (integral_congr fun θ hθ => ?_)
  have := h θ hθ
  rw [ite_eq_right]
  rw [abs_of_pos (by linarith only [this, d0])]
  exact not_lt.2 (hε.2.le.trans this)

/-- Without a pole: the integral. -/
theorem incP_reg {n m φ d : ℝ} (d0 : 0 < d) (h : ∀ θ ∈ Set.uIcc 0 φ, d ≤ 1 - n * sin θ ^ 2) :
    incP n m φ = ∫ θ in (0 : ℝ)..φ, piI n m θ := incP_eq (cutP_reg d0 h)

/-! ## Past the pole -/

variable {n m : ℝ}

/-- `Δ`. -/
noncomputable def dl (m θ : ℝ) : ℝ := √(1 - m * sin θ ^ 2)

/-- `Δ cos θ + p sin θ` and `Δ cos θ - p sin θ`. -/
noncomputable def pU (m p θ : ℝ) : ℝ := dl m θ * cos θ + p * sin θ
noncomputable def pV (m p θ : ℝ) : ℝ := dl m θ * cos θ - p * sin θ

/-- The product of the two. -/
theorem pU_pV (hn : 0 < n) {p : ℝ} (hp : p ^ 2 = (n - 1) * (1 - m / n)) {θ : ℝ} (q : 0 < 1 - m * sin θ ^ 2) :
    pU m p θ * pV m p θ = (1 - n * sin θ ^ 2) * (1 - m / n * sin θ ^ 2) := by
  have s := Real.sq_sqrt q.le
  have c : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
  have e : pU m p θ * pV m p θ = √(1 - m * sin θ ^ 2) ^ 2 * cos θ ^ 2 - p ^ 2 * sin θ ^ 2 := by unfold pU pV dl; ring
  rw [e, s, c, hp]
  field_simp
  ring

/-- The term of the pole. -/
noncomputable def pL (m p θ : ℝ) : ℝ := (log (pU m p θ) - log (pV m p θ)) / (2 * p)

private theorem dc_deriv {θ : ℝ} (q : 0 < 1 - m * sin θ ^ 2) :
    HasDerivAt (fun θ => dl m θ * cos θ) (-(m * sin θ * cos θ ^ 2 / dl m θ) - dl m θ * sin θ) θ := by
  have a : HasDerivAt (fun θ => 1 - m * sin θ ^ 2) (-(m * (2 * sin θ * cos θ))) θ := by
    have := (((hasDerivAt_sin θ).pow 2).const_mul m).const_sub 1
    refine this.congr_deriv ?_
    simp
  have b := (a.sqrt q.ne').mul (hasDerivAt_cos θ)
  refine b.congr_deriv ?_
  have s := Real.sqrt_pos.2 q
  unfold dl
  field_simp
  ring

theorem pL_deriv (hn : 0 < n) {p : ℝ} (p0 : p ≠ 0) (hp : p ^ 2 = (n - 1) * (1 - m / n)) {θ : ℝ}
    (q : 0 < 1 - m * sin θ ^ 2) (hx : 1 - n * sin θ ^ 2 ≠ 0) (hy : 1 - m / n * sin θ ^ 2 ≠ 0) :
    HasDerivAt (pL m p) (piI n m θ + piI (m / n) m θ - (dl m θ)⁻¹) θ := by
  have s0 : 0 < dl m θ := Real.sqrt_pos.2 q
  have s2 : dl m θ ^ 2 = 1 - m * sin θ ^ 2 := Real.sq_sqrt q.le
  have uv := pU_pV hn hp q
  have nz : pU m p θ * pV m p θ ≠ 0 := by rw [uv]; exact mul_ne_zero hx hy
  have u0 := left_ne_zero_of_mul nz
  have v0 := right_ne_zero_of_mul nz
  have d := dc_deriv q
  have ps : HasDerivAt (fun θ => p * sin θ) (p * cos θ) θ := (hasDerivAt_sin θ).const_mul p
  have dU : HasDerivAt (pU m p) _ θ := d.add ps
  have dV : HasDerivAt (pV m p) _ θ := d.sub ps
  refine (((dU.log u0).sub (dV.log v0)).div_const (2 * p)).congr_deriv ?_
  rw [div_sub_div _ _ u0 v0, uv]
  have c : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
  have num : (-(m * sin θ * cos θ ^ 2 / dl m θ) - dl m θ * sin θ + p * cos θ) * pV m p θ -
      pU m p θ * (-(m * sin θ * cos θ ^ 2 / dl m θ) - dl m θ * sin θ - p * cos θ) = 2 * p * ((1 - m * (sin θ ^ 2) ^ 2) / dl m θ) := by
    have : (1 - m * (sin θ ^ 2) ^ 2) / dl m θ = dl m θ * (cos θ ^ 2 + sin θ ^ 2) + m * sin θ ^ 2 * cos θ ^ 2 / dl m θ := by
      rw [eq_comm, ← sub_eq_zero]
      have : dl m θ * (cos θ ^ 2 + sin θ ^ 2) + m * sin θ ^ 2 * cos θ ^ 2 / dl m θ - (1 - m * (sin θ ^ 2) ^ 2) / dl m θ =
        (dl m θ ^ 2 * (cos θ ^ 2 + sin θ ^ 2) + m * sin θ ^ 2 * cos θ ^ 2 - (1 - m * (sin θ ^ 2) ^ 2)) / dl m θ := by
        field_simp
      rw [this, s2, c]; ring
    rw [this]; unfold pU pV; ring
  rw [num]
  unfold piI
  change _ = ((1 - n * sin θ ^ 2) * dl m θ)⁻¹ + ((1 - m / n * sin θ ^ 2) * dl m θ)⁻¹ - (dl m θ)⁻¹
  have k : 1 - m * (sin θ ^ 2) ^ 2 = (1 - n * sin θ ^ 2) + (1 - m / n * sin θ ^ 2) - (1 - n * sin θ ^ 2) * (1 - m / n * sin θ ^ 2) := by
    field_simp; ring
  rw [k]
  generalize 1 - n * sin θ ^ 2 = X at hx ⊢
  generalize 1 - m / n * sin θ ^ 2 = Y at hy ⊢
  have p2 : (2 : ℝ) * p ≠ 0 := mul_ne_zero two_ne_zero p0
  field_simp
  ring

/-- What the angles up to `φ` satisfy. -/
theorem sin_le_of {θ φ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ φ) (hφ : φ ≤ π / 2) : 0 ≤ sin θ ∧ sin θ ^ 2 ≤ sin φ ^ 2 := by
  have p := Real.pi_pos
  have a := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h, hφ, p])
  exact ⟨a, pow_le_pow_left₀ a (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0, p]) hφ h) 2⟩

/-- The ends of the part left out. -/
private noncomputable def tE (n ε : ℝ) : ℝ := arcsin √((1 + ε) / n)

private theorem tE_spec (hn : 1 < n) {ε : ℝ} (h : -1 ≤ ε) (h' : 1 + ε ≤ n) :
    0 ≤ tE n ε ∧ tE n ε ≤ π / 2 ∧ n * sin (tE n ε) ^ 2 = 1 + ε := by
  have n0 : 0 < n := by linarith only [hn]
  have a : 0 ≤ (1 + ε) / n := div_nonneg (by linarith only [h]) n0.le
  have b : (1 + ε) / n ≤ 1 := (div_le_one n0).2 h'
  refine ⟨arcsin_nonneg.2 (Real.sqrt_nonneg _), arcsin_le_pi_div_two _, ?_⟩
  unfold tE
  rw [sin_arcsin (by linarith only [Real.sqrt_nonneg ((1 + ε) / n)]) (Real.sqrt_le_one.2 b), Real.sq_sqrt a, mul_div_cancel₀ _ n0.ne']

/-- Angles in the order of `n sin²`. -/
private theorem ang_le {s t : ℝ} (hn : 1 < n) (t1 : s ≤ π / 2) (t0 : 0 ≤ t) (h : n * sin s ^ 2 < n * sin t ^ 2) : s < t := by
  by_contra c
  have := (sin_le_of t0 (not_lt.1 c) t1).2
  have := mul_le_mul_of_nonneg_left this (by linarith only [hn] : 0 ≤ n)
  linarith only [this, h]

private theorem tE_cont (n : ℝ) : Continuous (tE n) := by unfold tE; fun_prop

/-- What the integrand is without the pole. -/
noncomputable def piH (n m θ : ℝ) : ℝ := piI (m / n) m θ - (dl m θ)⁻¹

section PV

variable {φ p : ℝ}

/-- The data of a principal value. -/
structure PVd (n m p φ : ℝ) : Prop where
  m0 : 0 ≤ m
  mn : m < n
  n1 : 1 < n
  φ0 : 0 ≤ φ
  φ1 : φ ≤ π / 2
  q : 0 < 1 - m * sin φ ^ 2
  p0 : 0 < p
  hp : p ^ 2 = (n - 1) * (1 - m / n)
  x : 1 < n * sin φ ^ 2

variable (h : PVd n m p φ)
include h

private theorem PVd.n0 : 0 < n := by linarith only [h.n1]

private theorem PVd.qa {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) : 0 < 1 - m * sin θ ^ 2 := by
  have := mul_le_mul_of_nonneg_left (sin_le_of h0 h1 h.φ1).2 h.m0
  linarith only [this, h.q]

private theorem PVd.ya (θ : ℝ) : 0 < 1 - m / n * sin θ ^ 2 := by
  have a : m / n < 1 := (div_lt_one h.n0).2 h.mn
  have b := mul_le_mul_of_nonneg_left (sin_sq_le_one θ) (div_nonneg h.m0 h.n0.le)
  linarith only [a, b]

private theorem PVd.piI_cont {k u v : ℝ} (u0 : 0 ≤ u) (v1 : v ≤ φ) (hk : ∀ θ ∈ Set.Icc u v, 1 - k * sin θ ^ 2 ≠ 0) :
    ContinuousOn (piI k m) (Set.Icc u v) := by
  unfold piI
  refine ContinuousOn.inv₀ (by fun_prop) fun θ hθ => mul_ne_zero (hk θ hθ) ?_
  exact (Real.sqrt_pos.2 (h.qa (u0.trans hθ.1) (hθ.2.trans v1))).ne'

private theorem PVd.piH_cont : ContinuousOn (piH n m) (Set.Icc 0 φ) := by
  refine (h.piI_cont le_rfl le_rfl fun θ _ => (h.ya θ).ne').sub ?_
  unfold dl
  exact ContinuousOn.inv₀ (by fun_prop) fun θ hθ => (Real.sqrt_pos.2 (h.qa hθ.1 hθ.2)).ne'

private theorem PVd.piH_int {u v : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (v1 : v ≤ φ) : IntervalIntegrable (piH n m) MeasureTheory.volume u v :=
  (h.piH_cont.mono (by rw [Set.uIcc_of_le uv]; exact Set.Icc_subset_Icc u0 v1)).intervalIntegrable

/-- A part without the pole. -/
private theorem PVd.part {u v : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (v1 : v ≤ φ) (hx : ∀ θ ∈ Set.Icc u v, 1 - n * sin θ ^ 2 ≠ 0) :
    IntervalIntegrable (piI n m) MeasureTheory.volume u v ∧
      ∫ θ in u..v, piI n m θ = pL m p v - pL m p u - ∫ θ in u..v, piH n m θ := by
  have i1 : IntervalIntegrable (piI n m) MeasureTheory.volume u v :=
    ((h.piI_cont u0 v1 hx).mono (by rw [Set.uIcc_of_le uv])).intervalIntegrable
  have i2 := h.piH_int u0 uv v1
  refine ⟨i1, ?_⟩
  have e := integral_eq_sub_of_hasDerivAt (f := pL m p) (f' := fun θ => piI n m θ + piH n m θ) (a := u) (b := v) (fun θ hθ => by
    rw [Set.uIcc_of_le uv] at hθ
    refine (pL_deriv h.n0 h.p0.ne' h.hp (h.qa (u0.trans hθ.1) (hθ.2.trans v1)) (hx θ hθ) (h.ya θ).ne').congr_deriv ?_
    unfold piH; ring) (i1.add i2)
  rw [integral_add i1 i2] at e
  linarith only [e]

private theorem PVd.U_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) (hs : 0 < sin θ) : 0 < pU m p θ := by
  have a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h0, Real.pi_pos]) (h1.trans h.φ1)
  have b := h.p0
  unfold pU dl
  positivity

/-- The term of the pole without its logarithm. -/
private noncomputable def gL (n m p θ : ℝ) : ℝ := 2 * log (pU m p θ) - log (1 - m / n * sin θ ^ 2)

private theorem PVd.pL_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) (hs : 0 < sin θ) (hx : 1 - n * sin θ ^ 2 ≠ 0) :
    pL m p θ = (gL n m p θ - log (1 - n * sin θ ^ 2)) / (2 * p) := by
  have e := pU_pV h.n0 h.hp (h.qa h0 h1)
  have u := (h.U_pos h0 h1 hs).ne'
  have v : pV m p θ ≠ 0 := right_ne_zero_of_mul (by rw [e]; exact mul_ne_zero hx (h.ya θ).ne')
  have l := congrArg log e
  rw [log_mul u v, log_mul hx (h.ya θ).ne'] at l
  unfold pL gL
  congr 1
  linarith only [l]

/-- The cut integral. -/
private theorem PVd.cut {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (e2 : 1 + ε < n * sin φ ^ 2) :
    cutP n m φ ε = (gL n m p (tE n (-ε)) - gL n m p (tE n ε)) / (2 * p) + pL m p φ -
      (∫ θ in (0 : ℝ)..tE n (-ε), piH n m θ) - ∫ θ in (tE n ε)..φ, piH n m θ := by
  have n0 := h.n0
  have nφ : n * sin φ ^ 2 ≤ n := by
    have := mul_le_mul_of_nonneg_left (sin_sq_le_one φ) n0.le
    linarith only [this]
  obtain ⟨a0, a1, a2⟩ := tE_spec h.n1 (ε := -ε) (by linarith only [e1]) (by linarith only [e0, h.n1])
  obtain ⟨b0, b1, b2⟩ := tE_spec h.n1 (ε := ε) (by linarith only [e0]) (by linarith only [e2, nφ])
  have ab := ang_le h.n1 a1 b0 (by rw [a2, b2]; linarith only [e0])
  have bφ := ang_le h.n1 b1 h.φ0 (by rw [b2]; exact e2)
  generalize tE n (-ε) = u at *
  generalize tE n ε = v at *
  have up : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ φ → n * sin s ^ 2 ≤ n * sin t ^ 2 := fun s0 st t1 =>
    mul_le_mul_of_nonneg_left (sin_le_of s0 st (t1.trans h.φ1)).2 n0.le
  have x1 : ∀ θ ∈ Set.Icc 0 u, ε ≤ 1 - n * sin θ ^ 2 := fun θ hθ => by
    have := up hθ.1 hθ.2 (ab.le.trans bφ.le); linarith only [this, a2]
  have x3 : ∀ θ ∈ Set.Icc v φ, 1 - n * sin θ ^ 2 ≤ -ε := fun θ hθ => by
    have := up b0 hθ.1 hθ.2; linarith only [this, b2]
  obtain ⟨i1, p1⟩ := h.part le_rfl a0 (ab.le.trans bφ.le) fun θ hθ => by have := x1 θ hθ; exact ne_of_gt (by linarith only [this, e0])
  obtain ⟨i3, p3⟩ := h.part b0 bφ.le le_rfl fun θ hθ => by have := x3 θ hθ; exact ne_of_lt (by linarith only [this, e0])
  set f : ℝ → ℝ := fun θ => if |1 - n * sin θ ^ 2| < ε then 0 else piI n m θ with hf
  have f1 : Set.EqOn (piI n m) f (Set.uIcc 0 u) := fun θ hθ => by
    rw [Set.uIcc_of_le a0] at hθ
    exact (ite_eq_right (not_lt.2 ((x1 θ hθ).trans (le_abs_self _)))).symm
  have f3 : Set.EqOn (piI n m) f (Set.uIcc v φ) := fun θ hθ => by
    rw [Set.uIcc_of_le bφ.le] at hθ
    have := x3 θ hθ
    exact (ite_eq_right (not_lt.2 (le_trans (by linarith only [this]) (neg_le_abs _)))).symm
  have f2 : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc u v → f θ = 0 := by
    filter_upwards [(Set.finite_singleton v).countable.ae_notMem MeasureTheory.volume] with θ hv hθ
    rw [Set.uIoc_of_le ab.le] at hθ
    have hv' : θ < v := lt_of_le_of_ne hθ.2 hv
    refine ite_eq_left (abs_lt.2 ⟨?_, ?_⟩)
    · have : sin θ < sin v := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [a0, hθ.1, Real.pi_pos]) b1 hv'
      have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ this (sin_le_of (a0.trans hθ.1.le) hv'.le b1).1 two_ne_zero) n0
      linarith only [this, b2]
    · have : sin u < sin θ := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [a0, Real.pi_pos]) (hθ.2.trans b1) hθ.1
      have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ this (sin_le_of a0 hθ.1.le (hθ.2.trans b1)).1 two_ne_zero) n0
      linarith only [this, a2]
  have j1 : IntervalIntegrable f MeasureTheory.volume 0 u := i1.congr (f1.mono Set.uIoc_subset_uIcc)
  have j3 : IntervalIntegrable f MeasureTheory.volume v φ := i3.congr (f3.mono Set.uIoc_subset_uIcc)
  have j2 : IntervalIntegrable f MeasureTheory.volume u v := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [f2] with θ hθ h'; exact (hθ h').symm
  have su : 0 < sin u := by
    rcases (sin_nonneg_of_nonneg_of_le_pi a0 (by linarith only [a1, Real.pi_pos])).lt_or_eq with q | q
    · exact q
    · rw [← q] at a2; norm_num at a2; linarith only [a2, e1]
  have sv : 0 < sin v := su.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [a0, Real.pi_pos]) b1 ab.le)
  have l0 : pL m p 0 = 0 := by simp [pL, pU, pV, dl]
  have lu := h.pL_eq a0 (ab.le.trans bφ.le) su (by rw [a2]; exact ne_of_gt (by linarith only [e0]))
  have lv := h.pL_eq b0 bφ.le sv (by rw [b2]; exact ne_of_lt (by linarith only [e0]))
  rw [a2, show 1 - (1 + -ε) = ε by ring] at lu
  rw [b2, show 1 - (1 + ε) = -ε by ring, log_neg_eq_log] at lv
  show ∫ θ in (0 : ℝ)..φ, f θ = _
  rw [← integral_add_adjacent_intervals (j1.trans j2) j3, ← integral_add_adjacent_intervals j1 j2, integral_zero_ae f2,
    ← integral_congr f1, ← integral_congr f3, p1, p3, l0, lu, lv]
  ring

/-- Past the pole the limit exists. -/
theorem PVd.cutP : Tendsto (cutP n m φ) (𝓝[>] 0) (𝓝 (pL m p φ - ∫ θ in (0 : ℝ)..φ, piH n m θ)) := by
  have n0 := h.n0
  obtain ⟨a0, a1, a2⟩ := tE_spec h.n1 (ε := 0) (by norm_num) (by linarith only [h.n1])
  rw [add_zero] at a2
  have aφ := ang_le h.n1 a1 h.φ0 (by rw [a2]; exact h.x)
  have a0' : 0 < tE n 0 := by
    rcases a0.lt_or_eq with q | q
    · exact q
    · rw [← q] at a2; simp at a2
  have s0 : 0 < sin (tE n 0) := sin_pos_of_pos_of_lt_pi a0' (by linarith only [a1, Real.pi_pos])
  have g : ContinuousAt (gL n m p) (tE n 0) := by
    have u : ContinuousAt (pU m p) (tE n 0) := by unfold pU dl; fun_prop
    have y : ContinuousAt (fun θ => 1 - m / n * sin θ ^ 2) (tE n 0) := by fun_prop
    exact ((u.log (h.U_pos a0 aφ.le s0).ne').const_mul 2).sub (y.log (h.ya _).ne')
  have H : ContinuousAt (fun x => ∫ θ in (0 : ℝ)..x, piH n m θ) (tE n 0) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume) (a := 0) (b := φ) (f := piH n m)
      (by rw [Set.uIcc_of_le h.φ0]; exact h.piH_cont.integrableOn_Icc)
    rw [Set.uIcc_of_le h.φ0] at this
    exact this.continuousAt (Icc_mem_nhds a0' aφ)
  have cp : Tendsto (fun ε => tE n ε) (𝓝[>] 0) (𝓝 (tE n 0)) := ((tE_cont n).tendsto 0).mono_left nhdsWithin_le_nhds
  have cm : Tendsto (fun ε => tE n (-ε)) (𝓝[>] 0) (𝓝 (tE n 0)) := by
    have := (((tE_cont n).comp continuous_neg).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Function.comp_apply, neg_zero] at this
    exact this
  have L := ((((g.tendsto.comp cm).sub (g.tendsto.comp cp)).div_const (2 * p)).add_const (pL m p φ)).sub
    ((H.tendsto.comp cm).add (tendsto_const_nhds (x := ∫ θ in (0 : ℝ)..φ, piH n m θ) |>.sub (H.tendsto.comp cp)))
  refine (L.congr' ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (n * sin φ ^ 2 - 1) from lt_min one_pos (by linarith only [h.x]))] with ε hε
    have e1 := hε.2.trans_le (min_le_left _ _)
    have e2 := hε.2.trans_le (min_le_right _ _)
    have e2' : 1 + ε < n * sin φ ^ 2 := by linarith only [e2]
    rw [h.cut hε.1 e1 e2']
    have nφ : n * sin φ ^ 2 ≤ n := by
      have := mul_le_mul_of_nonneg_left (sin_sq_le_one φ) n0.le
      linarith only [this]
    obtain ⟨b0, b1, b2⟩ := tE_spec h.n1 (ε := ε) (by linarith only [hε.1]) (by linarith only [e2', nφ])
    have bφ := ang_le h.n1 b1 h.φ0 (by rw [b2]; exact e2')
    have sp := integral_add_adjacent_intervals (h.piH_int le_rfl b0 bφ.le) (h.piH_int b0 bφ.le le_rfl)
    simp only [Function.comp]
    rw [← sp]; ring
  · congr 1; ring

/-- **The principal value past the pole.** -/
theorem PVd.incP : incP n m φ = pL m p φ - ∫ θ in (0 : ℝ)..φ, piH n m θ := incP_eq h.cutP

end PV

end Mathri.Real
