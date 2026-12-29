/-
The end of Gauss's transformation (`Mathri.Special.Real.EllGauss`): for `μ = 1 - b²/a²` small, by the Taylor series of
`(1 - μ·sin²θ)^(∓1/2)` to the fifth power, with `S`, `C` the sine and cosine of `φ`,

    a·G(a, b, φ) ≈ φ·P(μ) - S·C·μ·X(μ, S²)        J(a, b, φ)/a ≈ φ·Q(μ) - S·C·μ·Y(μ, S²)

(`gauG_end`, `gauJ_end`), and `Q ≈ W·P` for the `W` of `ellW`.
-/
module

public import Mathri.Special.Real.EllGauss
import Mathri.Special.Real.EllSer
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

/-- `P`, the polynomial of `2K/π`. -/
noncomputable def ellP (μ : ℝ) : ℝ := 1 + 1/4 * μ ^ 1 + 9/64 * μ ^ 2 + 25/256 * μ ^ 3 + 1225/16384 * μ ^ 4 + 3969/65536 * μ ^ 5

/-- `Q`, the polynomial of `2E/π`. -/
noncomputable def ellQ (μ : ℝ) : ℝ := 1 + (-1/4) * μ ^ 1 + (-3/64) * μ ^ 2 + (-5/256) * μ ^ 3 + (-175/16384) * μ ^ 4 + (-441/65536) * μ ^ 5

/-- `X`. -/
noncomputable def ellX (μ S2 : ℝ) : ℝ :=
  μ ^ 0 * (1/4) +
    μ ^ 1 * (9/64 + 3/32 * S2 ^ 1) +
    μ ^ 2 * (25/256 + 25/384 * S2 ^ 1 + 5/96 * S2 ^ 2) +
    μ ^ 3 * (1225/16384 + 1225/24576 * S2 ^ 1 + 245/6144 * S2 ^ 2 + 35/1024 * S2 ^ 3) +
    μ ^ 4 * (3969/65536 + 1323/32768 * S2 ^ 1 + 1323/40960 * S2 ^ 2 + 567/20480 * S2 ^ 3 + 63/2560 * S2 ^ 4)

/-- `Y`. -/
noncomputable def ellY (μ S2 : ℝ) : ℝ :=
  μ ^ 0 * ((-1/4)) +
    μ ^ 1 * ((-3/64) + (-1/32) * S2 ^ 1) +
    μ ^ 2 * ((-5/256) + (-5/384) * S2 ^ 1 + (-1/96) * S2 ^ 2) +
    μ ^ 3 * ((-175/16384) + (-175/24576) * S2 ^ 1 + (-35/6144) * S2 ^ 2 + (-5/1024) * S2 ^ 3) +
    μ ^ 4 * ((-441/65536) + (-147/32768) * S2 ^ 1 + (-147/40960) * S2 ^ 2 + (-63/20480) * S2 ^ 3 + (-7/2560) * S2 ^ 4)

/-- The quotient `Q/P`. -/
noncomputable def ellW (μ : ℝ) : ℝ := 1 + (-1/2) * μ ^ 1 + (-1/16) * μ ^ 2 + (-1/32) * μ ^ 3 + (-41/2048) * μ ^ 4 + (-59/4096) * μ ^ 5

/-- `(1 - x)^(-1/2)`. -/
private noncomputable def tR (x : ℝ) : ℝ := 1 + 1/2 * x ^ 1 + 3/8 * x ^ 2 + 5/16 * x ^ 3 + 35/128 * x ^ 4 + 63/256 * x ^ 5

/-- `(1 - x)^(1/2)`. -/
private noncomputable def tS (x : ℝ) : ℝ := 1 + (-1/2) * x ^ 1 + (-1/8) * x ^ 2 + (-1/16) * x ^ 3 + (-5/128) * x ^ 4 + (-7/256) * x ^ 5

variable {a b μ x φ : ℝ}

private theorem tR_err (h0 : 0 ≤ x) (h1 : x ≤ 1 / 8) : |(√(1 - x))⁻¹ - tR x| ≤ 27 / 100 * x ^ 6 := by
  have h := EllSer.tay6_err (x := x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  have e : tR x = EllSer.tay6 x - 231 / 1024 * x ^ 6 := by unfold tR EllSer.tay6; ring
  have p6 : 0 ≤ x ^ 6 := by positivity
  have p7 : x ^ 7 ≤ 1 / 8 * x ^ 6 := by
    rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_left h1 p6]
  rw [e]
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2, p6, p7]

private theorem tS_err (h0 : 0 ≤ x) (h1 : x ≤ 1 / 8) : |√(1 - x) - tS x| ≤ 13 / 25 * x ^ 6 := by
  have h := tR_err h0 h1
  have p : 0 < 1 - x := by linarith only [h1]
  have e : √(1 - x) - tS x = (1 - x) * ((√(1 - x))⁻¹ - tR x) - 63 / 256 * x ^ 6 := by
    have r := Real.sqrt_pos.2 p
    have : (1 - x) * (√(1 - x))⁻¹ = √(1 - x) := by
      nth_rewrite 1 [← Real.sq_sqrt p.le]; field_simp
    rw [mul_sub, this]; unfold tS tR; ring
  have p6 : 0 ≤ x ^ 6 := by positivity
  have k : |(1 - x) * ((√(1 - x))⁻¹ - tR x)| ≤ 27 / 100 * x ^ 6 := by
    rw [abs_mul, abs_of_pos p]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [h0])).trans h
  rw [e]
  rw [abs_le] at k ⊢
  constructor <;> linarith only [k.1, k.2, p6]

/-- An integral over `[0, φ]` from an antiderivative of a nearby integrand. -/
private theorem near {f g F : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h0 : 0 ≤ φ) (z : F 0 = 0)
    (hF : ∀ θ, HasDerivAt F (g θ) θ) {δ : ℝ} (h : ∀ θ, |f θ - g θ| ≤ δ) : |(∫ θ in (0 : ℝ)..φ, f θ) - F φ| ≤ δ * φ := by
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := φ) (fun θ _ => hF θ) (hg.intervalIntegrable _ _)
  rw [z, sub_zero] at e
  rw [← e, ← integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := φ) (f := fun θ => f θ - g θ) (C := δ) fun θ _ => h θ
  rwa [sub_zero, abs_of_nonneg h0] at this

private theorem anti (p : ℝ) {X : ℝ → ℝ} {X' : ℝ} {θ : ℝ} (hX : HasDerivAt X X' (sin θ ^ 2)) :
    HasDerivAt (fun θ => θ * p - sin θ * cos θ * μ * X (sin θ ^ 2))
      (p - ((cos θ ^ 2 - sin θ ^ 2) * μ * X (sin θ ^ 2) + 2 * sin θ ^ 2 * cos θ ^ 2 * μ * X')) θ := by
  have d2 := (hasDerivAt_sin θ).pow 2
  have d := ((hasDerivAt_id θ).mul_const p).sub
    ((((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).mul_const μ).mul (hX.comp θ d2))
  refine d.congr_deriv ?_
  simp only [Function.comp, Pi.pow_apply, Pi.mul_apply]
  push_cast
  ring

/-- A polynomial in `μ` and `S2`, by powers of `S2`. -/
private theorem dpoly (c : Fin 5 → ℝ) (S2 : ℝ) :
    HasDerivAt (fun t : ℝ => c 0 + c 1 * t ^ 1 + c 2 * t ^ 2 + c 3 * t ^ 3 + c 4 * t ^ 4)
      (c 1 + 2 * c 2 * S2 + 3 * c 3 * S2 ^ 2 + 4 * c 4 * S2 ^ 3) S2 := by
  have h := fun n => (hasDerivAt_pow (𝕜 := ℝ) n S2).const_mul
  refine (((((h 1 (c 1)).const_add (c 0)).add (h 2 (c 2))).add (h 3 (c 3))).add (h 4 (c 4))).congr_deriv ?_
  norm_num; ring

private theorem antiG (μ θ : ℝ) :
    HasDerivAt (fun θ => θ * ellP μ - sin θ * cos θ * μ * ellX μ (sin θ ^ 2)) (tR (μ * sin θ ^ 2)) θ := by
  have h := anti (μ := μ) (ellP μ) (θ := θ) (dpoly ![1/4 + 9/64 * μ ^ 1 + 25/256 * μ ^ 2 + 1225/16384 * μ ^ 3 + 3969/65536 * μ ^ 4,
    3/32 * μ ^ 1 + 25/384 * μ ^ 2 + 1225/24576 * μ ^ 3 + 1323/32768 * μ ^ 4,
    5/96 * μ ^ 2 + 245/6144 * μ ^ 3 + 1323/40960 * μ ^ 4,
    35/1024 * μ ^ 3 + 567/20480 * μ ^ 4,
    63/2560 * μ ^ 4] (sin θ ^ 2))
  simp only [Matrix.cons_val] at h
  refine (h.congr_of_eventuallyEq (.of_forall fun θ => ?_)).congr_deriv ?_
  · unfold ellX; ring
  rw [cos_sq']
  unfold ellP tR
  ring

private theorem antiJ (μ θ : ℝ) :
    HasDerivAt (fun θ => θ * ellQ μ - sin θ * cos θ * μ * ellY μ (sin θ ^ 2)) (tS (μ * sin θ ^ 2)) θ := by
  have h := anti (μ := μ) (ellQ μ) (θ := θ) (dpoly ![(-1/4) + (-3/64) * μ ^ 1 + (-5/256) * μ ^ 2 + (-175/16384) * μ ^ 3 + (-441/65536) * μ ^ 4,
    (-1/32) * μ ^ 1 + (-5/384) * μ ^ 2 + (-175/24576) * μ ^ 3 + (-147/32768) * μ ^ 4,
    (-1/96) * μ ^ 2 + (-35/6144) * μ ^ 3 + (-147/40960) * μ ^ 4,
    (-5/1024) * μ ^ 3 + (-63/20480) * μ ^ 4,
    (-7/2560) * μ ^ 4] (sin θ ^ 2))
  simp only [Matrix.cons_val] at h
  refine (h.congr_of_eventuallyEq (.of_forall fun θ => ?_)).congr_deriv ?_
  · unfold ellY; ring
  rw [cos_sq']
  unfold ellQ tS
  ring

private theorem rad (ha : 0 < a) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (θ : ℝ) : √(gD a b θ) = a * √(1 - μ * sin θ ^ 2) := by
  have : gD a b θ = a ^ 2 * (1 - μ * sin θ ^ 2) := by
    unfold gD; rw [cos_sq']; linear_combination -(sin θ ^ 2) * hμ
  rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

private theorem arg (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (θ : ℝ) : 0 ≤ μ * sin θ ^ 2 ∧ μ * sin θ ^ 2 ≤ 1 / 8 ∧ (μ * sin θ ^ 2) ^ 6 ≤ μ ^ 6 := by
  have p : 0 ≤ μ * sin θ ^ 2 := mul_nonneg m0 (sq_nonneg _)
  have q : μ * sin θ ^ 2 ≤ μ := mul_le_of_le_one_right m0 (sin_sq_le_one θ)
  exact ⟨p, q.trans m1, pow_le_pow_left₀ p q 6⟩

/-- **The end of `G`.** -/
theorem gauG_end (ha : 0 < a) (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (h0 : 0 ≤ φ) :
    |a * gauG a b φ - (φ * ellP μ - sin φ * cos φ * μ * ellX μ (sin φ ^ 2))| ≤ 27 / 100 * μ ^ 6 * φ := by
  have e : a * gauG a b φ = ∫ θ in (0 : ℝ)..φ, (√(1 - μ * sin θ ^ 2))⁻¹ := by
    unfold gauG; rw [← integral_const_mul]
    refine integral_congr fun θ _ => ?_
    simp only [rad ha hμ, mul_inv]; field_simp
  rw [e]
  refine near (g := fun θ => tR (μ * sin θ ^ 2)) (F := fun θ => θ * ellP μ - sin θ * cos θ * μ * ellX μ (sin θ ^ 2)) ?_ ?_ h0 (by simp)
    (antiG μ) fun θ => ?_
  · refine Continuous.inv₀ (by fun_prop) fun θ => (Real.sqrt_pos.2 ?_).ne'
    linarith only [(arg m0 m1 θ).2.1]
  · unfold tR; fun_prop
  · obtain ⟨p, q, r⟩ := arg m0 m1 θ
    exact (tR_err p q).trans (mul_le_mul_of_nonneg_left r (by norm_num))

/-- **The end of `J`.** -/
theorem gauJ_end (ha : 0 < a) (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (h0 : 0 ≤ φ) :
    |gauJ a b φ - a * (φ * ellQ μ - sin φ * cos φ * μ * ellY μ (sin φ ^ 2))| ≤ a * (13 / 25 * μ ^ 6 * φ) := by
  have e : gauJ a b φ = a * ∫ θ in (0 : ℝ)..φ, √(1 - μ * sin θ ^ 2) := by
    unfold gauJ; rw [← integral_const_mul]
    exact integral_congr fun θ _ => rad ha hμ θ
  rw [e, ← mul_sub, abs_mul, abs_of_pos ha]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  refine near (g := fun θ => tS (μ * sin θ ^ 2)) (F := fun θ => θ * ellQ μ - sin θ * cos θ * μ * ellY μ (sin θ ^ 2)) (by fun_prop) ?_ h0 (by simp)
    (antiJ μ) fun θ => ?_
  · unfold tS; fun_prop
  · obtain ⟨p, q, r⟩ := arg m0 m1 θ
    exact (tS_err p q).trans (mul_le_mul_of_nonneg_left r (by norm_num))

/-- `Q ≈ W·P`. -/
theorem ellW_err (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) : |ellW μ * ellP μ - ellQ μ| ≤ 1 / 16 * μ ^ 6 := by
  have e : ellW μ * ellP μ - ellQ μ = μ ^ 6 * ((-11645/262144) + (-10593/1048576) * μ ^ 1 + (-160929/33554432) * μ ^ 2 + (-307279/134217728) * μ ^ 3 + (-234171/268435456) * μ ^ 4) := by
    unfold ellW ellP ellQ; ring
  have p : 0 ≤ μ ^ 6 := by positivity
  rw [e, abs_mul, abs_of_nonneg p, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ p
  have h := fun n => pow_nonneg m0 n
  have h' := fun n => pow_le_one₀ (n := n) m0 (m1.trans (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [h 1, h 2, h 3, h 4, h' 1, h' 2, h' 3, h' 4, m1]

/-! ## The same with the mean of `sin¹²` -/

private theorem tS_err' (h0 : 0 ≤ x) (h1 : x ≤ 1 / 8) : |√(1 - x) - tS x| ≤ 1 / 40 * x ^ 6 := by
  have p : 0 < 1 - x := by linarith only [h1]
  have r := Real.sqrt_pos.2 p
  have rr := Real.sq_sqrt p.le
  have h' := fun n => pow_le_pow_left₀ h0 h1 n
  have r1 : 93 / 100 ≤ √(1 - x) := Real.le_sqrt_of_sq_le (by linarith only [h1])
  have t1 : 93 / 100 ≤ tS x := by
    unfold tS; linarith only [h1, h' 2, h' 3, h' 4, h' 5]
  have e : (√(1 - x) - tS x) * (√(1 - x) + tS x) =
      -(x ^ 6 * (21 / 512 + 3 / 256 * x ^ 1 + 81 / 16384 * x ^ 2 + 35 / 16384 * x ^ 3 + 49 / 65536 * x ^ 4)) := by
    unfold tS; linear_combination rr
  have q0 : 0 ≤ 21 / 512 + 3 / 256 * x ^ 1 + 81 / 16384 * x ^ 2 + 35 / 16384 * x ^ 3 + 49 / 65536 * x ^ 4 := by positivity
  have q1 : 21 / 512 + 3 / 256 * x ^ 1 + 81 / 16384 * x ^ 2 + 35 / 16384 * x ^ 3 + 49 / 65536 * x ^ 4 ≤ 45 / 1000 := by
    linarith only [h' 1, h' 2, h' 3, h' 4]
  have x6 : 0 ≤ x ^ 6 := by positivity
  have a := congrArg abs e
  rw [abs_mul, abs_of_pos (show 0 < √(1 - x) + tS x by linarith only [r1, t1]), abs_neg, abs_of_nonneg (mul_nonneg x6 q0)] at a
  have b := mul_le_mul_of_nonneg_left (show 18 / 10 ≤ √(1 - x) + tS x by linarith only [r1, t1]) (abs_nonneg (√(1 - x) - tS x))
  have c := mul_le_mul_of_nonneg_left q1 x6
  linarith only [a, b, c]

/-- The antiderivative of `sin¹²`. -/
private noncomputable def s12 (θ : ℝ) : ℝ :=
  231 / 1024 * θ - sin θ * cos θ * (231 / 1024 + 77 / 512 * sin θ ^ 2 + 77 / 640 * sin θ ^ 4 + 33 / 320 * sin θ ^ 6 + 11 / 120 * sin θ ^ 8 + 1 / 12 * sin θ ^ 10)

private theorem s12_deriv (θ : ℝ) : HasDerivAt s12 (sin θ ^ 12) θ := by
  have s := hasDerivAt_sin θ
  have q := (((((s.pow 2).const_mul (77 / 512)).const_add (231 / 1024)).add ((s.pow 4).const_mul (77 / 640))).add ((s.pow 6).const_mul (33 / 320))).add
    ((s.pow 8).const_mul (11 / 120)) |>.add ((s.pow 10).const_mul (1 / 12))
  have d := ((hasDerivAt_id θ).const_mul (231 / 1024)).sub ((s.mul (hasDerivAt_cos θ)).mul q)
  refine (d.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · unfold s12; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, id]
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    push_cast
    have c := cos_sq' θ
    generalize cos θ = C at *
    generalize sin θ = S at *
    linear_combination (-(231 / 1024 + 231 / 512 * S ^ 2 + 77 / 128 * S ^ 4 + 231 / 320 * S ^ 6 + 33 / 40 * S ^ 8 + 11 / 12 * S ^ 10)) * c

private theorem s12_le (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) : s12 φ ≤ 231 / 1024 * φ := by
  have a := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, pi_pos])
  have b := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h0, pi_pos]) h1
  unfold s12
  have : 0 ≤ sin φ * cos φ * (231 / 1024 + 77 / 512 * sin φ ^ 2 + 77 / 640 * sin φ ^ 4 + 33 / 320 * sin φ ^ 6 + 11 / 120 * sin φ ^ 8 + 1 / 12 * sin φ ^ 10) := by positivity
  linarith only [this]

private theorem near' {f g F : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) (z : F 0 = 0)
    (hF : ∀ θ, HasDerivAt F (g θ) θ) {δ : ℝ} (d0 : 0 ≤ δ) (h : ∀ θ, |f θ - g θ| ≤ δ * sin θ ^ 12) :
    |(∫ θ in (0 : ℝ)..φ, f θ) - F φ| ≤ δ * (231 / 1024 * φ) := by
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := φ) (fun θ _ => hF θ) (hg.intervalIntegrable _ _)
  rw [z, sub_zero] at e
  have cs : Continuous fun θ : ℝ => δ * sin θ ^ 12 := by fun_prop
  have k := integral_eq_sub_of_hasDerivAt (a := 0) (b := φ) (fun θ _ => (s12_deriv θ).const_mul δ) (cs.intervalIntegrable _ _)
  rw [show s12 0 = 0 by simp [s12], mul_zero, sub_zero] at k
  rw [← e, ← integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h0 (.of_forall fun θ _ => ?_) (cs.intervalIntegrable _ _)).trans (le_of_eq k |>.trans (mul_le_mul_of_nonneg_left (s12_le h0 h1) d0))
  rw [Real.norm_eq_abs]; exact h θ

private theorem arg' (μ c θ : ℝ) : c * (μ * sin θ ^ 2) ^ 6 = c * μ ^ 6 * sin θ ^ 12 := by ring

/-- `gauG_end` with the mean of `sin¹²`. -/
theorem gauG_end' (ha : 0 < a) (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    |a * gauG a b φ - (φ * ellP μ - sin φ * cos φ * μ * ellX μ (sin φ ^ 2))| ≤ 61 / 1000 * μ ^ 6 * φ := by
  have e : a * gauG a b φ = ∫ θ in (0 : ℝ)..φ, (√(1 - μ * sin θ ^ 2))⁻¹ := by
    unfold gauG; rw [← integral_const_mul]
    refine integral_congr fun θ _ => ?_
    simp only [rad ha hμ, mul_inv]; field_simp
  rw [e]
  refine (near' (g := fun θ => tR (μ * sin θ ^ 2)) (F := fun θ => θ * ellP μ - sin θ * cos θ * μ * ellX μ (sin θ ^ 2)) (δ := 27 / 100 * μ ^ 6) ?_ ?_ h0 h1 (by simp)
    (antiG μ) (by positivity) fun θ => ?_).trans ?_
  · refine Continuous.inv₀ (by fun_prop) fun θ => (Real.sqrt_pos.2 ?_).ne'
    linarith only [(arg m0 m1 θ).2.1]
  · unfold tR; fun_prop
  · obtain ⟨p, q, -⟩ := arg m0 m1 θ
    rw [← arg']; exact tR_err p q
  · have : 0 ≤ μ ^ 6 * φ := by positivity
    linarith only [this]

/-- `gauJ_end` with the mean of `sin¹²`. -/
theorem gauJ_end' (ha : 0 < a) (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    |gauJ a b φ - a * (φ * ellQ μ - sin φ * cos φ * μ * ellY μ (sin φ ^ 2))| ≤ a * (6 / 1000 * μ ^ 6 * φ) := by
  have e : gauJ a b φ = a * ∫ θ in (0 : ℝ)..φ, √(1 - μ * sin θ ^ 2) := by
    unfold gauJ; rw [← integral_const_mul]
    exact integral_congr fun θ _ => rad ha hμ θ
  rw [e, ← mul_sub, abs_mul, abs_of_pos ha]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  refine (near' (g := fun θ => tS (μ * sin θ ^ 2)) (F := fun θ => θ * ellQ μ - sin θ * cos θ * μ * ellY μ (sin θ ^ 2)) (δ := 1 / 40 * μ ^ 6) (by fun_prop) ?_ h0 h1 (by simp)
    (antiJ μ) (by positivity) fun θ => ?_).trans ?_
  · unfold tS; fun_prop
  · obtain ⟨p, q, -⟩ := arg m0 m1 θ
    rw [← arg']; exact tS_err' p q
  · have : 0 ≤ μ ^ 6 * φ := by positivity
    linarith only [this]

end Mathri.Real
