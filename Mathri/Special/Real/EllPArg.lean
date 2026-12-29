/-
The halvings of the part `X` of the third kind (`Mathri.Special.Real.EllPCarl`), for a program: the terms are
`t_j·R(e_j)`, `R(e) = ∫₀¹ du/(1 + e u²)` (`rcI`), at `e_j = N(1 - N)(N - m)σ³/d_j²` (`eZ`), `t_j = σ√σ/d_j` (`kA_eq`).

- `eZ_one`: `1 + e_j = 2√p_j·p_(j+1)/d_j`, sums and products of positive terms: `R` near its pole `e = -1` needs it.
- `eZ_le`: `|e_j| ≤ 0.172` if `N ≤ 0`, or `N ≥ m`, or `1 - mσ ≥ 0.0499`. So a series does for `R`, but for a small `1 - mσ` with
  `0 < N < m`, where `e_j ≤ 0`.
-/
module

public import Mathri.Special.Real.EllPCarl
import Mathri.Special.Real.EllSer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {N m σ z : ℝ}

/-- `R_C(1, 1 + e)`. -/
noncomputable def rcI (e : ℝ) : ℝ := kA e 1

theorem kA_eq (K t : ℝ) : kA K t = t * rcI (K * t ^ 2) := by
  unfold rcI kA
  have := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun u : ℝ => (1 + K * u ^ 2)⁻¹) t
  rw [zero_mul, one_mul, smul_eq_mul] at this
  rw [← this]
  congr 1
  refine integral_congr fun u _ => ?_
  rw [show K * (u * t) ^ 2 = K * t ^ 2 * u ^ 2 by ring]

/-- Its series. -/
noncomputable def rcP (e : ℝ) : ℝ :=
  (1/1) * e ^ 0 + (-1/3) * e ^ 1 + (1/5) * e ^ 2 + (-1/7) * e ^ 3 + (1/9) * e ^ 4 + (-1/11) * e ^ 5 + (1/13) * e ^ 6 + (-1/15) * e ^ 7 + (1/17) * e ^ 8 + (-1/19) * e ^ 9 + (1/21) * e ^ 10 + (-1/23) * e ^ 11

theorem rcI_ser {e : ℝ} (h : |e| ≤ 172 / 1000) : |rcI e - rcP e| ≤ 1 / 2 ^ 34 := by
  have h' := abs_le.1 h
  have q : ∀ u ∈ Icc (0 : ℝ) 1, 828 / 1000 ≤ 1 + e * u ^ 2 := fun u hu => by
    have a := pow_le_one₀ hu.1 hu.2 (n := 2)
    have b := sq_nonneg u
    have c := (abs_le.1 ((abs_mul e (u ^ 2)).trans_le (mul_le_mul h (by rw [abs_of_nonneg b]) (abs_nonneg _) (by norm_num)))).1
    linarith only [a, c]
  have := EllSer.int_err (f := fun u => (1 + e * u ^ 2)⁻¹) (g := fun u => ∑ k ∈ Finset.range 12, (-(e * u ^ 2)) ^ k)
    (δ := (172 / 1000) ^ 12 / (828 / 1000)) (n := 24) (ContinuousOn.inv₀ (by fun_prop) fun u hu => (lt_of_lt_of_le (by norm_num) (q u hu)).ne')
    (by fun_prop) fun u hu => by
      have p := q u hu
      have p0 : 0 < 1 + e * u ^ 2 := lt_of_lt_of_le (by norm_num) p
      have k : (1 + e * u ^ 2)⁻¹ - ∑ k ∈ Finset.range 12, (-(e * u ^ 2)) ^ k = (-e) ^ 12 * u ^ 24 / (1 + e * u ^ 2) := by
        rw [eq_div_iff p0.ne', sub_mul, inv_mul_cancel₀ p0.ne']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
      rw [k, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos p0, abs_of_nonneg (pow_nonneg hu.1 24), div_mul_eq_mul_div]
      exact div_le_div₀ (by have := pow_nonneg hu.1 24; positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 12) (pow_nonneg hu.1 24))
        (by norm_num) p
  have e2 : ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range 12, (-(e * u ^ 2)) ^ k = rcP e := by
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    have : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, (-(e * u ^ 2)) ^ k = (-e) ^ k / (2 * k + 1) := fun k => by
      rw [show (fun u : ℝ => (-(e * u ^ 2)) ^ k) = fun u => (-e) ^ k * u ^ (2 * k) by funext u; rw [← neg_mul, mul_pow, pow_mul],
        intervalIntegral.integral_const_mul, integral_pow]
      push_cast; simp; ring
    simp only [this, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold rcP; push_cast; ring
  rw [e2] at this
  exact this.trans (by norm_num)

/-- The argument of the halving at `z`. -/
noncomputable def eZ (N m σ z : ℝ) : ℝ := N * (1 - N) * (N - m) * (σ * σ * σ) * ((1 / dZ N m σ z) * (1 / dZ N m σ z))

theorem term_eq (h : StZ m σ z) (hN : N < 1) :
    kA (N * (1 - N) * (N - m)) (σ * √σ / dZ N m σ z) = σ * √σ * (1 / dZ N m σ z * rcI (eZ N m σ z)) := by
  have d := dZ_pos h hN
  have r := Real.sq_sqrt h.s0
  rw [kA_eq]
  have : N * (1 - N) * (N - m) * (σ * √σ / dZ N m σ z) ^ 2 = eZ N m σ z := by
    unfold eZ; rw [div_pow, mul_pow, r]; field_simp
  rw [this]; ring

/-- The next `p`. -/
theorem next_p (h : StZ m σ z) :
    nextZ m σ z - N * σ = z - N * σ + (√(z - σ) * √(z - m * σ) + (√(z - σ) + √(z - m * σ)) * √z) := by
  have := Real.sq_sqrt h.z0.le
  unfold nextZ; linear_combination this

/-- **`1 + e` without a cancellation.** -/
theorem eZ_one (h : StZ m σ z) (hN : N < 1) :
    1 + eZ N m σ z = 2 * √(z - N * σ) * (nextZ m σ z - N * σ) * (1 / dZ N m σ z) := by
  have d := dZ_pos h hN
  have a := Real.sq_sqrt (h.p hN).le
  have b := Real.sq_sqrt (sub_nonneg.2 h.x)
  have c := Real.sq_sqrt h.y.le
  have e := Real.sq_sqrt h.z0.le
  rw [next_p h]
  have hd : dZ N m σ z = (√(z - N * σ) + √(z - σ)) * (√(z - N * σ) + √(z - m * σ)) * (√(z - N * σ) + √z) := rfl
  unfold eZ
  generalize dZ N m σ z = D at *
  have k : N * (1 - N) * (N - m) * (σ * σ * σ) = (√(z - N * σ) ^ 2 - √(z - σ) ^ 2) * (√(z - N * σ) ^ 2 - √(z - m * σ) ^ 2) * (√(z - N * σ) ^ 2 - √z ^ 2) := by
    rw [a, b, c, e]; ring
  rw [k]
  generalize √(z - N * σ) = P at *
  rw [← a]
  generalize √(z - σ) = X at *
  generalize √(z - m * σ) = Y at *
  generalize √z = Z at *
  field_simp
  rw [hd]; ring

/-- `d` grows. -/
theorem dZ_mono (h : StZ m σ z) (hN : N < 1) {z' : ℝ} (hz : z ≤ z') : dZ N m σ z ≤ dZ N m σ z' := by
  have a := Real.sqrt_le_sqrt (show z - N * σ ≤ z' - N * σ by linarith only [hz])
  have b := Real.sqrt_le_sqrt (show z - σ ≤ z' - σ by linarith only [hz])
  have c := Real.sqrt_le_sqrt (show z - m * σ ≤ z' - m * σ by linarith only [hz])
  have e := Real.sqrt_le_sqrt hz
  have p := Real.sqrt_pos.2 (h.p hN)
  unfold dZ
  gcongr

theorem eZ_mono (h : StZ m σ z) (hN : N < 1) {z' : ℝ} (hz : z ≤ z') : |eZ N m σ z'| ≤ |eZ N m σ z| := by
  have d := dZ_pos h hN
  have i := one_div_le_one_div_of_le d (dZ_mono h hN hz)
  have i0 : 0 ≤ 1 / dZ N m σ z' := one_div_nonneg.2 (d.le.trans (dZ_mono h hN hz))
  unfold eZ
  rw [abs_mul _ (1 / dZ N m σ z' * (1 / dZ N m σ z')), abs_mul _ (1 / dZ N m σ z * (1 / dZ N m σ z)), abs_of_nonneg (mul_self_nonneg (1 / dZ N m σ z')),
    abs_of_nonneg (mul_self_nonneg (1 / dZ N m σ z))]
  exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self i0 i) (abs_nonneg _)

/-- As a product of `(√p - √x)/(√p + √x)`. -/
private theorem eZ_prod (h : StZ m σ z) (hN : N < 1) :
    eZ N m σ z = (√(z - N * σ) - √(z - σ)) / (√(z - N * σ) + √(z - σ)) * ((√(z - N * σ) - √(z - m * σ)) / (√(z - N * σ) + √(z - m * σ))) *
      ((√(z - N * σ) - √z) / (√(z - N * σ) + √z)) := by
  have a := Real.sq_sqrt (h.p hN).le
  have b := Real.sq_sqrt (sub_nonneg.2 h.x)
  have c := Real.sq_sqrt h.y.le
  have e := Real.sq_sqrt h.z0.le
  have P0 := Real.sqrt_pos.2 (h.p hN)
  have k : N * (1 - N) * (N - m) * (σ * σ * σ) = (√(z - N * σ) ^ 2 - √(z - σ) ^ 2) * (√(z - N * σ) ^ 2 - √(z - m * σ) ^ 2) * (√(z - N * σ) ^ 2 - √z ^ 2) := by
    rw [a, b, c, e]; ring
  unfold eZ dZ
  rw [k]
  generalize √(z - N * σ) = P at *
  have X0 := Real.sqrt_nonneg (z - σ)
  have Y0 := Real.sqrt_nonneg (z - m * σ)
  have Z0 := Real.sqrt_nonneg z
  generalize √(z - σ) = X at *
  generalize √(z - m * σ) = Y at *
  generalize √z = Z at *
  field_simp
  ring

private theorem r_one {a b : ℝ} (a0 : 0 < a) (b0 : 0 ≤ b) : |(a - b) / (a + b)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < a + b), div_le_one (by positivity), abs_le]
  constructor <;> linarith only [a0, b0]

/-- `|e| ≤ 1`. -/
theorem eZ_abs (h : StZ m σ z) (hN : N < 1) : |eZ N m σ z| ≤ 1 := by
  have P0 := Real.sqrt_pos.2 (h.p hN)
  rw [eZ_prod h hN, abs_mul, abs_mul]
  have one : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a| * |b| ≤ 1 := fun ha hb =>
    (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have a := one (r_one P0 (Real.sqrt_nonneg (z - σ))) (r_one P0 (Real.sqrt_nonneg (z - m * σ)))
  rw [← abs_mul] at a ⊢
  exact one a (r_one P0 (Real.sqrt_nonneg z))

/-- `1 + e` is not tiny. -/
theorem eZ_lo (h : StZ m σ z) (hN : N < 1) (z1 : 1 ≤ z) (z2 : z ≤ 2 ^ 50) (N1 : -1 ≤ N) (hp : 1 / 2 ^ 70 ≤ √(z - N * σ)) :
    1 / 2 ^ 98 ≤ 1 + eZ N m σ z := by
  have P0 := Real.sqrt_pos.2 (h.p hN)
  have Z1 := Real.one_le_sqrt.2 z1
  have Z2 : √z ≤ 2 ^ 26 := Real.sqrt_le_iff.2 ⟨by norm_num, z2.trans (by norm_num)⟩
  have P2 : √(z - N * σ) ≤ 2 ^ 26 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have a := mul_le_mul_of_nonneg_right N1 h.s0
    have b := h.x
    norm_num at z2 ⊢; linarith only [a, b, z2]
  have a := r_one P0 (Real.sqrt_nonneg (z - σ))
  have b := r_one P0 (Real.sqrt_nonneg (z - m * σ))
  have ab : |(√(z - N * σ) - √(z - σ)) / (√(z - N * σ) + √(z - σ)) * ((√(z - N * σ) - √(z - m * σ)) / (√(z - N * σ) + √(z - m * σ)))| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul a b (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have c : |(√(z - N * σ) - √z) / (√(z - N * σ) + √z)| ≤ 1 - 1 / 2 ^ 98 := by
    generalize √(z - N * σ) = P at *
    generalize √z = Z at *
    have q : 0 < P + Z := by linarith only [P0, Z1]
    rw [abs_div, abs_of_pos q, div_le_iff₀ q, abs_le]
    norm_num at hp Z2 P2 ⊢
    constructor <;> linarith only [hp, Z1, Z2, P2]
  have d : |eZ N m σ z| ≤ 1 - 1 / 2 ^ 98 := by
    rw [eZ_prod h hN, abs_mul]
    exact (mul_le_mul ab c (abs_nonneg _) zero_le_one).trans (one_mul _).le
  linarith only [(abs_le.1 d).1]

/-- `R_C(1, 1 - r²)` as a logarithm. -/
theorem rcI_neg {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : rcI (-(r * r)) = Real.log (1 + 2 * (r * (1 + r)) / (1 - r * r)) / (2 * r) := by
  have q : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < 1 - r * u ∧ 0 < 1 + r * u := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have a := mul_le_mul_of_nonneg_left hu.2 r0.le
    have b := mul_nonneg r0.le hu.1
    constructor <;> linarith only [a, b, r1]
  have d : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => (Real.log (1 + r * u) - Real.log (1 - r * u)) / (2 * r)) ((1 + -(r * r) * u ^ 2)⁻¹) u := fun u hu => by
    obtain ⟨a, b⟩ := q u hu
    have h1 : HasDerivAt (fun u => 1 + r * u) r u := by simpa using ((hasDerivAt_id u).const_mul r).const_add 1
    have h2 : HasDerivAt (fun u => 1 - r * u) (-r) u := by simpa using ((hasDerivAt_id u).const_mul r).const_sub 1
    refine (((h1.log b.ne').sub (h2.log a.ne')).div_const (2 * r)).congr_deriv ?_
    have e : 1 + -(r * r) * u ^ 2 = (1 - r * u) * (1 + r * u) := by ring
    have a' := a.ne'
    have b' := b.ne'
    have r' := r0.ne'
    rw [e]; field_simp; ring
  have c : ContinuousOn (fun u : ℝ => (1 + -(r * r) * u ^ 2)⁻¹) (uIcc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun u hu => by
      obtain ⟨a, b⟩ := q u hu
      have := mul_pos a b
      intro e; linarith only [this, e, show (1 - r * u) * (1 + r * u) = 1 + -(r * r) * u ^ 2 by ring]
  unfold rcI kA
  rw [integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  have p : 0 < 1 - r := by linarith only [r1]
  have p' : 0 < 1 + r := by linarith only [r0]
  have e : 1 + 2 * (r * (1 + r)) / (1 - r * r) = (1 + r) / (1 - r) := by
    rw [show 1 - r * r = (1 - r) * (1 + r) by ring]; field_simp; ring
  rw [e, Real.log_div p'.ne' p.ne']; simp

/-- `|a - b|/(a + b) ≤ 0.172` where the squares are within a factor of 2. -/
private theorem r_two {a b : ℝ} (a0 : 0 < a) (b0 : 0 ≤ b) (h1 : a ^ 2 ≤ 2 * b ^ 2) (h2 : b ^ 2 ≤ 2 * a ^ 2) : |(a - b) / (a + b)| ≤ 172 / 1000 := by
  have k1 : a ≤ 1415 / 1000 * b := by
    refine (sq_le_sq₀ a0.le (by positivity)).1 ?_
    rw [mul_pow]; linarith only [h1, sq_nonneg b]
  have k2 : b ≤ 1415 / 1000 * a := by
    refine (sq_le_sq₀ b0 (by positivity)).1 ?_
    rw [mul_pow]; linarith only [h2, sq_nonneg a]
  rw [abs_div, abs_of_pos (by positivity : 0 < a + b), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith only [k1, k2]

private theorem three {x y z c : ℝ} (hx : |x| ≤ 1) (hyz : |y| * |z| ≤ c) : |x * y * z| ≤ c := by
  rw [abs_mul, abs_mul, mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) hx).trans hyz

/-- **The size of the first `e`.** -/
theorem eZ_le (h : StZ m σ 1) (hN : N < 1) (hNm : N ^ 2 ≤ m) (hc : N ≤ 0 ∨ m ≤ N ∨ 499 / 10000 ≤ 1 - m * σ) :
    |eZ N m σ 1| ≤ 172 / 1000 := by
  have s1 : σ ≤ 1 := h.x
  have s0 := h.s0
  have a := Real.sq_sqrt (h.p hN).le
  have b := Real.sq_sqrt (sub_nonneg.2 h.x)
  have c := Real.sq_sqrt h.y.le
  have P0 := Real.sqrt_pos.2 (h.p hN)
  have X0 := Real.sqrt_nonneg (1 - σ)
  have Y0 := Real.sqrt_pos.2 h.y
  rw [eZ_prod h hN, Real.sqrt_one]
  have N1 : -1 ≤ N := by
    have := hNm.trans h.m1
    nlinarith only [this]
  refine three (r_one P0 X0) ?_
  have ry := r_one P0 Y0.le
  have rz := r_one P0 (zero_le_one : (0 : ℝ) ≤ 1)
  rcases hc with g | g | g
  · have := mul_nonneg (neg_nonneg.2 g) s0
    have t : -(N * σ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (neg_le_neg N1) s0; linarith only [this, s1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ry).trans (r_two P0 zero_le_one ?_ ?_) <;> rw [a] <;> linarith only [this, t]
  · refine (mul_le_of_le_one_right (abs_nonneg _) rz).trans (r_two P0 Y0.le ?_ ?_) <;> rw [a, c]
    · have := mul_le_mul_of_nonneg_right g s0
      have := h.y
      linarith only [this, ‹m * σ ≤ N * σ›]
    · have m0 := h.m0
      have k := mul_le_mul_of_nonneg_right hNm s0
      have k2 := mul_le_mul_of_nonneg_left s1 (by nlinarith only [m0, g, hN] : 0 ≤ N * (2 - N))
      nlinarith only [k, k2, sq_nonneg (1 - N)]
  · rcases le_total m N with f | f
    · refine (mul_le_of_le_one_right (abs_nonneg _) rz).trans (r_two P0 Y0.le ?_ ?_) <;> rw [a, c]
      · have := mul_le_mul_of_nonneg_right f s0
        have := h.y
        linarith only [this, ‹m * σ ≤ N * σ›]
      · have m0 := h.m0
        have k := mul_le_mul_of_nonneg_right hNm s0
        have k2 := mul_le_mul_of_nonneg_left s1 (by nlinarith only [m0, f, hN] : 0 ≤ N * (2 - N))
        nlinarith only [k, k2, sq_nonneg (1 - N)]
    · rcases le_total N 0 with n0 | n0
      · have := mul_nonneg (neg_nonneg.2 n0) s0
        have t : -(N * σ) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (neg_le_neg N1) s0; linarith only [this, s1]
        refine (mul_le_of_le_one_left (abs_nonneg _) ry).trans (r_two P0 zero_le_one ?_ ?_) <;> rw [a] <;> linarith only [this, t]
      · have y1 : (2233 / 10000 : ℝ) ≤ √(1 - m * σ) := Real.le_sqrt_of_sq_le (by linarith only [g])
        have yp : √(1 - m * σ) ≤ √(1 - N * σ) := Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_right f s0; linarith only [this])
        have p1 : √(1 - N * σ) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg n0 s0])
        generalize √(1 - N * σ) = P at *
        generalize √(1 - m * σ) = Y at *
        rw [abs_div, abs_div, abs_of_nonneg (by linarith only [yp] : 0 ≤ P - Y), abs_of_nonpos (by linarith only [p1] : P - 1 ≤ 0),
          abs_of_pos (by positivity : 0 < P + Y), abs_of_pos (by positivity : 0 < P + 1), div_mul_div_comm, div_le_iff₀ (by positivity)]
        have Y1 := yp.trans p1
        -- (1 + κ)P² + (1 + κ)Y ≥ (1 - κ)(1 + Y)P
        have q := mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 Y1)
        nlinarith only [q, sq_nonneg (P - 414 / 1172 * (1 + Y)), Y0, y1, Y1]

end Mathri.Real
