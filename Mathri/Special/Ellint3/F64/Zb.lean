/-
The reals behind the choice of the halvings of the binary64 `ellint_3`: how large `z` is after them, `e` at the start and after two,
and the share of the end in the sum.
-/
module

public import Mathri.Special.Ellint3.F64.Step
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real

variable {N m σ z : ℝ}

/-! ## The size of `z` -/

/-- Four halvings from `1 - mσ ≥ 0.0499`. -/
theorem z_ge4 (h : StZ m σ 1) (hq : 499 / 10000 ≤ 1 - m * σ) : 30 ≤ zs m σ 4 := by
  have a := z_ge3 h hq
  have := Mathri.Real.next_ge (zs_st h 3) h.x (r := 2854 / 1000) (p := 2673 / 1000) (by norm_num) (by norm_num)
    (le_trans (by norm_num) a) (le_trans (by norm_num) (sub_le_sub_right a 1))
  exact le_trans (by norm_num) this

/-- Five. -/
theorem z_ge5 (h : StZ m σ 1) (hq : 499 / 10000 ≤ 1 - m * σ) : 100 ≤ zs m σ 5 := by
  have a := z_ge4 h hq
  have := Mathri.Real.next_ge (zs_st h 4) h.x (r := 54 / 10) (p := 53 / 10) (by norm_num) (by norm_num)
    (le_trans (by norm_num) a) (le_trans (by norm_num) (sub_le_sub_right a 1))
  exact le_trans (by norm_num) this

/-- `x = z - σ` in a halving. -/
private theorem x_next (h : StZ m σ z) (z1 : 1 ≤ z) {r : ℝ} (r0 : 0 ≤ r) (hr : r ^ 2 ≤ z - σ) : 2 * r + 2 * r ^ 2 ≤ nextZ m σ z - σ := by
  have a := Real.le_sqrt_of_sq_le hr
  have y : z - σ ≤ z - m * σ := by have := mul_le_mul_of_nonneg_right h.m1 h.s0; linarith only [this]
  have b := a.trans (Real.sqrt_le_sqrt y)
  have c := Real.one_le_sqrt.2 z1
  have e := Real.mul_self_sqrt h.z0.le
  have p1 := mul_le_mul c a r0 (Real.sqrt_nonneg z)
  have p2 := mul_le_mul c b r0 (Real.sqrt_nonneg z)
  have p3 := mul_le_mul a b r0 (Real.sqrt_nonneg _)
  unfold nextZ
  nlinarith only [p1, p2, p3, e, hr]

/-- `4x ≤ x'`. -/
private theorem x_four (h : StZ m σ z) : 4 * (z - σ) ≤ nextZ m σ z - σ := by
  have x0 := sub_nonneg.2 h.x
  have y : z - σ ≤ z - m * σ := by have := mul_le_mul_of_nonneg_right h.m1 h.s0; linarith only [this]
  have b := Real.sqrt_le_sqrt y
  have c := Real.sqrt_le_sqrt (by linarith only [h.s0] : z - σ ≤ z)
  have e := Real.mul_self_sqrt h.z0.le
  have f := Real.mul_self_sqrt x0
  have r0 := Real.sqrt_nonneg (z - σ)
  have p1 := mul_le_mul c le_rfl r0 (Real.sqrt_nonneg z)
  have p2 := mul_le_mul c b r0 (Real.sqrt_nonneg z)
  have p3 := mul_le_mul le_rfl b r0 r0
  unfold nextZ
  linarith only [p1, p2, p3, e, f]

/-- Ten halvings from any argument. -/
theorem z_ge10 (h : StZ m σ 1) (hq : 1 / 2 ^ 124 ≤ 1 - σ) : 6 ≤ zs m σ 7 ∧ 400 ≤ zs m σ 10 := by
  have x : ∀ {n : ℕ} {r r' : ℝ}, 0 ≤ r → r ^ 2 ≤ zs m σ n - σ → r' ^ 2 ≤ 2 * r + 2 * r ^ 2 → r' ^ 2 ≤ zs m σ (n + 1) - σ := fun {n r r'} r0 hr hr' =>
    hr'.trans (x_next (zs_st h n) (zs_ge h n).1 r0 hr)
  have x1 := x (n := 0) (r := 1 / 2 ^ 62) (r' := 1 / 2 ^ 31) (by norm_num) (le_trans (by norm_num) hq) (by norm_num)
  have x2 := x (r' := 1 / 2 ^ 15) (by norm_num) x1 (by norm_num)
  have x3 := x (r' := 1 / 2 ^ 7) (by norm_num) x2 (by norm_num)
  have x4 := x (r' := 1 / 8) (by norm_num) x3 (by norm_num)
  have x5 := x (r' := 53 / 100) (by norm_num) x4 (by norm_num)
  have x6 := x (r' := 127 / 100) (by norm_num) x5 (by norm_num)
  have x7 := x_four (zs_st h 6)
  have x8 := x_four (zs_st h 7)
  have x9 := x_four (zs_st h 8)
  have xa := x_four (zs_st h 9)
  have s0 := h.s0
  change _ ≤ zs m σ 7 - σ at x7
  change _ ≤ zs m σ 8 - σ at x8
  change _ ≤ zs m σ 9 - σ at x9
  change _ ≤ zs m σ 10 - σ at xa
  constructor <;> linarith only [x6, x7, x8, x9, xa, s0]

/-! ## `e` -/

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

private theorem ratio {a b t : ℝ} (hab : b ≤ a) (b0 : 0 < b) (h : a - b ≤ t * (a + b)) : |(a - b) / (a + b)| ≤ t ∧ |(b - a) / (b + a)| ≤ t := by
  have p : 0 < a + b := by linarith only [hab, b0]
  have k : |(a - b) / (a + b)| ≤ t := by rw [abs_div, abs_of_nonneg (sub_nonneg.2 hab), abs_of_pos p, div_le_iff₀ p]; exact h
  exact ⟨k, by rwa [show (b - a) / (b + a) = -((a - b) / (a + b)) by rw [add_comm b a, ← neg_div, neg_sub], abs_neg]⟩

private theorem three' {x y z c d : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ c) (hz : |z| ≤ d) : |x * y * z| ≤ c * d := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy) hz (abs_nonneg _) ((abs_nonneg _).trans hy)

/-- `|e| ≤ 0.1255` at the start, but for `0 < N < m`. -/
theorem e0_le (h : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) (hNm : N ^ 2 ≤ m) (hc : N ≤ 0 ∨ m ≤ N) (hq : 499 / 10000 ≤ 1 - m * σ) :
    |eZ N m σ 1| ≤ 1255 / 10000 := by
  have s1 : σ ≤ 1 := h.x
  have s0 := h.s0
  have m0 := h.m0
  have a := Real.sq_sqrt (h.p hN).le
  have c := Real.sq_sqrt h.y.le
  have P0 := Real.sqrt_pos.2 (h.p hN)
  have X0 := Real.sqrt_nonneg (1 - σ)
  have y1 : (2233 / 10000 : ℝ) ≤ √(1 - m * σ) := Real.le_sqrt_of_sq_le (by linarith only [hq])
  rw [eZ_prod h hN, Real.sqrt_one]
  rcases hc with g | g
  · have n0 := mul_nonneg (neg_nonneg.2 g) s0
    have n1 := mul_le_mul (neg_le_neg N1) s1 s0 (by norm_num)
    have Pu : √(1 - N * σ) ≤ 141422 / 100000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [n1]⟩
    have Pl : 1 ≤ √(1 - N * σ) := Real.one_le_sqrt.2 (by linarith only [n0])
    have YP : √(1 - m * σ) ≤ √(1 - N * σ) := Real.sqrt_le_sqrt (by linarith only [n0, mul_nonneg m0 s0])
    refine (three' (r_one P0 X0) (ratio (t := 7273 / 10000) YP (by linarith only [y1]) ?_).1 (ratio (t := 1716 / 10000) Pl one_pos ?_).1).trans (by norm_num)
    · linarith only [Pu, y1]
    · linarith only [Pu]
  · have ms := mul_le_mul_of_nonneg_right g s0
    have PY : √(1 - N * σ) ≤ √(1 - m * σ) := Real.sqrt_le_sqrt (by linarith only [ms])
    have P1 : √(1 - N * σ) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [ms, mul_nonneg m0 s0])
    have Nσ : N * σ ≤ 9748 / 10000 := by
      have k := mul_le_mul_of_nonneg_right hNm s0
      have k2 : (N * σ) ^ 2 ≤ N ^ 2 * σ := by
        have := mul_le_mul_of_nonneg_left s1 (mul_nonneg (sq_nonneg N) s0)
        linarith only [this]
      by_contra q
      have := mul_self_lt_mul_self (by norm_num) (not_le.1 q)
      linarith only [this, k, k2, hq]
    have Pl : 1587 / 10000 ≤ √(1 - N * σ) := Real.le_sqrt_of_sq_le (by linarith only [Nσ])
    have two : √(1 - m * σ) ≤ 1415 / 1000 * √(1 - N * σ) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, a, c]
      have k := mul_le_mul_of_nonneg_right hNm s0
      have k2 := mul_le_mul_of_nonneg_left s1 (by nlinarith only [m0, g, hN] : 0 ≤ N * (2 - N))
      nlinarith only [k, k2, sq_nonneg (1 - N), h.p hN]
    refine (three' (r_one P0 X0) (ratio (t := 172 / 1000) PY P0 ?_).2 (ratio (t := 7262 / 10000) P1 P0 ?_).2).trans (by norm_num)
    · linarith only [two, P0]
    · linarith only [Pl]

/-- `|e| ≤ 0.01` from `z = 2.57` on. -/
theorem e2_le (h : StZ m σ z) (s1 : σ ≤ 1) (hN : N < 1) (N1 : -1 ≤ N) (hz : 257 / 100 ≤ z) : |eZ N m σ z| ≤ 1 / 100 := by
  have s0 := h.s0
  have m0 := h.m0
  have m1 := h.m1
  have ms : m * σ ≤ 1 := (mul_le_mul m1 s1 s0 zero_le_one).trans (by norm_num)
  have a : 1252 / 1000 ≤ √(z - σ) := Real.le_sqrt_of_sq_le (by linarith only [hz, s1])
  have b : 1252 / 1000 ≤ √(z - m * σ) := Real.le_sqrt_of_sq_le (by linarith only [hz, ms])
  have c : 1603 / 1000 ≤ √z := Real.le_sqrt_of_sq_le (by linarith only [hz])
  have s3 : σ * σ * σ ≤ 1 := (mul_le_mul ((mul_le_mul s1 s1 s0 zero_le_one).trans_eq (mul_one 1)) s1 s0 zero_le_one).trans_eq (mul_one 1)
  have s30 : 0 ≤ σ * σ * σ := by positivity
  have d0 := dZ_pos h hN
  -- the bound from one of the numerator and one of the denominator
  have key : ∀ {k δ : ℝ}, |N * (1 - N) * (N - m)| ≤ k → 0 < δ → δ ≤ dZ N m σ z → k ≤ 1 / 100 * (δ * δ) → |eZ N m σ z| ≤ 1 / 100 := fun {k δ} hk δ0 hδ hh => by
    have i := one_div_le_one_div_of_le δ0 hδ
    have i0 := (one_div_pos.2 d0).le
    unfold eZ
    rw [abs_mul, abs_mul, abs_of_nonneg s30, abs_of_nonneg (mul_nonneg i0 i0)]
    have k0 := (abs_nonneg _).trans hk
    refine (mul_le_mul (mul_le_mul hk s3 s30 k0) (mul_le_mul i i i0 (by positivity)) (mul_nonneg i0 i0) (by rw [mul_one]; exact k0)).trans ?_
    rw [mul_one, one_div_mul_one_div, mul_one_div, div_le_iff₀ (by positivity)]; exact hh
  have dl : ∀ {r : ℝ}, 0 ≤ r → r ≤ √(z - N * σ) → (r + 1252 / 1000) * (r + 1252 / 1000) * (r + 1603 / 1000) ≤ dZ N m σ z := fun r0 hr => by
    unfold dZ
    exact mul_le_mul (mul_le_mul (add_le_add hr a) (add_le_add hr b) (by positivity) (by positivity)) (add_le_add hr c) (by positivity) (by positivity)
  rcases le_total N 0 with n | n
  · refine key (k := 4) ?_ (by norm_num) (dl (r := 1603 / 1000) (by norm_num) (Real.le_sqrt_of_sq_le ?_)) (by norm_num)
    · rw [abs_mul, abs_mul, abs_of_nonpos n, abs_of_pos (by linarith only [hN]), abs_of_nonpos (by linarith only [n, m0])]
      exact (mul_le_mul (mul_le_mul (by linarith only [N1] : -N ≤ 1) (by linarith only [N1] : 1 - N ≤ 2) (by linarith only [hN]) zero_le_one) (by linarith only [N1, m1] : -(N - m) ≤ 2)
        (by linarith only [n, m0]) (by norm_num)).trans (by norm_num)
    · linarith only [hz, mul_nonneg (neg_nonneg.2 n) s0]
  · refine key (k := 1 / 4) ?_ (by norm_num) (dl (r := 1252 / 1000) (by norm_num) (Real.le_sqrt_of_sq_le ?_)) (by norm_num)
    · have q : |N - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [n, m1, m0, hN]
      have q2 : |N * (1 - N)| ≤ 1 / 4 := by
        rw [abs_of_nonneg (mul_nonneg n (by linarith only [hN]))]; linarith only [sq_nonneg (N - 1 / 2)]
      rw [abs_mul]; exact (mul_le_mul q2 q (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · have := mul_le_mul hN.le s1 s0 zero_le_one
      linarith only [hz, this]

/-- `R(e)` from below. -/
theorem rcI_ge {e : ℝ} (he : |e| ≤ 1722 / 10000) (h : e ≤ 0 ∨ |e| ≤ 1255 / 10000) : 954 / 1000 ≤ rcI e := by
  have a := (abs_le.1 (rcI_two he)).1
  have b := abs_le.1 he
  rcases h with g | g
  · have := mul_nonneg (neg_nonneg.2 g) (by linarith only [b.1] : 0 ≤ 1 / 3 + e / 4)
    linarith only [a, this]
  · have := pow_le_pow_left₀ (abs_nonneg e) g 2
    rw [sq_abs] at this
    linarith only [a, this, (abs_le.1 g).2]

theorem rcI_one {e : ℝ} (h : -1 < e) (h0 : e ≤ 0) : 1 ≤ rcI e := by
  have p : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + e * u ^ 2 ∧ 1 + e * u ^ 2 ≤ 1 := fun u hu => by
    have a := pow_le_one₀ hu.1 hu.2 (n := 2)
    have b := mul_le_mul_of_nonneg_left a (neg_nonneg.2 h0)
    have c := mul_nonneg (neg_nonneg.2 h0) (sq_nonneg u)
    constructor <;> linarith only [b, c, h]
  have k := intervalIntegral.integral_mono_on (a := 0) (b := 1) (f := fun _ => (1 : ℝ)) (g := fun u => (1 + e * u ^ 2)⁻¹) (μ := MeasureTheory.volume) zero_le_one
    (by simp) (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le zero_le_one]
      exact ContinuousOn.inv₀ (by fun_prop) fun u hu => (p u hu).1.ne')) fun u hu => (one_le_inv₀ (p u hu).1).2 (p u hu).2
  simpa [rcI, kA] using k

/-! ## The share of the end -/

/-- `d` from above. -/
private theorem dZ_le (h : StZ m σ z) (hN : N < 1) (N1 : -1 ≤ N) : dZ N m σ z ≤ 8 * (√z * (z + σ / 2)) := by
  have s0 := h.s0
  have p := (h.p hN).le
  have Ns : -σ ≤ N * σ := by have := mul_le_mul_of_nonneg_right N1 s0; linarith only [this]
  have z0 := h.z0.le
  have a := Real.mul_self_sqrt p
  have b := Real.mul_self_sqrt (sub_nonneg.2 h.x)
  have c := Real.mul_self_sqrt z0
  have a0 := Real.sqrt_nonneg (z - N * σ)
  have b0 := Real.sqrt_nonneg (z - σ)
  have c0 := Real.sqrt_nonneg z
  have y : √(z - m * σ) ≤ √z := Real.sqrt_le_sqrt (by linarith only [mul_nonneg h.m0 s0])
  have y0 := Real.sqrt_nonneg (z - m * σ)
  unfold dZ
  have k1 : √(z - N * σ) + √(z - σ) ≤ 2 * √z := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    linarith only [a, b, c, sq_nonneg (√(z - N * σ) - √(z - σ)), Ns]
  have k2 : (√(z - N * σ) + √(z - m * σ)) * (√(z - N * σ) + √z) ≤ 4 * (z + σ / 2) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add_right y _) (by positivity)).trans ?_
    linarith only [a, c, sq_nonneg (√(z - N * σ) - √z), Ns]
  rw [mul_assoc]
  refine (mul_le_mul k1 k2 (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-- One term, `z ≤ aZ`. -/
private theorem term_ge {Z a b r c ρ : ℝ} (h : StZ m σ z) (hN : N < 1) (N1 : -1 ≤ N) (Z0 : 0 < Z) (ha : z ≤ a * Z) (hb : z + σ / 2 ≤ b * Z) (r0 : 0 < r) (hr : a ≤ r ^ 2)
    (hc : c * (8 * (r * b)) ≤ 1) (c0 : 0 ≤ c) (ρ0 : 0 ≤ ρ) (hR : ρ ≤ rcI (eZ N m σ z)) : ρ * c * (1 / (Z * √Z)) ≤ 1 / dZ N m σ z * rcI (eZ N m σ z) := by
  have RZ := Real.sqrt_pos.2 Z0
  have rz : √z ≤ r * √Z := by
    rw [show r * √Z = √(r ^ 2 * Z) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq r0.le]]
    exact Real.sqrt_le_sqrt (ha.trans (mul_le_mul_of_nonneg_right hr Z0.le))
  have d0 := dZ_pos h hN
  have zs0 : 0 < z + σ / 2 := by linarith only [h.z0, h.s0]
  have d1 := (dZ_le h hN N1).trans (mul_le_mul_of_nonneg_left (mul_le_mul rz hb zs0.le (by positivity)) (by norm_num))
  have k : c * (1 / (Z * √Z)) ≤ 1 / dZ N m σ z := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) d0]
    have e1 := mul_le_mul_of_nonneg_left d1 c0
    have e2 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Z * √Z)
    linarith only [e1, e2]
  have := mul_le_mul k hR ρ0 (one_div_pos.2 d0).le
  linarith only [this]

/-- **The end is at most a 32nd of the sum.** -/
theorem share_ok (h : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) {i : ℕ} (hz : 599 / 10 * σ ≤ zs m σ (i + 4)) (hR : ∀ j, i ≤ j → 954 / 1000 ≤ rcI (eZ N m σ (zs m σ j)))
    (S0 : 0 ≤ aSum N m σ i) : 341 / 1000 * (2 ^ (i + 4) / (zs m σ (i + 4) * √(zs m σ (i + 4)))) ≤ 1 / 32 * (2 * aSum N m σ (i + 4)) := by
  have s0 := h.s0
  have st := zs_ge h
  have n : ∀ j, 4 * zs m σ j - 3 * σ ≤ zs m σ (j + 1) := fun j => by have := x_four (zs_st h j); change _ ≤ zs m σ (j + 1) - σ at this; linarith only [this]
  have n3 : 4 * zs m σ (i + 3) - 3 * σ ≤ zs m σ (i + 4) := n (i + 3)
  have n2 : 4 * zs m σ (i + 2) - 3 * σ ≤ zs m σ (i + 3) := n (i + 2)
  have n1 : 4 * zs m σ (i + 1) - 3 * σ ≤ zs m σ (i + 2) := n (i + 1)
  have n0 := n i
  have Z0 := (zs_st h (i + 4)).z0
  have t3 := term_ge (a := 262522 / 10 ^ 6) (b := 27087 / 10 ^ 5) (r := 51237 / 10 ^ 5) (c := 9 / 10) (zs_st h (i + 3)) hN N1 Z0 (by linarith only [n3, hz, Z0]) (by linarith only [n3, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ (by omega))
  have t2 := term_ge (a := 78153 / 10 ^ 6) (b := 865 / 10 ^ 4) (r := 27957 / 10 ^ 5) (c := 516 / 100) (zs_st h (i + 2)) hN N1 Z0 (by linarith only [n3, n2, hz, Z0]) (by linarith only [n3, n2, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ (by omega))
  have t1 := term_ge (a := 3206 / 10 ^ 5) (b := 40407 / 10 ^ 6) (r := 17906 / 10 ^ 5) (c := 1725 / 100) (zs_st h (i + 1)) hN N1 Z0 (by linarith only [n3, n2, n1, hz, Z0]) (by linarith only [n3, n2, n1, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ (by omega))
  have t0 := term_ge (a := 20537 / 10 ^ 6) (b := 28885 / 10 ^ 6) (r := 14331 / 10 ^ 5) (c := 3015 / 100) (zs_st h i) hN N1 Z0 (by linarith only [n3, n2, n1, n0, hz, Z0]) (by linarith only [n3, n2, n1, n0, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ le_rfl)
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have U0 : 0 < 1 / (zs m σ (i + 4) * √(zs m σ (i + 4))) := by have := Real.sqrt_pos.2 Z0; positivity
  have e : aSum N m σ (i + 4) = aSum N m σ i + aT N m σ i * 2 ^ i + aT N m σ (i + 1) * 2 ^ (i + 1) + aT N m σ (i + 2) * 2 ^ (i + 2) + aT N m σ (i + 3) * 2 ^ (i + 3) := rfl
  unfold aT at e
  rw [e, show (2 : ℝ) ^ (i + 4) / (zs m σ (i + 4) * √(zs m σ (i + 4))) = 16 * (2 ^ i * (1 / (zs m σ (i + 4) * √(zs m σ (i + 4))))) by ring,
    show (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i by ring, show (2 : ℝ) ^ (i + 2) = 4 * 2 ^ i by ring, show (2 : ℝ) ^ (i + 3) = 8 * 2 ^ i by ring]
  have q0 := mul_le_mul_of_nonneg_right t0 p.le
  have q1 := mul_le_mul_of_nonneg_right t1 p.le
  have q2 := mul_le_mul_of_nonneg_right t2 p.le
  have q3 := mul_le_mul_of_nonneg_right t3 p.le
  have pU := mul_pos p U0
  linarith only [q0, q1, q2, q3, pU, S0]

/-- **With `z ≥ 400σ`, at most a hundredth.** -/
theorem share_far (h : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) {i : ℕ} (hz : 400 * σ ≤ zs m σ (i + 4)) (hR : ∀ j, i ≤ j → 935 / 1000 ≤ rcI (eZ N m σ (zs m σ j)))
    (S0 : 0 ≤ aSum N m σ i) : 341 / 1000 * (2 ^ (i + 4) / (zs m σ (i + 4) * √(zs m σ (i + 4)))) ≤ 1 / 100 * (2 * aSum N m σ (i + 4)) := by
  have s0 := h.s0
  have st := zs_ge h
  have n : ∀ j, 4 * zs m σ j - 3 * σ ≤ zs m σ (j + 1) := fun j => by have := x_four (zs_st h j); change _ ≤ zs m σ (j + 1) - σ at this; linarith only [this]
  have n3 : 4 * zs m σ (i + 3) - 3 * σ ≤ zs m σ (i + 4) := n (i + 3)
  have n2 : 4 * zs m σ (i + 2) - 3 * σ ≤ zs m σ (i + 3) := n (i + 2)
  have n1 : 4 * zs m σ (i + 1) - 3 * σ ≤ zs m σ (i + 2) := n (i + 1)
  have n0 := n i
  have Z0 := (zs_st h (i + 4)).z0
  have t3 := term_ge (a := 25188 / 10 ^ 5) (b := 25313 / 10 ^ 5) (r := 5019 / 10 ^ 4) (c := 98 / 100) (zs_st h (i + 3)) hN N1 Z0 (by linarith only [n3, hz, Z0]) (by linarith only [n3, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ (by omega))
  have t2 := term_ge (a := 6485 / 10 ^ 5) (b := 6610 / 10 ^ 5) (r := 25467 / 10 ^ 5) (c := 74 / 10) (zs_st h (i + 2)) hN N1 Z0 (by linarith only [n3, n2, hz, Z0]) (by linarith only [n3, n2, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ (by omega))
  have t1 := term_ge (a := 1809 / 10 ^ 5) (b := 1934 / 10 ^ 5) (r := 1345 / 10 ^ 4) (c := 48) (zs_st h (i + 1)) hN N1 Z0 (by linarith only [n3, n2, n1, hz, Z0]) (by linarith only [n3, n2, n1, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ (by omega))
  have t0 := term_ge (a := 64 / 10 ^ 4) (b := 765 / 10 ^ 5) (r := 8 / 100) (c := 204) (zs_st h i) hN N1 Z0 (by linarith only [n3, n2, n1, n0, hz, Z0]) (by linarith only [n3, n2, n1, n0, hz, Z0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR _ le_rfl)
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have U0 : 0 < 1 / (zs m σ (i + 4) * √(zs m σ (i + 4))) := by have := Real.sqrt_pos.2 Z0; positivity
  have e : aSum N m σ (i + 4) = aSum N m σ i + aT N m σ i * 2 ^ i + aT N m σ (i + 1) * 2 ^ (i + 1) + aT N m σ (i + 2) * 2 ^ (i + 2) + aT N m σ (i + 3) * 2 ^ (i + 3) := rfl
  unfold aT at e
  rw [e, show (2 : ℝ) ^ (i + 4) / (zs m σ (i + 4) * √(zs m σ (i + 4))) = 16 * (2 ^ i * (1 / (zs m σ (i + 4) * √(zs m σ (i + 4))))) by ring,
    show (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i by ring, show (2 : ℝ) ^ (i + 2) = 4 * 2 ^ i by ring, show (2 : ℝ) ^ (i + 3) = 8 * 2 ^ i by ring]
  have q0 := mul_le_mul_of_nonneg_right t0 p.le
  have q1 := mul_le_mul_of_nonneg_right t1 p.le
  have q2 := mul_le_mul_of_nonneg_right t2 p.le
  have q3 := mul_le_mul_of_nonneg_right t3 p.le
  have pU := mul_pos p U0
  linarith only [q0, q1, q2, q3, pU, S0]

end Mathri.Special.Ellint3.F64
