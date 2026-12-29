/-
`Y_v` for small `x`, by its series. With `v = m + μ`, `|μ| ≤ 1/2`, `t = x/2`, `y = t²` (`yV_form`)

    Y_v x = t^(-v)·H(y) + μ·cot(πμ)·J_v x·Λ,   Λ = (1 - t^(-2μ))/μ  (`2·ln t` for `μ = 0`),

`sin(πμ)·H(y) = (-1)^m·Σ (-y)^j·D_j`, `D_j = cos(πμ)/((j-m)!·Γ(j+μ+1)) - 1/(j!·Γ(j-m-μ+1))` (`hN_sum`; the first only for `j ≥ m`). `D_j` is a function of
`μ` alone, so an approximation of `H` is a matter of one variable for each `j`, for all `x` down to 0 and with no equation to integrate.
`i!/Γ(μ+i+1)` obeys a recurrence (`gh_succ`) under which errors `≤ e·|μ|` stay so (`gh_err`): `D_j/sin(πμ)` is as good, up to `μ = 0` (`D_err`).
-/
module

public import Mathri.Special.BesselJV.Real
public import Mathri.Special.BesselV.SmallK
import Mathri.Special.BesselV.Wron
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Mathri.Special.BesselV Mathri.Special.BesselI

/-- `Λ`. -/
noncomputable def lam (μ t : ℝ) : ℝ := -2 * phi (-μ) t

/-- `sin(πμ)·H`. -/
noncomputable def hN (m : ℕ) (μ y : ℝ) : ℝ := Real.cos (Real.pi * μ) * (y ^ m * gE (m + μ) (-y)) - (-1) ^ m * gE (-(m + μ)) (-y)

theorem ni_of {m : ℕ} {μ : ℝ} (h : Real.sin (Real.pi * μ) ≠ 0) : NI (m + μ) := fun e => h (by
  have : μ = ((round ((m : ℝ) + μ) - m : ℤ) : ℝ) := by push_cast; linarith only [e]
  rw [this, mul_comm]; exact Real.sin_int_mul_pi _)

/-- **The form of `Y_v`.** -/
theorem yV_form (m : ℕ) {μ x : ℝ} (h : Real.sin (Real.pi * μ) ≠ 0) (hx : 0 < x) :
    yV (m + μ) x = (x / 2) ^ (-(m + μ)) * (hN m μ (x ^ 2 / 4) / Real.sin (Real.pi * μ)) +
      μ * (Real.cos (Real.pi * μ) / Real.sin (Real.pi * μ)) * (jV (m + μ) x * lam μ (x / 2)) := by
  have t0 := half_pos hx
  have μ0 : μ ≠ 0 := fun e => h (by rw [e, mul_zero, Real.sin_zero])
  have o : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have o0 : ((-1 : ℝ) ^ m) ≠ 0 := by positivity
  have s : Real.sin (Real.pi * (m + μ)) = (-1) ^ m * Real.sin (Real.pi * μ) := by
    rw [show Real.pi * (m + μ) = Real.pi * μ + m * Real.pi by ring, Real.sin_add_nat_mul_pi]
  have c : Real.cos (Real.pi * (m + μ)) = (-1) ^ m * Real.cos (Real.pi * μ) := by
    rw [show Real.pi * (m + μ) = Real.pi * μ + m * Real.pi by ring, Real.cos_add_nat_mul_pi]
  have l : lam μ (x / 2) = (1 - (x / 2) ^ (-(2 * μ))) / μ := by
    rw [lam, phi, ite_eq_right (neg_ne_zero.2 μ0), show 2 * -μ = -(2 * μ) by ring]; field_simp
  have p : (x / 2) ^ (-(2 * μ)) * (x / 2) ^ ((m : ℝ) + μ) = (x / 2) ^ (-((m : ℝ) + μ)) * (x ^ 2 / 4) ^ m := by
    rw [show x ^ 2 / 4 = (x / 2) ^ 2 by ring, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add t0, ← Real.rpow_add t0]
    congr 1; push_cast; ring
  rw [yV_ni (ni_of h), s, c, l, hN, jV, jV]
  set A := gE ((m : ℝ) + μ) (-(x ^ 2 / 4))
  set B := gE (-((m : ℝ) + μ)) (-(x ^ 2 / 4))
  generalize (x / 2) ^ (-(2 * μ)) = E at *
  field_simp
  linear_combination ((-1) ^ m * Real.cos (Real.pi * μ) * A) * p + ((x / 2) ^ (-((m : ℝ) + μ)) * B) * o

/-- `D_j`. -/
noncomputable def dJ (m : ℕ) (μ : ℝ) (j : ℕ) : ℝ :=
  (if m ≤ j then Real.cos (Real.pi * μ) / ((j - m).factorial : ℝ) * (Real.Gamma (μ + j + 1))⁻¹ else 0) -
    (Real.Gamma (-μ + j - m + 1))⁻¹ / (j.factorial : ℝ)

theorem hN_sum (m : ℕ) (μ y : ℝ) : HasSum (fun j : ℕ => (-1) ^ m * ((-y) ^ j * dJ m μ j)) (hN m μ y) := by
  have a : HasSum (fun j : ℕ => (-1) ^ m * ((-y) ^ j * (if m ≤ j then Real.cos (Real.pi * μ) / ((j - m).factorial : ℝ) * (Real.Gamma (μ + j + 1))⁻¹ else 0)))
      (Real.cos (Real.pi * μ) * (y ^ m * gE (m + μ) (-y))) := by
    refine (hasSum_nat_add_iff' m).1 ?_
    rw [Finset.sum_eq_zero (fun j hj => by rw [ite_eq_right (not_le.2 (mem_range.1 hj)), mul_zero, mul_zero]), sub_zero]
    have h := ((gc_summable (m + μ) (-y)).hasSum.mul_left (y ^ m)).mul_left (Real.cos (Real.pi * μ))
    rw [show ∑' k, gc (m + μ) k * (-y) ^ k = gE (m + μ) (-y) from (gE_eq _ _).symm] at h
    refine h.congr_fun fun k => ?_
    have o : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [ite_eq_left (Nat.le_add_left m k), Nat.add_sub_cancel, gc, show μ + ((k + m : ℕ) : ℝ) + 1 = m + μ + k + 1 by push_cast; ring, pow_add,
      neg_pow y m, one_div, mul_inv]
    linear_combination (y ^ m * (-y) ^ k * (Real.cos (Real.pi * μ) / (k.factorial : ℝ) * (Real.Gamma (m + μ + k + 1))⁻¹)) * o
  have b := (gc_summable (-(m + μ)) (-y)).hasSum.mul_left ((-1 : ℝ) ^ m)
  rw [show ∑' k, gc (-(m + μ)) k * (-y) ^ k = gE (-(m + μ)) (-y) from (gE_eq _ _).symm] at b
  refine (a.sub b).congr_fun fun j => ?_
  rw [dJ, gc, show -((m : ℝ) + μ) + j + 1 = -μ + j - m + 1 by ring, one_div, mul_inv]; ring

/-! ## `i!/Γ(μ+i+1)` -/

noncomputable def gh (i : ℕ) (μ : ℝ) : ℝ := i.factorial * (Real.Gamma (μ + i + 1))⁻¹

theorem gh_succ (i : ℕ) (μ : ℝ) : (μ + i + 1) * gh (i + 1) μ = (i + 1) * gh i μ := by
  rw [gh, gh, inv_Gamma (μ + i + 1), Nat.factorial_succ]; push_cast
  rw [show μ + (i + 1) + 1 = μ + i + 1 + 1 by ring]; ring

/-- One step of the errors, `e·(2i+1)·s`. -/
theorem gh_err {i : ℕ} {μ s e r p p' : ℝ} (hμ : |μ| ≤ 1 / 2) (hs : 0 ≤ s) (h : |p - gh i μ| ≤ e * (2 * i + 1) * s)
    (hr : |(μ + i + 1) * p' - (i + 1) * p| ≤ r * s) (re : r ≤ e / 2) : |p' - gh (i + 1) μ| ≤ e * (2 * (i + 1 : ℕ) + 1) * s := by
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have u0 : (i : ℝ) + 1 / 2 ≤ μ + i + 1 := by linarith only [(abs_le.1 hμ).1]
  have u1 : 0 < μ + i + 1 := by linarith only [u0, i0]
  have k : (μ + i + 1) * (p' - gh (i + 1) μ) = ((μ + i + 1) * p' - (i + 1) * p) + (i + 1) * (p - gh i μ) := by linear_combination (-1 : ℝ) * gh_succ i μ
  have b : (μ + i + 1) * |p' - gh (i + 1) μ| ≤ r * s + (i + 1) * (e * (2 * i + 1) * s) := by
    have q : (μ + i + 1) * |p' - gh (i + 1) μ| = |(μ + i + 1) * (p' - gh (i + 1) μ)| := by rw [abs_mul, abs_of_pos u1]
    rw [q, k]
    refine (abs_add_le _ _).trans (add_le_add hr ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left h (by positivity)
  have es : 0 ≤ e * s := by
    have : 0 ≤ e * s * (2 * i + 1) := by linarith only [(abs_nonneg _).trans h]
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have c : r * s ≤ e / 2 * s := mul_le_mul_of_nonneg_right re hs
  have d := mul_le_mul_of_nonneg_right u0 (by push_cast; positivity : 0 ≤ e * s * (2 * ((i + 1 : ℕ) : ℝ) + 1))
  refine le_of_mul_le_mul_left ?_ u1
  push_cast at d ⊢
  have := mul_nonneg es i0
  linarith only [b, c, d, this, es]

theorem gh_near {μ s : ℝ} (hμ : |μ| ≤ 1 / 2) (hs : |μ| ≤ s / 2) (h0 : |1 - gh 0 μ| ≤ s) (i : ℕ) : |1 - gh i μ| ≤ (2 * i + 1) * s := by
  have s0 : 0 ≤ s := by linarith only [abs_nonneg μ, hs]
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have := gh_err (e := 1) (r := 1 / 2) (p := 1) (p' := 1) hμ s0 (by rw [one_mul]; exact ih) (by
      rw [mul_one, mul_one, show μ + i + 1 - (i + 1) = μ by ring]; linarith only [hs]) (by norm_num)
    rwa [one_mul] at this

/-- `sin(πs/2) ≥ s`. -/
theorem sin_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : s ≤ Real.sin (Real.pi * (s / 2)) := by
  have h := Real.mul_le_sin (x := Real.pi * (s / 2)) (by have := Real.pi_pos; positivity) (by nlinarith only [Real.pi_pos, h1])
  refine le_trans (le_of_eq ?_) h
  have := Real.pi_ne_zero
  field_simp

/-! ## The coefficients -/

/-- `D_j` for `j = m + i` by `gh`. -/
theorem dJ_ge (m i : ℕ) (μ : ℝ) : (i.factorial : ℝ) * (m + i).factorial * dJ m μ (m + i) = Real.cos (Real.pi * μ) * gh (m + i) μ - gh i (-μ) := by
  have a : (i.factorial : ℝ) ≠ 0 := by positivity
  have b : ((m + i).factorial : ℝ) ≠ 0 := by positivity
  rw [dJ, ite_eq_left (Nat.le_add_right m i), Nat.add_sub_cancel_left, gh, gh, show -μ + ((m + i : ℕ) : ℝ) - m + 1 = -μ + i + 1 by push_cast; ring]
  field_simp

/-- `(-μ)·(-μ-1)⋯`, `r` factors. -/
noncomputable def fall (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => fall μ r * (-μ - r)

/-- `D_j` for `j + r = m`, `r ≥ 1`. -/
theorem dJ_lt (j r : ℕ) (hr : 0 < r) (μ : ℝ) : (j.factorial : ℝ) * dJ (j + r) μ j = -(fall μ r * gh 0 (-μ)) := by
  have g : ∀ r : ℕ, (Real.Gamma (-μ - r + 1))⁻¹ = fall μ r * gh 0 (-μ) := fun r => by
    induction r with
    | zero => rw [fall, gh]; simp
    | succ r ih =>
      rw [fall, mul_right_comm, ← ih, inv_Gamma (-μ - ((r + 1 : ℕ) : ℝ) + 1), show -μ - ((r + 1 : ℕ) : ℝ) + 1 + 1 = -μ - r + 1 by push_cast; ring]
      push_cast; ring
  have a : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [dJ, ite_eq_right (by omega), show -μ + (j : ℝ) - ((j + r : ℕ) : ℝ) + 1 = -μ - r + 1 by push_cast; ring, g]
  field_simp; ring

/-- **A coefficient, `j ≥ m`**: `P`, `Q`, `C`, `S` near `(m+i)!/Γ(μ+m+i+1)`, `i!/Γ(-μ+i+1)`, `cos(πμ)`, `sin(πμ)`, with errors of the size of `s`. -/
theorem D_err {m i : ℕ} {μ s P Q C S h B M eP eQ eC eS r : ℝ} (hs : 0 < s) (sn : s ≤ |Real.sin (Real.pi * μ)|)
    (hP : |P - gh (m + i) μ| ≤ eP * s) (hQ : |Q - gh i (-μ)| ≤ eQ * s) (hC : |C - Real.cos (Real.pi * μ)| ≤ eC * s)
    (hS : |S - Real.sin (Real.pi * μ)| ≤ eS * s) (hB : |h| ≤ B) (P2 : |P| ≤ M)
    (hr : |i.factorial * (m + i).factorial * (h * S) - (C * P - Q)| ≤ r * s) :
    |h - dJ m μ (m + i) / Real.sin (Real.pi * μ)| ≤ (r + M * eC + eP + eQ) / (i.factorial * (m + i).factorial) + B * eS := by
  set F : ℝ := i.factorial * (m + i).factorial with hF
  have F0 : 0 < F := by positivity
  have s0 : Real.sin (Real.pi * μ) ≠ 0 := fun e => by rw [e, abs_zero] at sn; exact absurd hs (not_lt.2 sn)
  have e := dJ_ge m i μ
  rw [← hF] at e
  have eC0 : 0 ≤ eC * s := (abs_nonneg _).trans hC
  have B0 : 0 ≤ B := (abs_nonneg _).trans hB
  have k : F * (h * Real.sin (Real.pi * μ) - dJ m μ (m + i)) = (F * (h * S) - (C * P - Q)) + (C - Real.cos (Real.pi * μ)) * P +
      Real.cos (Real.pi * μ) * (P - gh (m + i) μ) - (Q - gh i (-μ)) - F * (h * (S - Real.sin (Real.pi * μ))) := by linear_combination -e
  have t1 : |(C - Real.cos (Real.pi * μ)) * P| ≤ M * eC * s := by
    rw [abs_mul]; exact (mul_le_mul hC P2 (abs_nonneg _) eC0).trans (le_of_eq (by ring))
  have t2 : |Real.cos (Real.pi * μ) * (P - gh (m + i) μ)| ≤ eP * s := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hP
  have t3 : |F * (h * (S - Real.sin (Real.pi * μ)))| ≤ F * (B * (eS * s)) := by
    rw [abs_mul, abs_of_pos F0, abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul hB hS (abs_nonneg _) B0) F0.le
  have b : F * |h * Real.sin (Real.pi * μ) - dJ m μ (m + i)| ≤ (r + M * eC + eP + eQ + F * (B * eS)) * s := by
    rw [← abs_of_pos F0, ← abs_mul, abs_of_pos F0, k]
    have := abs_le.1 hr; have := abs_le.1 t1; have := abs_le.1 t2; have := abs_le.1 t3; have := abs_le.1 hQ
    rw [abs_le]; constructor <;> linarith
  have d : |h - dJ m μ (m + i) / Real.sin (Real.pi * μ)| = |h * Real.sin (Real.pi * μ) - dJ m μ (m + i)| / |Real.sin (Real.pi * μ)| := by
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ s0]
  rw [d, div_le_iff₀ (hs.trans_le sn), show (r + M * eC + eP + eQ) / F + B * eS = (r + M * eC + eP + eQ + F * (B * eS)) / F by field_simp]
  have c0 : 0 ≤ r + M * eC + eP + eQ + F * (B * eS) := nonneg_of_mul_nonneg_left ((mul_nonneg F0.le (abs_nonneg _)).trans b) hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sn (div_nonneg c0 F0.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ F0]; linarith only [b]

/-- `|D_j/sin(πμ)|` for the tail. -/
theorem D_tail {m i : ℕ} {μ s : ℝ} (hμ : |μ| = s / 2) (hs : 0 < s) (s1 : s ≤ 1) (h0 : |1 - gh 0 μ| ≤ s) (h0' : |1 - gh 0 (-μ)| ≤ s) :
    |dJ m μ (m + i) / Real.sin (Real.pi * μ)| ≤ 8 * (m + i + 1) / (i.factorial * (m + i).factorial) := by
  have sn : s ≤ |Real.sin (Real.pi * μ)| := by
    have := sin_ge hs.le s1
    rcases abs_eq (by positivity) |>.1 hμ with h | h
    · rw [h]; exact this.trans (le_abs_self _)
    · rw [h, mul_neg, Real.sin_neg, abs_neg]; exact this.trans (le_abs_self _)
  have m2 : |μ| ≤ 1 / 2 := by linarith only [hμ, s1]
  have a := gh_near m2 hμ.le h0 (m + i)
  have b := gh_near (μ := -μ) (by rwa [abs_neg]) (by rw [abs_neg]; exact hμ.le) h0' i
  have c : |1 - Real.cos (Real.pi * μ)| ≤ 5 / 4 * s := by
    have q := Real.one_sub_sq_div_two_le_cos (x := Real.pi * μ)
    rw [abs_of_nonneg (by linarith only [Real.cos_le_one (Real.pi * μ)])]
    have p2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
    have e : (Real.pi * μ) ^ 2 = Real.pi ^ 2 * (s ^ 2 / 4) := by rw [mul_pow, ← sq_abs μ, hμ]; ring
    have u := mul_le_mul p2 (by nlinarith only [hs, s1] : s ^ 2 / 4 ≤ s / 4) (by positivity) (by norm_num)
    linarith only [q, e, u]
  have := D_err (h := 0) (B := 0) (S := Real.sin (Real.pi * μ)) (eS := 0) (r := 0) (P := 1) (Q := 1) (C := 1) (M := 2) hs sn (by push_cast at a ⊢; exact a) b c
    (by simp) (by simp) (by norm_num) (by simp)
  rw [zero_sub, abs_neg, zero_mul, add_zero] at this
  refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

/-- **`H` from its coefficients.** -/
theorem hN_err {m I : ℕ} {μ s y : ℝ} {h ε : ℕ → ℝ} (hμ : |μ| = s / 2) (hs : 0 < s) (s1 : s ≤ 1) (h0 : |1 - gh 0 μ| ≤ s) (h0' : |1 - gh 0 (-μ)| ≤ s)
    (y0 : 0 ≤ y) (hy : 4 * y ≤ (I + 1) * (m + I + 1)) (hh : ∀ j < m + I, |h j - dJ m μ j / Real.sin (Real.pi * μ)| ≤ ε j) :
    |(-1) ^ m * ∑ j ∈ range (m + I), (-y) ^ j * h j - hN m μ y / Real.sin (Real.pi * μ)| ≤
      ∑ j ∈ range (m + I), ε j * y ^ j + 16 * (m + I + 1) / (I.factorial * (m + I).factorial) * y ^ (m + I) := by
  set S := Real.sin (Real.pi * μ)
  set b : ℕ → ℝ := fun i => 8 * (m + i + 1) / (i.factorial * (m + i).factorial) * y ^ (m + i) with hb
  have T := (hN_sum m μ y).div_const S
  have t := (hasSum_nat_add_iff' (m + I)).2 T
  have step : ∀ k, b (I + k) ≤ b I * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have c0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have c1 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
      have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      set i := I + k with hi
      have ci : (i : ℝ) = I + k := by rw [hi]; push_cast; ring
      have q : 4 * y ≤ (i + 1) * (m + i + 1) := hy.trans (by rw [ci]; exact mul_le_mul (by linarith only [c2]) (by linarith only [c2]) (by positivity) (by positivity))
      have e : b (i + 1) = b i * ((m + i + 2) / (m + i + 1) * (y / ((i + 1) * (m + i + 1)))) := by
        rw [hb]; simp only
        rw [show m + (i + 1) = m + i + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]; push_cast; field_simp; ring
      have r : (m + i + 2 : ℝ) / (m + i + 1) * (y / ((i + 1) * (m + i + 1))) ≤ 1 / 2 := by
        have r1 : (m + i + 2 : ℝ) / (m + i + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [c0, c1, c2, ci]
        have r2 : y / ((i + 1) * (m + i + 1) : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [q]
        exact (mul_le_mul r1 r2 (by positivity) (by norm_num)).trans (by norm_num)
      have b0 : 0 ≤ b i := by rw [hb]; positivity
      rw [show I + (k + 1) = i + 1 by rw [hi]; ring, e, pow_succ, ← mul_assoc (b I)]
      exact mul_le_mul ih r (by positivity) (b0.trans ih)
  have g : HasSum (fun k : ℕ => b I * (1 / 2) ^ k) (b I * 2) := by
    have := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (b I)
    norm_num at this ⊢; exact this
  have tl := t.norm_le_of_bounded g fun k => by
    refine le_trans ?_ (step k)
    have := D_tail (m := m) (i := I + k) hμ hs s1 h0 h0'
    rw [show k + (m + I) = m + (I + k) by ring, mul_div_assoc, mul_div_assoc, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_neg, Real.norm_of_nonneg y0, Real.norm_eq_abs, mul_comm (y ^ _), hb]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [Real.norm_eq_abs] at tl
  have hd : |(-1) ^ m * ∑ j ∈ range (m + I), (-y) ^ j * h j - ∑ j ∈ range (m + I), (-1) ^ m * ((-y) ^ j * dJ m μ j) / S| ≤ ∑ j ∈ range (m + I), ε j * y ^ j := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [show (-1) ^ m * ((-y) ^ j * h j) - (-1) ^ m * ((-y) ^ j * dJ m μ j) / S = (-1) ^ m * ((-y) ^ j * (h j - dJ m μ j / S)) by ring, abs_mul, abs_mul,
      abs_pow, abs_pow, abs_neg, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg y0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hh j (mem_range.1 hj)) (by positivity)
  have e : b I * 2 = 16 * (m + I + 1) / (I.factorial * (m + I).factorial) * y ^ (m + I) := by rw [hb]; ring
  rw [e] at tl
  have := abs_le.1 tl; have := abs_le.1 hd
  rw [abs_le]; constructor <;> linarith

end Mathri.Special.BesselJV
