/-
A row of `K_v` for `x ≤ 2` from its certificates (`RowOK`): `√π/2·e^(-2)·(x/2)^(-v)·(H + y^n·G·Φ)` is within `3.6·10^-9` of `K_v(x)`,
relative (`row_err`). `y·Φ ≤ 1/4` (`phi_le`), so the residual is at most `|R₁| + |R₂|/4` with `R₂` over `y` in row 0.
-/
module

public import Mathri.Special.BesselV.SmallPol
import Mathri.Special.BesselV.SmallErr
import Mathri.Special.BesselV.Lim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

private theorem half_eq (k : ℕ) : ((k : ℝ) = 2 * (k / 2 : ℕ) + (k % 2 : ℕ)) := by exact_mod_cast (Nat.div_add_mod k 2).symm

/-- `t²·Φ ≤ 1/4`. -/
theorem phi_le {μ t : ℝ} (hμ : -1 / 2 ≤ μ) (h0 : 0 < t) (h1 : t ≤ 1) : t ^ 2 * phi μ t ≤ 1 / 4 := by
  have h : phi μ t ≤ ∫ s in t..1, s ^ (-2 : ℝ) := by
    rw [phi_int μ h0]
    have n0 : (0 : ℝ) ∉ Set.uIcc t 1 := by rw [Set.uIcc_of_le h1]; exact fun h => absurd h.1 (not_le.2 h0)
    refine intervalIntegral.integral_mono_on h1 (intervalIntegral.intervalIntegrable_rpow (.inr n0))
      (intervalIntegral.intervalIntegrable_rpow (.inr n0)) fun s hs => ?_
    exact Real.rpow_le_rpow_of_exponent_ge (h0.trans_le hs.1) hs.2 (by linarith only [hμ])
  have n0 : (0 : ℝ) ∉ Set.uIcc t 1 := by rw [Set.uIcc_of_le h1]; exact fun h => absurd h.1 (not_le.2 h0)
  rw [integral_rpow (.inr ⟨by norm_num, n0⟩), Real.one_rpow, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at h
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  have e : t ^ 2 * ((1 - t⁻¹) / -1) = t - t ^ 2 := by field_simp; ring
  rw [e] at h2
  linarith only [h2, sq_nonneg (t - 1 / 2)]

/-- The certificates of a row. -/
structure RowOK (k : ℕ) (H G : List (List ℤ)) (q : List ℤ) : Prop where
  a : ∃ n m C, fullOK 1 1 C = true ∧ absOK n m 1000000001 (3 ^ 42) C (rA k H G) = true
  b : ∃ n m C, fullOK 1 1 C = true ∧ absOK n m 1000000001 (3 ^ 42) C (rB' k G) = true
  val : ∃ n m C, fullOK 1 1 C = true ∧ absOK n m 1000000001 (2 ^ (k / 2) * 1 * 3 ^ 42) C [jVal k H G q] = true
  slope : ∃ n m C, fullOK 1 1 C = true ∧ absOK n m 1000000001 (2 ^ (k / 2) * 2 * 3 ^ 42) C [jSlope k H G q] = true
  div : k = 0 → heads0 (rB 0 G) = true

variable {k : ℕ} {H G : List (List ℤ)} {q : List ℤ} {a x : ℝ}

private theorem use {P : List (List ℤ)} {c : ℝ} {s : ℤ} (hs : (s : ℝ) = c * 3 ^ 42)
    (h : ∃ n m C, fullOK 1 1 C = true ∧ absOK n m 1000000001 s C P = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    |ev2 a b P / 3 ^ 42| ≤ c / 10 ^ 9 := by
  obtain ⟨n, m, C, h1, h2⟩ := h
  have := absOK_spec h1 h2 (by norm_num) a0 (by push_cast; exact a1) b0 (by push_cast; exact b1)
  have p : (0 : ℝ) < 3 ^ 42 := by positivity
  rw [abs_div, abs_of_pos p, div_le_iff₀ p, div_mul_eq_mul_div, ← hs, le_div_iff₀ (by norm_num)]
  push_cast at this
  linarith only [this, abs_nonneg (ev2 a b P)]

/-- `v` in row `k`. -/
noncomputable def rv (k : ℕ) (a : ℝ) : ℝ := (k + a) / 2

/-- The approximation of `K_v`. -/
noncomputable def rK (k : ℕ) (H G : List (List ℤ)) (a x : ℝ) : ℝ :=
  gK 2 * sK (rv k a) ((k + 1) / 2) (fun y => ev2 a y H / 3 ^ 42) (fun y => ev2 a y G / 3 ^ 42) x

private noncomputable def rD (k : ℕ) (H G : List (List ℤ)) (a x : ℝ) : ℝ :=
  gK 2 * sD (rv k a) ((k + 1) / 2) (fun y => ev2 a y H / 3 ^ 42) (fun y => ev2 a y (dB H) / 3 ^ 42) (fun y => ev2 a y G / 3 ^ 42)
    (fun y => ev2 a y (dB G) / 3 ^ 42) x

private theorem res_le (h : RowOK k H G q) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hx : 0 < x) (h2 : x ≤ 2) :
    |ev2 a (x ^ 2 / 4) (rA k H G) / (2 * 3 ^ 42) + (x ^ 2 / 4) ^ ((k + 1) / 2) * phi (rv k a - ((k + 1) / 2 : ℕ)) (x / 2) *
      (ev2 a (x ^ 2 / 4) (rB k G) / (2 * 3 ^ 42))| ≤ 5 / 8 / 10 ^ 9 := by
  have t0 := half_pos hx
  have t1 : x / 2 ≤ 1 := by linarith only [h2]
  have y0 : 0 ≤ x ^ 2 / 4 := by positivity
  have ye : x ^ 2 / 4 = (x / 2) ^ 2 := by ring
  have y1 : x ^ 2 / 4 ≤ 1 := by rw [ye]; exact pow_le_one₀ t0.le t1
  have u1 := use (c := 1) (by push_cast; ring) h.a a0 a1 y0 y1
  have u2 := use (c := 1) (by push_cast; ring) h.b a0 a1 y0 y1
  set μ := rv k a - ((k + 1) / 2 : ℕ) with hμ
  have f0 := phi_nonneg μ t0 t1
  have f1 : x ^ 2 / 4 * phi μ (x / 2) ≤ 1 / 4 := by
    rw [ye]
    refine phi_le ?_ t0 t1
    have e : (2 * ((k + 1) / 2 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.mul_div_le (k + 1) 2
    rw [hμ, rv]; linarith only [e, a0]
  have key : ∃ z, 0 ≤ z ∧ z ≤ 1 / 4 ∧ (x ^ 2 / 4) ^ ((k + 1) / 2) * phi μ (x / 2) * (ev2 a (x ^ 2 / 4) (rB k G) / (2 * 3 ^ 42)) =
      z * (ev2 a (x ^ 2 / 4) (rB' k G) / 3 ^ 42 / 2) := by
    cases k with
    | zero =>
      refine ⟨x ^ 2 / 4 * phi μ (x / 2), mul_nonneg y0 f0, f1, ?_⟩
      rw [tail_ev _ _ _ (h.div rfl), rB', show (0 + 1) / 2 = 0 from rfl, pow_zero]; ring
    | succ k =>
      obtain ⟨n, hn⟩ : ∃ n, (k + 1 + 1) / 2 = n + 1 := ⟨k / 2, by omega⟩
      refine ⟨(x ^ 2 / 4) ^ n * (x ^ 2 / 4 * phi μ (x / 2)), mul_nonneg (pow_nonneg y0 n) (mul_nonneg y0 f0),
        (mul_le_of_le_one_left (mul_nonneg y0 f0) (pow_le_one₀ y0 y1)).trans f1, ?_⟩
      rw [hn, rB', pow_succ]; ring
  obtain ⟨z, z0, z1, e⟩ := key
  rw [e]
  have t := abs_add_le (ev2 a (x ^ 2 / 4) (rA k H G) / (2 * 3 ^ 42)) (z * (ev2 a (x ^ 2 / 4) (rB' k G) / 3 ^ 42 / 2))
  rw [abs_mul, abs_of_nonneg z0, abs_div _ (2 : ℝ), abs_two, show ev2 a (x ^ 2 / 4) (rA k H G) / (2 * 3 ^ 42) =
    ev2 a (x ^ 2 / 4) (rA k H G) / 3 ^ 42 / 2 by ring, abs_div _ (2 : ℝ), abs_two] at t
  have s := mul_le_mul z1 (div_le_div_of_nonneg_right u2 two_pos.le) (by positivity) (by norm_num)
  rw [show ev2 a (x ^ 2 / 4) (rA k H G) / (2 * 3 ^ 42) = ev2 a (x ^ 2 / 4) (rA k H G) / 3 ^ 42 / 2 by ring]
  linarith only [t, s, u1]

/-- **The error of a row.** -/
theorem row_err (h : RowOK k H G q) (hk : k < 8) (hq : ∀ v, 0 ≤ v → v ≤ 1 → |ev1 (4 * v ^ 2) q - 3 ^ 42 * kap v| ≤ 3 ^ 42 / 10 ^ 11 * kap v)
    (hκ : 89 / 100 ≤ kap (rv k a)) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hx : 0 < x) (h2 : x ≤ 2) :
    |rK k H G a x - kV (rv k a) x| ≤ 36 / 10 ^ 10 * kV (rv k a) x := by
  have S0 : (3 : ℝ) ^ 42 ≠ 0 := by positivity
  have p : (0 : ℝ) < 3 ^ 42 := by positivity
  have g0 := gK_pos (two_pos (α := ℝ))
  have v0 : 0 ≤ rv k a := div_nonneg (add_nonneg k.cast_nonneg a0) two_pos.le
  have v4 : rv k a ≤ 4 := by
    have : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hk
    rw [rv]; linarith only [this, a1]
  have dH : ∀ M : List (List ℤ), ∀ y, HasDerivAt (fun y => ev2 a y M / 3 ^ 42) (ev2 a y (dB M) / 3 ^ 42) y := fun M y => (dB_has a y M).div_const _
  have e2 := small_err (v := rv k a) (k := rK k H G a) (d := rD k H G a)
    (r := fun x => gK 2 * (ev2 a (x ^ 2 / 4) (rA k H G) / (2 * 3 ^ 42) + (x ^ 2 / 4) ^ ((k + 1) / 2) * phi (rv k a - ((k + 1) / 2 : ℕ)) (x / 2) *
      (ev2 a (x ^ 2 / 4) (rB k G) / (2 * 3 ^ 42)))) (ε := gK 2 * (5 / 8 / 10 ^ 9)) v0
    (fun x hx _ => ((sK_has (dH H) (dH G) hx).const_mul (gK 2)).congr_deriv (by rw [rD]; ring))
    (fun x hx _ => ((sD_has (v := rv k a) (n := (k + 1) / 2) (dH H) (dH (dB H)) (dH G) (dH (dB G)) hx).const_mul (gK 2)).congr_deriv (by
      rw [rv, rA_ev k H G a S0, rB_ev k G a S0, rK, rv]; ring))
    (fun x hx h2 => by
      rw [abs_mul, abs_of_pos g0]
      exact mul_le_mul_of_nonneg_left (res_le h a0 a1 hx h2) g0.le) hx h2
  -- the start
  set v := rv k a with hv
  have K0 := kV_pos v (two_pos (α := ℝ))
  have q0 := kap_pos v
  have Ke : kV v 2 = gK 2 * kap v := by rw [kap]; field_simp
  have Ke1 : kV (v + 1) 2 = gK 2 * kap (v + 1) := by rw [kap]; field_simp
  have hu : (((k % 2 : ℕ) : ℤ) + a) / 2 + (k / 2 : ℕ) = v := by
    rw [hv, rv, half_eq k, Int.cast_natCast]; ring
  have hu0 : 0 ≤ (((k % 2 : ℕ) : ℤ) + a) / 2 := by positivity
  have hu1 : (((k % 2 : ℕ) : ℤ) + a) / 2 ≤ 1 := by
    have : (((k % 2 : ℕ) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt k two_pos)
    linarith only [this, a1]
  have j0 := jl_ok hq hu0 hu1 (k / 2)
  have j1 := jl_ok hq hu0 hu1 (k / 2 + 1)
  rw [add_comm, hu] at j0
  rw [show ((k / 2 + 1 : ℕ) : ℝ) + (((k % 2 : ℕ) : ℤ) + a) / 2 = v + 1 by rw [Nat.cast_add, Nat.cast_one]; linear_combination hu] at j1
  have w0 := use (b := a) (a := 0) (c := 2 ^ (k / 2)) (by push_cast; ring) h.val le_rfl zero_le_one a0 a1
  have w1 := use (b := a) (a := 0) (c := 2 ^ (k / 2) * 2) (by push_cast; ring) h.slope le_rfl zero_le_one a0 a1
  simp only [ev2, zero_mul, add_zero] at w0 w1
  rw [jVal_ev] at w0
  rw [jSlope_ev] at w1
  have kv : (k : ℝ) + a = 2 * v := by rw [hv, rv]; ring
  rw [kv] at w1
  set h₀ := ev2 a 1 H / 3 ^ 42 with hh0
  set h₁ := ev2 a 1 (dB H) / 3 ^ 42 with hh1
  set g₀ := ev2 a 1 G / 3 ^ 42 with hg0
  have E0 : ev2 a 1 H = 3 ^ 42 * h₀ := by rw [hh0]; field_simp
  have E1 : ev2 a 1 (dB H) = 3 ^ 42 * h₁ := by rw [hh1]; field_simp
  have E2 : ev2 a 1 G = 3 ^ 42 * g₀ := by rw [hg0]; field_simp
  rw [E0] at w0
  rw [E0, E1, E2] at w1
  have m0 : (0 : ℝ) < 2 ^ (k / 2) := by positivity
  -- the value and the slope
  have x0 : |h₀ - kap v| ≤ 1 / 10 ^ 9 + kap v / 10 ^ 11 := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p] at w0
    have t := abs_add_le (2 ^ (k / 2) * (3 ^ 42 * h₀) - ev1 a (jl q ((k % 2 : ℕ) : ℤ) (k / 2)))
      (ev1 a (jl q ((k % 2 : ℕ) : ℤ) (k / 2)) - 2 ^ (k / 2) * (3 ^ 42 * kap v))
    rw [show ∀ X Y Z : ℝ, X - Y + (Y - Z) = X - Z from fun _ _ _ => by ring, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos m0, abs_of_pos p] at t
    refine le_of_mul_le_mul_left ?_ (mul_pos m0 p)
    linarith only [t, w0, j0]
  have x1 : |(2 * h₁ - v * h₀ - g₀) - (v * kap v - 2 * kap (v + 1))| ≤ 1 / 10 ^ 9 + (v * kap v + 2 * kap (v + 1)) / 10 ^ 11 := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p] at w1
    generalize ev1 a (jl q ((k % 2 : ℕ) : ℤ) (k / 2)) = X at *
    generalize ev1 a (jl q ((k % 2 : ℕ) : ℤ) (k / 2 + 1)) = Y at *
    rw [pow_succ] at j1
    have e : 2 ^ (k / 2) * (2 * 3 ^ 42 * ((2 * h₁ - v * h₀ - g₀) - (v * kap v - 2 * kap (v + 1)))) =
      (2 ^ (k / 2) * (4 * (3 ^ 42 * h₁) - 2 * v * (3 ^ 42 * h₀) - 2 * (3 ^ 42 * g₀)) - (2 * v * X - 2 * Y))
        + 2 * v * (X - 2 ^ (k / 2) * (3 ^ 42 * kap v)) - 2 * (Y - 2 ^ (k / 2) * 2 * (3 ^ 42 * kap (v + 1))) := by ring
    have t := abs_sub (2 ^ (k / 2) * (4 * (3 ^ 42 * h₁) - 2 * v * (3 ^ 42 * h₀) - 2 * (3 ^ 42 * g₀)) - (2 * v * X - 2 * Y)
        + 2 * v * (X - 2 ^ (k / 2) * (3 ^ 42 * kap v))) (2 * (Y - 2 ^ (k / 2) * 2 * (3 ^ 42 * kap (v + 1))))
    have t' := abs_add_le (2 ^ (k / 2) * (4 * (3 ^ 42 * h₁) - 2 * v * (3 ^ 42 * h₀) - 2 * (3 ^ 42 * g₀)) - (2 * v * X - 2 * Y))
      (2 * v * (X - 2 ^ (k / 2) * (3 ^ 42 * kap v)))
    rw [← e, abs_mul, abs_of_pos m0, abs_mul, abs_of_pos (mul_pos two_pos p), abs_mul (2 : ℝ), abs_two] at t
    rw [abs_mul (2 * v), abs_of_nonneg (mul_nonneg two_pos.le v0)] at t'
    have s := mul_le_mul_of_nonneg_left j0 (mul_nonneg two_pos.le v0)
    refine le_of_mul_le_mul_left ?_ (mul_pos m0 (mul_pos two_pos p))
    linarith only [t, t', s, w1, j1]
  -- `P(2)`
  have ke : rK k H G a 2 = gK 2 * h₀ := by
    rw [rK, sK, show (2 : ℝ) / 2 = 1 by norm_num, show (2 : ℝ) ^ 2 / 4 = 1 by norm_num, Real.one_rpow, one_pow,
      show ∀ μ : ℝ, phi μ 1 = 0 from fun μ => by rw [phi_int μ one_pos, intervalIntegral.integral_same]]
    ring
  have de : rD k H G a 2 = gK 2 * (2 * h₁ - v * h₀ - g₀) := by
    rw [rD, sD, show (2 : ℝ) / 2 = 1 by norm_num, show (2 : ℝ) ^ 2 / 4 = 1 by norm_num, Real.one_rpow, one_pow,
      show ∀ μ : ℝ, phi μ 1 = 0 from fun μ => by rw [phi_int μ one_pos, intervalIntegral.integral_same]]
    ring
  have kD2 : kD v 2 = gK 2 * (v * kap v - 2 * kap (v + 1)) := by rw [kD, Ke, Ke1]; ring
  have I0 := iV_pos (by linarith only [v0] : -1 < v) (two_pos (α := ℝ))
  have wr := wr_ikD v (two_pos (α := ℝ))
  have iD0 := mul_nonneg (iD_nonneg v0 (two_pos (α := ℝ))) K0.le
  have kd := kD_le v0 (two_pos (α := ℝ))
  have rt : (2 : ℝ) ≤ √(2 ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg v))
  set d := 2 * h₁ - v * h₀ - g₀
  set κ := kap v
  set κ' := kap (v + 1)
  set c := 2 * κ' - v * κ with hc
  have c2 : 2 * κ ≤ c := by
    have := (mul_le_mul_of_nonneg_right rt K0.le).trans (by linarith only [kd] : √(2 ^ 2 + v ^ 2) * kV v 2 ≤ -kD v 2)
    rw [Ke, kD2] at this
    refine le_of_mul_le_mul_left ?_ g0
    rw [hc]; linarith only [this]
  have c0 : 0 < c := by linarith only [c2, q0]
  have ic : gK 2 * iV v 2 * c ≤ 1 := by
    rw [kD2] at wr
    have : gK 2 * iV v 2 * c = -(iV v 2 * (gK 2 * (v * κ - 2 * κ'))) := by rw [hc]; ring
    linarith only [this, wr, iD0]
  have iκ : gK 2 * iV v 2 ≤ 1 / c := (le_div_iff₀ c0).2 ic
  have b1 : |rK k H G a 2 / kV v 2 - 1| = |h₀ - κ| / κ := by
    rw [ke, Ke, ← abs_of_pos q0, ← abs_div, abs_of_pos q0]; congr 1; field_simp
  have b2 : |rD k H G a 2 * kV v 2 - rK k H G a 2 * kD v 2| * (iV v 2 / kV v 2) ≤ (|d + c| + |h₀ - κ| * c / κ) / c := by
    rw [ke, de, kD2, Ke, show gK 2 * d * (gK 2 * κ) - gK 2 * h₀ * (gK 2 * (v * κ - 2 * κ')) = gK 2 ^ 2 * (κ * (d + c) + (h₀ - κ) * c) by rw [hc]; ring,
      abs_mul, abs_of_pos (pow_pos g0 2)]
    have t := abs_add_le (κ * (d + c)) ((h₀ - κ) * c)
    rw [abs_mul, abs_mul, abs_of_pos q0, abs_of_pos c0] at t
    calc _ ≤ gK 2 ^ 2 * (κ * |d + c| + |h₀ - κ| * c) * (iV v 2 / (gK 2 * κ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity)
      _ = (|d + c| + |h₀ - κ| * c / κ) * (gK 2 * iV v 2) := by field_simp
      _ ≤ (|d + c| + |h₀ - κ| * c / κ) * (1 / c) := mul_le_mul_of_nonneg_left iκ (by positivity)
      _ = _ := by ring
  have b3 : gK 2 * (5 / 8 / 10 ^ 9) / kV v 2 = 5 / 8 / 10 ^ 9 / κ := by rw [Ke]; field_simp
  rw [b1, b3] at e2
  have x1' : |d + c| ≤ 1 / 10 ^ 9 + (v * κ + 2 * κ') / 10 ^ 11 := by
    rw [show d + c = d - (v * κ - 2 * κ') by rw [hc]; ring]; exact x1
  have f1 : |h₀ - κ| / κ ≤ 1 / 10 ^ 9 / κ + 1 / 10 ^ 11 := by
    refine (div_le_div_of_nonneg_right x0 q0.le).trans (le_of_eq ?_); field_simp
  have f2 : |d + c| / c ≤ 1 / 10 ^ 9 / (2 * κ) + 5 / 10 ^ 11 := by
    have g1 : (1 : ℝ) / 10 ^ 9 / c ≤ 1 / 10 ^ 9 / (2 * κ) := div_le_div_of_nonneg_left (by norm_num) (by linarith only [q0]) c2
    have g2 : v * κ + 2 * κ' ≤ 5 * c := by
      have := mul_le_mul_of_nonneg_right v4 q0.le
      rw [hc]; rw [hc] at c2; linarith only [this, c2]
    refine (div_le_div_of_nonneg_right x1' c0.le).trans ?_
    rw [add_div]
    refine add_le_add g1 ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [g2]
  have f3 : (|d + c| + |h₀ - κ| * c / κ) / c = |d + c| / c + |h₀ - κ| / κ := by field_simp
  have f4 : 1 / κ ≤ 100 / 89 := by rw [div_le_div_iff₀ q0 (by norm_num)]; linarith only [hκ]
  rw [f3] at b2
  have g1 : (1 : ℝ) / 10 ^ 9 / κ = 1 / 10 ^ 9 * (1 / κ) := by ring
  have g2 : (1 : ℝ) / 10 ^ 9 / (2 * κ) = 1 / 2 / 10 ^ 9 * (1 / κ) := by field_simp
  have g3 : (5 : ℝ) / 8 / 10 ^ 9 / κ = 5 / 8 / 10 ^ 9 * (1 / κ) := by ring
  rw [g1] at f1
  rw [g2] at f2
  rw [g3] at e2
  have fin : |rK k H G a x / kV v x - 1| ≤ 36 / 10 ^ 10 := by linarith only [e2, b2, f1, f2, f4]
  have kx := kV_pos v hx
  have := mul_le_mul_of_nonneg_right fin kx.le
  rwa [← abs_of_pos kx, ← abs_mul, abs_of_pos kx, sub_mul, one_mul, div_mul_cancel₀ _ kx.ne'] at this

end Mathri.Special.BesselV
