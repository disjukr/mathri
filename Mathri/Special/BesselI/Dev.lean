/-
Taylor polynomials with integer coefficients from balls: `dev σ t L S` bounds
`2^(P+100)·Σ ±2^σ·α_k·z^k - 2^P·S(z)` for `|z| ≤ 1`, where the balls `L` hold `α` and the signs alternate from `t` on
(`dev_ok`); `tail_le` is the rest of Taylor's formula (`Mathri.Special.Laplace.lap_taylor`) relative to `|z|`, and
`lapI_le`, `lapK_le` bound the transforms where it needs them.
-/
module

public import Mathri.Special.BesselK.Anchor

@[expose] public section

namespace Mathri.Special.BesselI

open Finset Mathri.Poly Mathri.Special.Ball Mathri.Special.Laplace

variable {P : ℕ}

/-- The distance of the coefficients, for lists of one length. -/
def dev (P σ : ℕ) : Bool → List B → List ℤ → ℕ
  | _, [], [] => 0
  | t, b :: L, s :: S => forceN (((if t then b.m else -b.m) * ((2 ^ (σ + 100) : ℕ) : ℤ) - s * ((2 ^ P : ℕ) : ℤ)).natAbs +
      b.r * 2 ^ (σ + 100)) fun e => e + dev P σ (!t) L S
  | _, _, _ => 0

/-- `Σ_{k<n} f k·z^k`. -/
noncomputable def sm (f : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ := ∑ k ∈ range n, f k * z ^ k

theorem sm_succ (f : ℕ → ℝ) (n : ℕ) (z : ℝ) : sm f (n + 1) z = f 0 + z * sm (fun k => f (k + 1)) n z := by
  rw [sm, sum_range_succ', sm, mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun k _ => by ring

/-- `±1`. -/
def sgn (t : Bool) : ℝ := if t then 1 else -1

theorem dev_ok {σ : ℕ} {z : ℝ} (hz : |z| ≤ 1) : ∀ (L : List B) (S : List ℤ) (t : Bool) (α : ℕ → ℝ), Holds P α L →
    L.length = S.length →
    |2 ^ (P + 100) * (2 ^ σ * (sgn t * sm (fun k => (-1) ^ k * α k) L.length z)) - 2 ^ P * ev S z| ≤ dev P σ t L S
  | [], [], _, _, _, _ => by
    rw [List.length_nil, sm, sum_range_zero, ev, mul_zero, mul_zero, mul_zero, mul_zero, sub_zero, abs_zero]
    exact Nat.cast_nonneg _
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | b :: L, s :: S, t, α, h, hl => by
    have ih := dev_ok (σ := σ) hz L S (!t) (fun k => α (k + 1)) h.2 (by simpa using hl)
    have hb : |2 ^ P * α 0 - b.m| ≤ b.r := h.1
    have e1 : sm (fun k => (-1) ^ (k + 1) * α (k + 1)) L.length z = -sm (fun k => (-1) ^ k * α (k + 1)) L.length z := by
      rw [sm, sm, ← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
    have e2 : sgn (!t) = -sgn t := by cases t <;> simp [sgn]
    simp only [dev, forceN_eq, List.length_cons, ev]
    rw [sm_succ, e1]
    rw [e2] at ih
    set w := sm (fun k => (-1) ^ k * α (k + 1)) L.length z
    have h1 := mul_le_mul_of_nonneg_left ih (abs_nonneg z)
    rw [← abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 ^ (σ + 100))
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (σ + 100)), ← abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (σ + 100))] at h2
    have h3 : |sgn t| = 1 := by cases t <;> simp [sgn]
    have h4 : (((if t then b.m else -b.m) * ((2 ^ (σ + 100) : ℕ) : ℤ) - s * ((2 ^ P : ℕ) : ℤ) : ℤ) : ℝ) =
        sgn t * b.m * 2 ^ (σ + 100) - s * 2 ^ P := by cases t <;> · simp only [sgn]; push_cast; simp
    have h5 : ((((if t then b.m else -b.m) * ((2 ^ (σ + 100) : ℕ) : ℤ) - s * ((2 ^ P : ℕ) : ℤ)).natAbs : ℕ) : ℝ) =
        |sgn t * b.m * 2 ^ (σ + 100) - s * 2 ^ P| := by rw [Nat.cast_natAbs, Int.cast_abs, h4]
    have h6 : |z| * dev P σ (!t) L S ≤ dev P σ (!t) L S := mul_le_of_le_one_left (Nat.cast_nonneg _) hz
    have h7 : |sgn t * (2 ^ (σ + 100) * (2 ^ P * α 0 - b.m))| ≤ 2 ^ (σ + 100) * b.r := by rw [abs_mul, h3, one_mul]; exact h2
    rw [Nat.cast_add, Nat.cast_add, h5]
    rw [show 2 ^ (P + 100) * (2 ^ σ * (sgn t * ((-1) ^ 0 * α 0 + z * -w))) - 2 ^ P * ((s : ℝ) + z * ev S z) =
      sgn t * (2 ^ (σ + 100) * (2 ^ P * α 0 - b.m)) + (sgn t * b.m * 2 ^ (σ + 100) - s * 2 ^ P) +
        z * (2 ^ (P + 100) * (2 ^ σ * (-sgn t * w)) - 2 ^ P * ev S z) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    push_cast
    linarith only [h1, h6, h7]

/-! ## The rest -/

/-- The rest of Taylor's formula, relative to `|z|`. -/
theorem tail_le {z ρ η M L : ℝ} {N : ℕ} (hz : |z| ≤ ρ) (hη : 0 < η) (hL : 0 ≤ L) (hM : L ≤ M) :
    (|z| / η) ^ (N + 1) * L ≤ |z| * (ρ ^ N / η ^ (N + 1) * M) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg z) hz N
  have h2 : |z| ^ N * L ≤ ρ ^ N * M := mul_le_mul h1 hM hL (by have := (abs_nonneg z).trans hz; positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg z) (by positivity : 0 ≤ η ^ (N + 1)))
  rw [div_pow, pow_succ |z|]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)) <;> ring

theorem lapI_le (n : ℕ) {x : ℝ} (hx : -1 ≤ x) : lapI n 0 x ≤ 8 := by
  have h1 : lapI n 0 x ≤ lapI n 0 (-1) := mom_anti (lapI_ok n (-2)) (by norm_num) hx 0
  have h2 := E_tail (ic_small n) (1 / 4) (N := 1) (w := fun k => ic n k * (1 / 4) ^ k)
    (fun k _ => (abs_of_nonneg (mul_nonneg (ic_pos n k).le (by positivity))).le)
    (ic_half (by norm_num) (by norm_num) n)
  have h3 : ∀ k, ic n k ≤ 1 := fun k => by
    have := (le_abs_self _).trans (ic_small n k)
    refine this.trans (div_le_self zero_le_one ?_)
    exact_mod_cast Nat.factorial_pos k
  rw [sum_range_one, pow_zero, mul_one, pow_one] at h2
  have h4 : E (ic n) (1 / 4) ≤ 2 := by linarith only [(abs_le.1 h2).2, h3 0, h3 1]
  refine h1.trans ?_
  rw [lapI_zero_eq, neg_neg, show ((-1 : ℝ)) ^ 2 / 4 = 1 / 4 by norm_num]
  have h5 : E (ic n) (1 / 4) / 2 ^ n ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith only [h4, this]
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos 1).le
  linarith only [h6, Real.exp_one_lt_d9]

theorem lapI_nonneg (n k : ℕ) (x : ℝ) : 0 ≤ lapI n k x := mom_nonneg (lapI_ok n x) k x

/-- **Taylor's formula for `lapI`**: with `β k = (-1)^k·lapI n k c/k!`. -/
theorem lapI_taylor (n : ℕ) {c z ρ η : ℝ} (hη : 0 < η) (hz : |z| ≤ ρ) (h1 : -1 ≤ c - ρ - η) (N : ℕ) :
    |lapI n 0 (c + z) - sm (fun k => (-1) ^ k * (lapI n k c / k.factorial)) (N + 1) z| ≤
      |z| * (ρ ^ N / η ^ (N + 1) * 8) := by
  have h := lap_taylor (c := c) hη hz (lapI_ok n _) (N + 1)
  refine le_trans (le_of_eq ?_) (h.trans (tail_le hz hη (lapI_nonneg n 0 _) (lapI_le n h1)))
  rw [sm, lapI]
  congr 2
  exact sum_congr rfl fun k _ => by rw [lapI]; ring

end Mathri.Special.BesselI

namespace Mathri.Special.BesselK

open Finset Mathri.Poly Mathri.Special.Ball Mathri.Special.Laplace Mathri.Special.BesselI

theorem lapK_ok {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 0 < x) : Ok (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (fun t => Real.cosh t - 1) (fun t => Real.cosh (n * t)) x := by
  interval_cases n
  · exact lapK_ok0 hx
  · exact lapK_ok1 hx
  · exact lapK_ok2 hx

theorem lapK_le {n : ℕ} (hn : n ≤ 2) {x : ℝ} (hx : 1 / 8 ≤ x) : 0 ≤ lapK n 0 x ∧ lapK n 0 x ≤ 256 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  refine ⟨mom_nonneg (lapK_ok hn hx0) 0 x, ?_⟩
  have h1 := lapK_nonneg hx0 0
  have h2 := lapK_nonneg hx0 1
  have h3 := lapK_rec hx0 0
  have hb := (mul_kR_one_bounds hx0).2
  rw [kR_eq_lap, lapK_one hx0, mul_left_comm] at hb
  have hb' := le_of_mul_le_mul_left hb (Real.exp_pos _)
  simp only [zero_add, Nat.cast_zero, mul_zero, one_mul] at h3 hb'
  have h4 : lapK 0 0 x + lapK 0 1 x ≤ 9 := by nlinarith only [hb', hx, h1, h2]
  interval_cases n
  · linarith only [h4, h2]
  · rw [lapK_one hx0]; simp only [zero_add]; linarith only [h4]
  · rw [lapK_two hx0]; simp only [zero_add]
    have h5 : x * (lapK 0 0 x + 4 * lapK 0 1 x + 2 * lapK 0 2 x) = x * lapK 0 0 x + 2 * (lapK 0 0 x + lapK 0 1 x) := by
      linear_combination 2 * h3
    have h6 : x * (lapK 0 0 x + 4 * lapK 0 1 x + 2 * lapK 0 2 x) ≤ x * 256 := by
      rw [h5]; nlinarith only [h4, hx, h1, h2, mul_nonneg hx0.le h2]
    exact le_of_mul_le_mul_left h6 hx0

/-- **Taylor's formula for `lapK`.** -/
theorem lapK_taylor {n : ℕ} (hn : n ≤ 2) {c z ρ η : ℝ} (hη : 0 < η) (hz : |z| ≤ ρ) (h1 : 1 / 8 ≤ c - ρ - η) (N : ℕ) :
    |lapK n 0 (c + z) - sm (fun k => (-1) ^ k * (lapK n k c / k.factorial)) (N + 1) z| ≤
      |z| * (ρ ^ N / η ^ (N + 1) * 256) := by
  have h := lap_taylor (c := c) hη hz (lapK_ok hn (lt_of_lt_of_le (by norm_num) h1)) (N + 1)
  obtain ⟨b0, b1⟩ := lapK_le hn h1
  refine le_trans (le_of_eq ?_) (h.trans (tail_le hz hη b0 b1))
  rw [sm, lapK]
  congr 2
  exact sum_congr rfl fun k _ => by rw [lapK]; ring

end Mathri.Special.BesselK
