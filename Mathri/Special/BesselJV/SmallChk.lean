/-
Polynomials in `s ∈ [0, 1]` with integer coefficients that vanish at `s = 0`, bounded by `r·s` in the kernel (`bz`), and what is built of them for
`Mathri.Special.BesselJV.SmallSer`, `μ = σ·s/2`: the table of `i!/Γ(μ+i+1)` by its recurrence (`gamOK`), and a row of coefficients of `H` (`rowOK`).
-/
module

public import Mathri.Special.BesselJV.SmallSer
public import Mathri.Special.BesselV.Pol
public import Mathri.Special.BesselJV.BoxAbs
public import Mathri.Special.BesselN.Box
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Mathri.Special.BesselV
open Mathri.Poly (force force_eq)

/-- `|p| ≤ r·s`. -/
def bz (r : ℕ) (p : List ℤ) : Bool := force p fun
  | [] => true
  | c :: q => decide (c = 0) && absF 0 1 1 r q

theorem bz_spec {r : ℕ} {p : List ℤ} (h : bz r p = true) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |ev1 s p| ≤ r * s := by
  rw [bz, force_eq] at h
  cases p with
  | nil => rw [ev1, abs_zero]; positivity
  | cons c q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have a := absF_spec (x := s) one_pos one_pos (by simpa using h0) (by simpa using h1) h.2
    rw [ev1, h.1, Int.cast_zero, zero_add, abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right a h0

/-- The scale of the polynomials. -/
def SD : ℕ := 72

/-- `2·((μ+i+1)·p' - (i+1)·p)`. -/
def stp (σ : ℤ) (i : ℕ) (p p' : List ℤ) : List ℤ := ax (2 * (i + 1 : ℕ)) p' (ax (-(2 * (i + 1 : ℕ))) p (0 :: ax σ p' []))

/-- The table from row `i` on: steps within `e`, `|p| ≤ 8`. -/
def gamOK (σ : ℤ) (e : ℕ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | i, p :: L => decide (p.headD 0 = 2 ^ SD) && bz (7 * 2 ^ SD) (ax 1 p [-2 ^ SD]) &&
    (match L with
      | [] => true
      | p' :: _ => bz e (stp σ i p p')) && gamOK σ e (i + 1) L

theorem gamOK_spec {σ : ℤ} {e : ℕ} {s : ℝ} (hσ : σ ^ 2 = 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ (L : List (List ℤ)) (i : ℕ), gamOK σ e i L = true →
    (∀ p ∈ L.head?, |ev1 s p / 2 ^ SD - gh i (σ * s / 2)| ≤ e / 2 ^ SD * (2 * i + 1) * s) →
    ∀ k p, L[k]? = some p → |ev1 s p / 2 ^ SD - gh (i + k) (σ * s / 2)| ≤ e / 2 ^ SD * (2 * (i + k : ℕ) + 1) * s ∧ |ev1 s p / 2 ^ SD| ≤ 8
  | [], i, _, _, k, p, hk => by simp at hk
  | q :: L, i, h, hq, k, p, hk => by
    have S0 : (0 : ℝ) < 2 ^ SD := by positivity
    unfold gamOK at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, b⟩, c⟩, d⟩ := h
    have hq1 := hq q (by simp)
    cases k with
    | zero =>
      obtain rfl : q = p := by simpa using hk
      refine ⟨by simpa using hq1, ?_⟩
      have b := bz_spec b h0 h1
      rw [ax_ev, ev1, ev1] at b; push_cast at b
      rw [abs_div, abs_of_pos S0, div_le_iff₀ S0]
      have := abs_le.1 b
      have t := mul_le_mul_of_nonneg_left h1 S0.le
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, t]
    | succ k =>
      have hk : L[k]? = some p := by simpa using hk
      rw [show i + (k + 1) = i + 1 + k by ring]
      refine gamOK_spec hσ h0 h1 L (i + 1) d (fun p' hp' => ?_) k p hk
      cases L with
      | nil => simp at hp'
      | cons p₁ L =>
        obtain rfl : p₁ = p' := by simpa using hp'
        have c := bz_spec c h0 h1
        rw [stp, ax_ev, ax_ev, ev1, ax_ev, ev1] at c
        push_cast at c
        have m : |(σ : ℝ) * s / 2| ≤ 1 / 2 := by
          have : |(σ : ℝ)| = 1 := by
            have : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast hσ
            rw [← Real.sqrt_sq_eq_abs, this, Real.sqrt_one]
          rw [abs_div, abs_mul, this, one_mul, abs_of_nonneg h0, abs_two]; linarith only [h1]
        refine gh_err (r := e / 2 ^ SD / 2) m h0 hq1 ?_ le_rfl
        rw [show (σ * s / 2 + i + 1) * (ev1 s p₁ / 2 ^ SD) - (i + 1) * (ev1 s q / 2 ^ SD) =
          (2 * (i + 1) * ev1 s p₁ + (-(2 * (i + 1)) * ev1 s q + (0 + s * (σ * ev1 s p₁ + 0)))) / 2 ^ SD / 2 by ring, abs_div, abs_div, abs_two, abs_of_pos S0,
          show (e : ℝ) / 2 ^ SD / 2 * s = e * s / 2 ^ SD / 2 by ring]
        gcongr

end Mathri.Special.BesselJV
