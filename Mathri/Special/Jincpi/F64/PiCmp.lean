/-
Polynomials with powers of `π` in their coefficients against polynomials with integers: `cmpP` bounds `|c·Q(w·t) - P(t)|` for `c`
and `w` known by an enclosure, `0 ≤ t ≤ 1/2`. The far path of `jincpi` goes so from `8/a` to `1/(πa)` and to turns.
-/
module

public import Mathri.Special.BesselJ.Phase
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.Poly

set_option exponentiation.threshold 3000

/-- Every `|q·c·w^i - p|` is at most `E/2^N`, for `c` in `[u₀, u₁]/2^N` and `w` in `[w₀, w₁]/2^N`. -/
def cmpP (N : ℕ) (w₀ w₁ E : ℤ) : List ℤ → ℤ → ℤ → List ℤ → Bool
  | [], _, _, P => P.isEmpty
  | q :: Q, u₀, u₁, P => match P with
    | [] => false
    | p :: P => decide (|q * u₀ - p * 2 ^ N| ≤ E) && decide (|q * u₁ - p * 2 ^ N| ≤ E) && decide (0 ≤ u₀) &&
        cmpP N w₀ w₁ E Q (u₀ * w₀ / 2 ^ N) (u₁ * w₁ / 2 ^ N + 1) P

private theorem conv {q p u₀ u₁ c E : ℝ} (h0 : |q * u₀ - p| ≤ E) (h1 : |q * u₁ - p| ≤ E) (c0 : u₀ ≤ c) (c1 : c ≤ u₁) : |q * c - p| ≤ E := by
  obtain ⟨a, b⟩ := abs_le.1 h0
  obtain ⟨d, e⟩ := abs_le.1 h1
  rw [abs_le]
  rcases le_total 0 q with hq | hq
  · have := mul_le_mul_of_nonneg_left c0 hq
    have := mul_le_mul_of_nonneg_left c1 hq
    constructor <;> linarith
  · have := mul_le_mul_of_nonpos_left c0 hq
    have := mul_le_mul_of_nonpos_left c1 hq
    constructor <;> linarith

theorem cmpP_spec {N : ℕ} {w₀ w₁ E : ℤ} (hw0 : 0 ≤ w₀) {w t : ℝ} (hw : w₀ ≤ w * 2 ^ N) (hw' : w * 2 ^ N ≤ w₁) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) :
    ∀ {Q P : List ℤ} {u₀ u₁ : ℤ} {c : ℝ}, cmpP N w₀ w₁ E Q u₀ u₁ P = true → 0 ≤ E → u₀ ≤ c * 2 ^ N → c * 2 ^ N ≤ u₁ →
      |c * ev Q (w * t) - ev P t| * 2 ^ N ≤ 2 * E
  | [], P, u₀, u₁, c, h, hE, _, _ => by
    have hE' : (0 : ℝ) ≤ E := by exact_mod_cast hE
    cases P with
    | nil => simp [ev]; exact hE
    | cons p P => simp [cmpP] at h
  | q :: Q, [], u₀, u₁, c, h, _, _, _ => by simp [cmpP] at h
  | q :: Q, p :: P, u₀, u₁, c, h, hE, h0, h1 => by
    simp only [cmpP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a, b⟩, u0⟩, h⟩ := h
    have pN : (0 : ℝ) < 2 ^ N := by positivity
    have pN' : (0 : ℤ) < 2 ^ N := by positivity
    have w0' : (0 : ℝ) ≤ w₀ := by exact_mod_cast hw0
    have u0' : (0 : ℝ) ≤ u₀ := by exact_mod_cast u0
    have m0 : ((u₀ * w₀ / 2 ^ N : ℤ) : ℝ) ≤ c * w * 2 ^ N := by
      have k : ((u₀ * w₀ / 2 ^ N : ℤ) : ℝ) * 2 ^ N ≤ u₀ * w₀ := by exact_mod_cast Int.ediv_mul_le (u₀ * w₀) pN'.ne'
      have m := mul_le_mul h0 hw w0' (u0'.trans h0)
      refine le_of_mul_le_mul_right (k.trans (m.trans_eq ?_)) pN
      ring
    have m1 : c * w * 2 ^ N ≤ ((u₁ * w₁ / 2 ^ N + 1 : ℤ) : ℝ) := by
      have k : (u₁ * w₁ : ℝ) ≤ ((u₁ * w₁ / 2 ^ N + 1 : ℤ) : ℝ) * 2 ^ N := by exact_mod_cast (Int.lt_ediv_add_one_mul_self (u₁ * w₁) pN').le
      have m := mul_le_mul h1 hw' (w0'.trans hw) ((u0'.trans h0).trans h1)
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (m.trans k)) pN
      ring
    have ih := cmpP_spec hw0 hw hw' t0 t1 h hE m0 m1
    have a' : |(q : ℝ) * u₀ - p * 2 ^ N| ≤ E := by exact_mod_cast a
    have b' : |(q : ℝ) * u₁ - p * 2 ^ N| ≤ E := by exact_mod_cast b
    have s := conv a' b' h0 h1
    rw [show (q : ℝ) * (c * 2 ^ N) - p * 2 ^ N = (q * c - p) * 2 ^ N by ring, abs_mul, abs_of_pos pN] at s
    show |c * (q + w * t * ev Q (w * t)) - (p + t * ev P t)| * 2 ^ N ≤ 2 * E
    rw [show c * (q + w * t * ev Q (w * t)) - (p + t * ev P t) = (q * c - p) + t * (c * w * ev Q (w * t) - ev P t) by ring]
    have r := mul_le_mul_of_nonneg_right (abs_add_le ((q : ℝ) * c - p) (t * (c * w * ev Q (w * t) - ev P t))) pN.le
    rw [abs_mul t, abs_of_nonneg t0] at r
    have v := mul_le_mul t1 ih (by positivity) (by norm_num)
    linarith only [r, s, v]

end Mathri.Special.Jincpi.F64
