/-
The sum of the errors of the program of the oscillating region against its promise, in real numbers. Units: `2^-53` of the amplitude `√(2u/π)`. `w` is the value and `m`
minus its derivative by the phase, `D` the term `|x·f'|`, `X = 1 + n²/r²` (`os_bud`).
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

/-- `e₀` holds the rounding errors and those of `P` and `Q` at an extremum, and the square of the phase error; `37/10` those that go with `m`; `p` the phase error. The two
cases: `r ≤ 2^26`, where that square is nothing, and `r ≥ 2^26`, where `X` is small against `r` and `P` has its small error. -/
theorem os_bud {w m D r X p e₀ E : ℝ} (h1 : 997 / 1000 ≤ w ^ 2 + m ^ 2) (h2 : |w| ≤ 1002 / 1000) (r0 : 228 / 10 ≤ r) (X0 : 0 ≤ X) (D0 : 0 ≤ D)
    (hD : r * |m| - X * (|w| / 2 + 30 / 1000) ≤ D) (p0 : 0 ≤ p) (p1 : p ≤ 22 / 1000 * r) (p2 : p * X ≤ 36 / 1000 * r)
    (hE : E ≤ e₀ + 37 / 10 * |m| + p * |m|) (c : e₀ ≤ 29 / 100 ∧ X ≤ 68 / 1000 * r ∨ e₀ ≤ 41 / 100 ∧ X ≤ r / 1000) :
    E ≤ 95 / 100 * max ((|w| + D) / 2) D := by
  have a0 := abs_nonneg w
  have b0 := abs_nonneg m
  have rp : 0 < r := by linarith only [r0]
  rw [← sq_abs w, ← sq_abs m] at h1
  generalize |w| = v at *
  generalize |m| = μ at *
  have L := mul_le_mul_of_nonneg_left (le_max_left ((v + D) / 2) D) (by norm_num : (0 : ℝ) ≤ 95 / 100)
  refine le_trans ?_ L
  -- the phase
  have hp : p * μ ≤ 22 / 1000 * D + 20 / 1000 := by
    refine le_of_mul_le_mul_left ?_ rp
    have a := mul_le_mul_of_nonneg_left hD p0
    have b := mul_le_mul_of_nonneg_right p1 D0
    have c := mul_le_mul_of_nonneg_right p2 (by linarith only [a0] : 0 ≤ v / 2 + 30 / 1000)
    have d := mul_le_mul_of_nonneg_left (by linarith only [h2] : v / 2 + 30 / 1000 ≤ 531 / 1000) (by linarith only [rp] : 0 ≤ 36 / 1000 * r)
    linarith only [a, b, c, d, rp]
  have s : 998 / 1000 ≤ v + μ := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    linarith only [h1, mul_nonneg a0 b0]
  have small : ∀ {t : ℝ}, μ ≤ t → t ≤ 1 / 25 → 997 / 1000 ≤ v := fun h t1 => by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) a0 ?_
    have := pow_le_pow_left₀ b0 (h.trans t1) 2
    linarith only [h1, this]
  have xw := fun {ρ : ℝ} (h : X ≤ ρ * r) => mul_le_mul h (by linarith only [h2] : v / 2 + 30 / 1000 ≤ 531 / 1000) (by linarith only [a0]) (X0.trans h)
  rcases c with ⟨e1, x1⟩ | ⟨e1, x1⟩
  · rcases le_total μ (1 / 25) with c | c
    · have := small c le_rfl; linarith only [this, hE, hp, e1, c, D0]
    · have a := xw x1
      have b := mul_le_mul_of_nonneg_right r0 (by linarith only [c] : 0 ≤ μ - 362 / 10000)
      linarith only [a, b, hD, hE, hp, e1, c, s, rp]
  · rcases le_total μ (1 / 100) with c | c
    · have := small c (by norm_num); linarith only [this, hE, hp, e1, c, D0]
    · have a := xw (by linarith only [x1] : X ≤ 1 / 1000 * r)
      have b := mul_le_mul_of_nonneg_right r0 (by linarith only [c] : 0 ≤ μ - 531 / 1000000)
      linarith only [a, b, hD, hE, hp, e1, c, s, rp]

/-- The sum itself, the same for `J` and `Y`, with and without FMA: `eP`, `eQ` the errors of `P` and `Q` as computed, `eR` the rounding errors of the sum and of the
amplitude, `p` the error of the reduced phase, `s` the sine, `m = P s + Q c`, all in units of `2^-53` of the amplitude. For `r ≤ 2^26` the bound of `p` is `22/1000·r`; above
it is `162/10000·2^32`, and `P` is in the strip of small `u` and `g`. -/
theorem os_sum {s m r eP eQ eR p X : ℝ} (hs : |s| ≤ 1001 / 1000 * |m| + 113 / 10000) (p0 : 0 ≤ p) (hQ : eQ ≤ 364 / 100) (hR : eR ≤ 5 / 100)
    (c : eP ≤ 162 / 1000 ∧ r ≤ 2 ^ 26 ∧ p ≤ 22 / 1000 * r + 1 / 100 ∧ X ≤ 68 / 1000 * r ∨ eP ≤ 4 / 100 ∧ p ≤ 162 / 10000 * 2 ^ 32 + 1 / 100 ∧ X ≤ r / 1000) :
    ∃ e₀, eP + eQ * |s| + eR + p * |m| + p ^ 2 / 2 ^ 54 ≤ e₀ + 37 / 10 * |m| + p * |m| ∧
      (e₀ ≤ 29 / 100 ∧ X ≤ 68 / 1000 * r ∨ e₀ ≤ 41 / 100 ∧ X ≤ r / 1000) := by
  have b0 := abs_nonneg m
  have a : eQ * |s| ≤ 364 / 100 * (1001 / 1000 * |m| + 113 / 10000) := mul_le_mul hQ hs (abs_nonneg s) (by norm_num)
  rcases c with ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩
  · have q := pow_le_pow_left₀ p0 (by linarith only [h2, h3] : p ≤ 22 / 1000 * 2 ^ 26 + 1 / 100) 2
    exact ⟨29 / 100, by linarith only [a, q, h1, hR, b0], .inl ⟨le_rfl, h4⟩⟩
  · have q := pow_le_pow_left₀ p0 h3 2
    exact ⟨41 / 100, by linarith only [a, q, h1, hR, b0], .inr ⟨le_rfl, h4⟩⟩

end Mathri.Special.BesselN.F64
