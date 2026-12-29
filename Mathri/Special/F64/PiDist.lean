/-
How close a number of 53 bits can come to a multiple of π in one binade: `Mathri.F64.dist_of_binades` for one row alone.
-/
module

public import Mathri.F64.PiDist

@[expose] public section

namespace Mathri.Special.F64

open Mathri.F64
open Mathri.F32 (pow2Q pow2Q_cast gap_of_bounds)

/-- The row of one binade. -/
theorem dist_of_row {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {row : ℤ × ℤ × ℤ × ℤ × ℤ} (hrow : binadeOK lo hi δ row = true) {x : ℝ} (hx : OnGrid x)
    (hE : (2 : ℝ) ^ row.1 ≤ |x|) (hE1 : |x| < 2 ^ (row.1 + 1)) (k : ℤ) (hk0 : k ≠ 0) :
    (δ : ℝ) ≤ |x - k * Real.pi| := by
  obtain ⟨E, p₁, q₁, p₂, q₂⟩ := row
  simp only [binadeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at hrow
  obtain ⟨hq₁, hq, hlo0, hδ0, hdet, hfar, hsign⟩ := hrow
  simp only at hE hE1
  have hpos : (0 : ℝ) < 2 ^ (52 - E) := by positivity
  have hq2 : (0 : ℝ) < 2 ^ (E - 52) := by positivity
  have hinv : (2 : ℝ) ^ (E - 52) * 2 ^ (52 - E) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hlor : (0 : ℝ) < lo := by exact_mod_cast hlo0
  have hfar' : (2 : ℝ) ^ (E + 1) + δ ≤ q₂ * lo := by
    have : (((pow2Q (E + 1) + δ : ℚ)) : ℝ) ≤ ((q₂ * lo : ℚ) : ℝ) := by exact_mod_cast hfar
    push_cast at this; rwa [pow2Q_cast] at this
  have hsign' : ((δ : ℝ) * 2 ^ (52 - E) ≤ p₁ - q₁ * (hi * 2 ^ (52 - E)) ∧
        (p₂ : ℝ) - q₂ * (lo * 2 ^ (52 - E)) ≤ 0) ∨
      ((δ : ℝ) * 2 ^ (52 - E) ≤ q₁ * (lo * 2 ^ (52 - E)) - p₁ ∧
        (0 : ℝ) ≤ p₂ - q₂ * (hi * 2 ^ (52 - E))) := by
    rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
    · left
      have a' : ((δ * pow2Q (52 - E) : ℚ) : ℝ) ≤ ((p₁ - q₁ * (hi * pow2Q (52 - E)) : ℚ) : ℝ) := by
        exact_mod_cast a
      have b' : ((p₂ - q₂ * (lo * pow2Q (52 - E)) : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast b
      push_cast at a' b'; rw [pow2Q_cast] at a' b'; exact ⟨a', b'⟩
    · right
      have a' : ((δ * pow2Q (52 - E) : ℚ) : ℝ) ≤ ((q₁ * (lo * pow2Q (52 - E)) - p₁ : ℚ) : ℝ) := by
        exact_mod_cast a
      have b' : ((0 : ℚ) : ℝ) ≤ ((p₂ - q₂ * (hi * pow2Q (52 - E)) : ℚ) : ℝ) := by exact_mod_cast b
      push_cast at a' b'; rw [pow2Q_cast] at a' b'; exact ⟨a', b'⟩
  -- reduce to `k > 0`
  wlog hkpos : 0 < k generalizing x k
  · have hx' : OnGrid (-x) := by
      obtain ⟨m, e, rfl, hm, he⟩ := hx
      exact ⟨-m, e, by push_cast; ring, by rwa [abs_neg], he⟩
    have := this hx' (-k) (neg_ne_zero.2 hk0) (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
    rwa [show -x - ((-k : ℤ) : ℝ) * Real.pi = -(x - k * Real.pi) by push_cast; ring,
      abs_neg] at this
  -- far multiples
  by_cases hkq : q₂ ≤ k
  · have h1 : (q₂ : ℝ) * lo ≤ k * Real.pi :=
      mul_le_mul (by exact_mod_cast hkq) hlo.le hlor.le (by exact_mod_cast hkpos.le)
    rw [abs_sub_comm, abs_of_pos (by linarith [le_abs_self x])]
    linarith [le_abs_self x]
  replace hkq := lt_of_not_ge hkq
  -- the binary64 grid point and the gap
  obtain ⟨m, hm⟩ := exists_int_of_le hx E hE
  have hscale : x - k * Real.pi = 2 ^ (E - 52) * ((m : ℝ) - k * (Real.pi * 2 ^ (52 - E))) := by
    rw [hm]; linear_combination ((k : ℝ) * Real.pi) * hinv
  have hgap := gap_of_bounds (β := Real.pi * 2 ^ (52 - E)) (mul_lt_mul_of_pos_right hlo hpos)
    (mul_lt_mul_of_pos_right hhi hpos) (mul_pos hδr hpos) hq₁ hq hdet hsign' m k hkpos hkq
  rw [hscale, abs_mul, abs_of_pos hq2]
  calc (δ : ℝ) = 2 ^ (E - 52) * (δ * 2 ^ (52 - E)) := by
        rw [← mul_assoc, mul_comm _ (δ : ℝ), mul_assoc, hinv, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap hq2.le

end Mathri.Special.F64
