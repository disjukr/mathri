/-
`ψ₁(c + h) - ψ₁(c)` for a dyadic `c = a/2^t` against a Taylor polynomial with integer coefficients in multiples of
`2^-100` (`tayOK`, `tayOK_spec`), an error relative to `|h|`: the coefficients come from values of the Hurwitz zeta function
(`Mathri.Real.hzNear`), the rest is `abs_psi1_expand_le`.
-/
module

public import Mathri.Special.Real.HzEncl
public import Mathri.Special.Trigamma.Ser

@[expose] public section

namespace Mathri.Special.Trigamma

open Finset Mathri.Real Mathri.Poly

/-- `Z_j ≈ 2^100·ζ(j + k + 1, c)`. -/
def hzsOK (t a S : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | k, z :: Z => hzNear 100 t a S (k + 1) z (2 ^ 36) && hzsOK t a S (k + 1) Z

/-- The coefficients `s·k·Z_0, -s·(k + 1)·Z_1, …`. -/
def coefs : ℕ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | k, s, z :: Z => s * k * z :: coefs (k + 1) (-s) Z

private theorem hzs_spec {t a S : ℕ} {h : ℝ} (hh : |h| ≤ 1 / 2) : ∀ {k : ℕ} {s : ℤ} {Z : List ℤ}, |(s : ℝ)| = 1 →
    hzsOK t a S k Z = true →
    |∑ j ∈ range Z.length, (s : ℝ) * (-1) ^ j * ((j : ℝ) + k) * hz (j + k + 1) ((a : ℝ) / 2 ^ t) * h ^ j -
      ev (coefs k s Z) h / 2 ^ 100| ≤ (2 * (k : ℝ) + 2) / 2 ^ 64
  | k, s, [], _, _ => by
    simp only [coefs, ev, List.length_nil, range_zero, sum_empty, zero_div, sub_self, abs_zero]; positivity
  | k, s, z :: Z, hs, hk => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
    have a1 := hzNear_spec h1
    have a2 := hzs_spec (s := -s) hh (by push_cast; rwa [abs_neg]) h2
    rw [List.length_cons, sum_range_succ', coefs, ev]
    have e : ∑ j ∈ range Z.length, (s : ℝ) * (-1) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + k) *
        hz (j + 1 + k + 1) ((a : ℝ) / 2 ^ t) * h ^ (j + 1) =
        h * ∑ j ∈ range Z.length, ((-s : ℤ) : ℝ) * (-1) ^ j * ((j : ℝ) + (k + 1 : ℕ)) * hz (j + (k + 1) + 1) ((a : ℝ) / 2 ^ t) * h ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show j + 1 + k + 1 = j + (k + 1) + 1 by ring]; push_cast; ring
    rw [e]
    set X := ∑ j ∈ range Z.length, ((-s : ℤ) : ℝ) * (-1) ^ j * ((j : ℝ) + (k + 1 : ℕ)) * hz (j + (k + 1) + 1) ((a : ℝ) / 2 ^ t) * h ^ j
    set Y := ev (coefs (k + 1) (-s) Z) h
    rw [zero_add]
    push_cast at a1 a2 ⊢
    rw [show h * X + (s : ℝ) * (-1) ^ 0 * (0 + (k : ℝ)) * hz (k + 1) ((a : ℝ) / 2 ^ t) * h ^ 0 - ((s : ℝ) * k * z + h * Y) / 2 ^ 100 =
      h * (X - Y / 2 ^ 100) + s * (k * (hz (k + 1) ((a : ℝ) / 2 ^ t) - z / 2 ^ 100)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hs, one_mul, abs_mul, Nat.abs_cast]
    have a3 := mul_le_mul hh a2 (abs_nonneg _) (by norm_num)
    have a4 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) k)
    norm_num at a3 a4 ⊢
    linarith only [a3, a4]

/-- The coefficients of `ψ₁` at `a/2^t`, from `Z_j ≈ 2^100·ζ(j + 3)` and `z`, the next, which only bounds the rest, for
`|h| ≤ r`, `r = b/2^s`. -/
def tayOK (t a S b s : ℕ) (Z : List ℤ) (z : ℤ) : Bool :=
  hzsOK t a S 2 Z && hzNear 100 t a S (Z.length + 3) z (2 ^ 36) &&
    decide (8 * (b * 2 ^ t) ≤ a * 2 ^ s ∧ 2 * b ≤ 2 ^ s) &&
    decide ((b / 2 ^ s : ℚ) ^ Z.length * (2 * (Z.length + 2) * ((z + 2 ^ 36) / 2 ^ 100)) ≤ 2 / 2 ^ 64)

/-- **The expansion**, relative to `|h|`. -/
theorem tayOK_spec {t a S b s : ℕ} {Z : List ℤ} {z : ℤ} (h : tayOK t a S b s Z z = true) {x : ℝ}
    (hx : |x| ≤ (b : ℝ) / 2 ^ s) :
    |psi1 ((a : ℝ) / 2 ^ t + x) - psi1 ((a : ℝ) / 2 ^ t) - x * (ev (coefs 2 (-1) Z) x / 2 ^ 100)| ≤ |x| * (8 / 2 ^ 64) := by
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  have ha : 0 < a := by
    simp only [hzNear, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h2; exact h2.1.1.2
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h3' : 8 * ((b : ℝ) * 2 ^ t) ≤ a * 2 ^ s := by exact_mod_cast h3
  have h4' : 2 * (b : ℝ) ≤ 2 ^ s := by exact_mod_cast h4
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ t := by positivity
  have hrc : 8 * ((b : ℝ) / 2 ^ s) ≤ (a : ℝ) / 2 ^ t := by
    rw [mul_div_assoc', div_le_div_iff₀ hs ht]; linarith only [h3']
  have hx2 : |x| ≤ 1 / 2 := hx.trans (by rw [div_le_div_iff₀ hs (by norm_num)]; linarith only [h4'])
  have k1 := hzs_spec hx2 (s := -1) (by norm_num) h1
  have k2 := hzNear_spec h2
  have k3 := abs_psi1_expand_le hc hx hrc (Z.length + 1)
  have k5 := (Rat.cast_le (K := ℝ)).2 h5
  push_cast at k1 k2 k3 k5
  set c := (a : ℝ) / 2 ^ t
  set r := (b : ℝ) / 2 ^ s
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have hT : |x| ^ Z.length * (2 * ((Z.length : ℝ) + 2) * hz (Z.length + 3) c) ≤ 2 / 2 ^ 64 := by
    refine le_trans ?_ k5
    have hz1 : hz (Z.length + 3) c ≤ ((z : ℝ) + 2 ^ 36) / 2 ^ 100 := by
      have := (abs_le.1 k2).2
      rw [add_div]; linarith only [this]
    have hz0 : 0 ≤ hz (Z.length + 3) c := tsum_nonneg fun m => by positivity
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx _) (mul_le_mul_of_nonneg_left hz1 (by positivity))
      (by positivity) (pow_nonneg hr0 _)
  have e : ∑ j ∈ range (Z.length + 1), (-1 : ℝ) ^ j * ((j : ℝ) + 1) * hz (j + 2) c * x ^ j =
      x * (∑ j ∈ range Z.length, (-1 : ℝ) * (-1) ^ j * ((j : ℝ) + 2) * hz (j + 2 + 1) c * x ^ j) + psi1 c := by
    rw [sum_range_succ', mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [show j + 1 + 2 = j + 2 + 1 by ring]; push_cast; ring
    · rw [psi1_hz]; simp
  rw [e, pow_succ, show (Z.length : ℝ) + 1 + 1 = Z.length + 2 by ring, show Z.length + 1 + 2 = Z.length + 3 from rfl] at k3
  set X := ∑ j ∈ range Z.length, (-1 : ℝ) * (-1) ^ j * ((j : ℝ) + 2) * hz (j + 2 + 1) c * x ^ j
  rw [show psi1 (c + x) - psi1 c - x * (ev (coefs 2 (-1) Z) x / 2 ^ 100) =
    (psi1 (c + x) - (x * X + psi1 c)) + x * (X - ev (coefs 2 (-1) Z) x / 2 ^ 100) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have q1 := mul_le_mul_of_nonneg_left hT (abs_nonneg x)
  have q2 := mul_le_mul_of_nonneg_left k1 (abs_nonneg x)
  linarith only [k3, q1, q2]

end Mathri.Special.Trigamma
