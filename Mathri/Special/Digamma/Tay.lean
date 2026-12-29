/-
`ψ(c + h) - ψ(c)` for a dyadic `c = a/2^t` against a Taylor polynomial with integer coefficients in
multiples of `2^-100` (`tayOK`, `tayOK_spec`), an error relative to `|h|`: the coefficients are values of the Hurwitz zeta function
(`Mathri.Real.hzNear`), the rest is `abs_psi_expand_le`.
-/
module

public import Mathri.Special.Real.HzEncl
public import Mathri.Special.Digamma.Real

@[expose] public section

namespace Mathri.Special.Digamma

open Finset Mathri.Real Mathri.Poly

/-- `Z_j ≈ 2^100·ζ(j + k, c)`. -/
def hzsOK (t a S : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | k, z :: Z => hzNear 100 t a S k z (2 ^ 36) && hzsOK t a S (k + 1) Z

/-- The signs of the series. -/
def alt : List ℤ → List ℤ
  | [] => []
  | z :: Z => z :: (alt Z).map Neg.neg

private theorem ev_neg (x : ℝ) : ∀ Z : List ℤ, ev (Z.map Neg.neg) x = -ev Z x
  | [] => by simp [ev]
  | z :: Z => by rw [List.map_cons, ev, ev, ev_neg x Z]; push_cast; ring

private theorem hzs_spec {t a S : ℕ} {h : ℝ} (hh : |h| ≤ 1 / 2) : ∀ {k : ℕ} {Z : List ℤ}, hzsOK t a S k Z = true →
    |∑ j ∈ range Z.length, (-1) ^ j * hz (j + k) ((a : ℝ) / 2 ^ t) * h ^ j - ev (alt Z) h / 2 ^ 100| ≤ 2 / 2 ^ 64
  | k, [], _ => by simp only [alt, ev, List.length_nil, range_zero, sum_empty, zero_div, sub_self, abs_zero]; positivity
  | k, z :: Z, hk => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
    have a1 := hzNear_spec h1
    have a2 := hzs_spec hh h2
    rw [List.length_cons, sum_range_succ', alt, ev, ev_neg, pow_zero, pow_zero, zero_add]
    have e : ∑ j ∈ range Z.length, (-1 : ℝ) ^ (j + 1) * hz (j + 1 + k) ((a : ℝ) / 2 ^ t) * h ^ (j + 1) =
        -h * ∑ j ∈ range Z.length, (-1 : ℝ) ^ j * hz (j + (k + 1)) ((a : ℝ) / 2 ^ t) * h ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show j + 1 + k = j + (k + 1) by ring]; ring
    rw [e]
    set X := ∑ j ∈ range Z.length, (-1 : ℝ) ^ j * hz (j + (k + 1)) ((a : ℝ) / 2 ^ t) * h ^ j
    set Y := ev (alt Z) h
    rw [show -h * X + 1 * hz k ((a : ℝ) / 2 ^ t) * 1 - ((z : ℝ) + h * -Y) / 2 ^ 100 =
      -h * (X - Y / 2 ^ 100) + (hz k ((a : ℝ) / 2 ^ t) - z / 2 ^ 100) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg]
    have a3 := mul_le_mul hh a2 (abs_nonneg _) (by norm_num)
    push_cast at a1
    norm_num at a1 a3 ⊢
    linarith only [a1, a3]

/-- The coefficients `Z` of `ψ` at `a/2^t`, the last of which only bounds the rest, for `|h| ≤ r`, `r = b/2^s`. -/
def tayOK (t a S b s : ℕ) (Z : List ℤ) (z : ℤ) : Bool :=
  hzsOK t a S 2 Z && hzNear 100 t a S (Z.length + 2) z (2 ^ 36) &&
    decide (2 * (b * 2 ^ t) ≤ a * 2 ^ s ∧ 2 * b ≤ 2 ^ s) &&
    decide ((b / 2 ^ s : ℚ) ^ Z.length * ((z + 2 ^ 36) / 2 ^ 100) * 2 ≤ 2 / 2 ^ 64)

/-- **The expansion**, relative to `|h|`. -/
theorem tayOK_spec {t a S b s : ℕ} {Z : List ℤ} {z : ℤ} (h : tayOK t a S b s Z z = true) {x : ℝ}
    (hx : |x| ≤ (b : ℝ) / 2 ^ s) :
    |psi ((a : ℝ) / 2 ^ t + x) - psi ((a : ℝ) / 2 ^ t) - x * (ev (alt Z) x / 2 ^ 100)| ≤ |x| * (4 / 2 ^ 64) := by
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  have ha : 0 < a := by
    simp only [hzNear, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h2; exact h2.1.1.2
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h3' : 2 * ((b : ℝ) * 2 ^ t) ≤ a * 2 ^ s := by exact_mod_cast h3
  have h4' : 2 * (b : ℝ) ≤ 2 ^ s := by exact_mod_cast h4
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ t := by positivity
  have hrc : (b : ℝ) / 2 ^ s ≤ (a : ℝ) / 2 ^ t / 2 := by
    rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [h3']
  have hx2 : |x| ≤ 1 / 2 := hx.trans (by rw [div_le_div_iff₀ hs (by norm_num)]; linarith only [h4'])
  have k1 := hzs_spec hx2 h1
  have k2 := hzNear_spec h2
  have k3 := abs_psi_expand_le hc hx (by linarith only [hrc, hc]) Z.length
  have k5 := (Rat.cast_le (K := ℝ)).2 h5
  push_cast at k2 k5
  set c := (a : ℝ) / 2 ^ t
  set r := (b : ℝ) / 2 ^ s
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have hden : 1 / 2 ≤ 1 - r / c := by
    have : r / c ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith only [hrc]
    linarith only [this]
  have hT : r ^ Z.length * hz (Z.length + 2) c / (1 - r / c) ≤ 2 / 2 ^ 64 := by
    refine le_trans ?_ k5
    have hz1 : hz (Z.length + 2) c ≤ ((z : ℝ) + 2 ^ 36) / 2 ^ 100 := by
      have := (abs_le.1 k2).2
      rw [add_div]; linarith only [this]
    have hz0 : 0 ≤ hz (Z.length + 2) c := tsum_nonneg fun m => by positivity
    rw [div_le_iff₀ (by linarith only [hden])]
    have p := mul_le_mul_of_nonneg_left hz1 (pow_nonneg hr0 Z.length)
    have p0 := mul_nonneg (pow_nonneg hr0 Z.length) (hz0.trans hz1)
    have p2 := mul_le_mul_of_nonneg_left hden p0
    linarith only [p, p2]
  have e : ∑ j ∈ range Z.length, (-1 : ℝ) ^ j * hz (j + 2) c * x ^ (j + 1) =
      x * ∑ j ∈ range Z.length, (-1 : ℝ) ^ j * hz (j + 2) c * x ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e] at k3
  set X := ∑ j ∈ range Z.length, (-1 : ℝ) ^ j * hz (j + 2) c * x ^ j
  rw [show psi (c + x) - psi c - x * (ev (alt Z) x / 2 ^ 100) =
    (psi (c + x) - psi c - x * X) + x * (X - ev (alt Z) x / 2 ^ 100) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have q1 := mul_le_mul_of_nonneg_left hT (abs_nonneg x)
  have q2 := mul_le_mul_of_nonneg_left k1 (abs_nonneg x)
  linarith only [k3, q1, q2]

end Mathri.Special.Digamma
