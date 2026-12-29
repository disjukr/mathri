/-
The exponent `λ - 1 - log λ` (`expT`) over the reals: its parts after the reduction `λ = (1 + d)·2^k`, `r = iv·(1 + d) - 1` (`expT_split`), and
lower bounds near 1 and away from it.
-/
module

public import Mathri.Special.GammaInc.LogReal
public import Mathri.F64.Ops
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 FloatLib.Floats

/-- `λ - 1 - log λ`. -/
noncomputable def expT (l : ℝ) : ℝ := l - 1 - Real.log l

theorem expT_split {l d iv : ℝ} {k : ℤ} (hd : 0 < 1 + d) (hi : 0 < iv) (hl : l = (1 + d) * 2 ^ k) :
    expT l = (l - (1 + d)) - k * Real.log 2 + (1 - iv + Real.log iv) + (1 - iv) * d + lgr (-(1 - iv) + iv * d) := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  unfold expT lgr
  rw [show 1 + (-(1 - iv) + iv * d) = iv * (1 + d) by ring, Real.log_mul hi.ne' hd.ne']
  nth_rw 2 [hl]
  rw [Real.log_mul hd.ne' p.ne', Real.log_zpow]
  ring

/-- Near 1. -/
theorem expT_ge {d : ℝ} (h1 : -(1 / 2) ≤ d) (h2 : d ≤ 1 / 2) : d ^ 2 * (1 / 2 - d / 3) ≤ expT (1 + d) := by
  let f : ℝ → ℝ := fun x => x - Real.log (1 + x) - x ^ 2 * (1 / 2 - x / 3)
  have D : ∀ x : ℝ, -1 < x → HasDerivAt f (x ^ 3 / (1 + x)) x := fun x hx => by
    have p : 1 + x ≠ 0 := by linarith only [hx]
    have a := ((hasDerivAt_id x).const_add 1).log p
    have b := ((hasDerivAt_id x).sub a).sub (((hasDerivAt_id x).pow 2).mul (((hasDerivAt_id x).div_const 3).const_sub (1 / 2)))
    refine HasDerivAt.congr_deriv (f := f) b ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  have C : ContinuousOn f (Set.Icc (-(1 / 2)) (1 / 2)) := fun x hx => (D x (by linarith only [hx.1])).continuousAt.continuousWithinAt
  have f0 : f 0 = 0 := by simp [f]
  have key : 0 ≤ f d := by
    rcases le_total 0 d with h | h
    · have M : MonotoneOn f (Set.Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (C.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
        (fun x hx => by rw [interior_Icc] at hx; exact (D x (by linarith only [hx.1])).differentiableAt.differentiableWithinAt)
        fun x hx => by
          rw [interior_Icc] at hx; rw [(D x (by linarith only [hx.1])).deriv]
          exact div_nonneg (pow_nonneg hx.1.le 3) (by linarith only [hx.1])
      rw [← f0]; exact M ⟨le_rfl, by norm_num⟩ ⟨h, h2⟩ h
    · have M : AntitoneOn f (Set.Icc (-(1 / 2)) 0) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (C.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
        (fun x hx => by rw [interior_Icc] at hx; exact (D x (by linarith only [hx.1])).differentiableAt.differentiableWithinAt)
        fun x hx => by
          rw [interior_Icc] at hx; rw [(D x (by linarith only [hx.1])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) hx.2.le) (by linarith only [hx.1])
      rw [← f0]; exact M ⟨h1, h⟩ ⟨by norm_num, le_rfl⟩ h
  simp only [f] at key
  unfold expT; linarith only [key]

/-- The tangent at `c`. -/
private theorem expT_tan {l c : ℝ} (h0 : 0 < l) (hc : 0 < c) (h : 0 ≤ (l - c) * (1 - 1 / c)) : expT c ≤ expT l := by
  have := Real.log_le_sub_one_of_pos (div_pos h0 hc)
  rw [Real.log_div h0.ne' hc.ne'] at this
  have e : (l - c) * (1 - 1 / c) = l - c - (l / c - 1) := by field_simp
  unfold expT; linarith only [this, h, e]

/-- Away from 1. -/
theorem expT_far {l : ℝ} (h0 : 0 < l) (h : l ≤ 72 / 100 ∨ 138 / 100 ≤ l) : 4 / 100 ≤ expT l := by
  rcases h with h | h
  · refine le_trans ?_ (expT_tan h0 (by norm_num : (0 : ℝ) < 72 / 100) (mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (by norm_num)))
    have := expT_ge (d := -(28 / 100)) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  · refine le_trans ?_ (expT_tan h0 (by norm_num : (0 : ℝ) < 138 / 100) (mul_nonneg (by linarith only [h]) (by norm_num)))
    have := expT_ge (d := 38 / 100) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith only [this]

theorem expT_large {l : ℝ} (h : 64 ≤ l) : l / 2 ≤ expT l := by
  unfold expT
  have h0 : 0 < l := by linarith only [h]
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < l / 4)
  rw [Real.log_div h0.ne' (by norm_num)] at this
  have l4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith only [this, ‹Real.log l - Real.log 4 ≤ _›, l4, h]

theorem expT_nonneg {l : ℝ} (h : 0 < l) : 0 ≤ expT l := by
  have := Real.log_le_sub_one_of_pos h; unfold expT; linarith only [this]

/-- A double of magnitude at least `2^-j` is a multiple of `2^-(j+52)`. -/
theorem grid_of_ge {x : ℝ} (hx : OnGrid x) {j : ℕ} (h : 1 / 2 ^ j ≤ |x|) : ∃ k : ℤ, x * 2 ^ (j + 52) = k := by
  obtain ⟨m, e, rfl, hm, -⟩ := hx
  have hmR : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have pe : (0 : ℝ) < 2 ^ e := by positivity
  have h1 : (2 : ℝ) ^ (-(j : ℤ)) < 2 ^ (53 + e) := by
    calc (2 : ℝ) ^ (-(j : ℤ)) = 1 / 2 ^ j := by rw [zpow_neg, zpow_natCast, one_div]
      _ ≤ |(m : ℝ) * 2 ^ e| := h
      _ = |(m : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos pe]
      _ < 2 ^ 53 * 2 ^ e := mul_lt_mul_of_pos_right hmR pe
      _ = 2 ^ (53 + e) := by rw [zpow_add₀ two_ne_zero]; norm_num
  have hK : -(j : ℤ) < 53 + e := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  refine ⟨m * 2 ^ (e + (j + 52)).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) (j + 52), ← zpow_natCast (2 : ℝ) (e + _).toNat, ← zpow_add₀ two_ne_zero]
  congr 2
  push_cast
  omega

/-- Two doubles close to each other are equal or differ by `2^-54` of their size. -/
theorem sep {a x : ℝ} (ha : OnGrid a) (hx : OnGrid x) (h1 : 1 ≤ a) (h2 : a / 2 ≤ x) (hne : x ≠ a) : 1 / 2 ^ 54 * a ≤ |x - a| := by
  have a0 : 0 < a := by linarith only [h1]
  obtain ⟨K, k1, k2⟩ := exists_nat_pow_near h1 one_lt_two
  -- both are multiples of `2^(K-53)`: scale by `2^-K`
  have pK : (0 : ℝ) < 2 ^ K := by positivity
  have sc : ∀ {y : ℝ}, OnGrid y → (2 : ℝ) ^ K / 2 ≤ |y| → ∃ n : ℤ, y * 2 ^ 53 = n * 2 ^ K := fun {y} hy h => by
    obtain ⟨m, e, rfl, hm, -⟩ := hy
    have hmR : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
    have pe : (0 : ℝ) < 2 ^ e := by positivity
    have h1 : (2 : ℝ) ^ ((K : ℤ) - 1) < 2 ^ (53 + e) := by
      calc (2 : ℝ) ^ ((K : ℤ) - 1) = 2 ^ K / 2 := by rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
        _ ≤ |(m : ℝ) * 2 ^ e| := h
        _ = |(m : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos pe]
        _ < 2 ^ 53 * 2 ^ e := mul_lt_mul_of_pos_right hmR pe
        _ = 2 ^ (53 + e) := by rw [zpow_add₀ two_ne_zero]; norm_num
    have hK : (K : ℤ) - 1 < 53 + e := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    refine ⟨m * 2 ^ (e + 53 - K).toNat, ?_⟩
    push_cast
    rw [mul_assoc, mul_assoc, ← zpow_natCast (2 : ℝ) 53, ← zpow_natCast (2 : ℝ) (e + 53 - K).toNat, ← zpow_natCast (2 : ℝ) K, ← zpow_add₀ two_ne_zero,
      ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast
    omega
  obtain ⟨n, hn⟩ := sc ha (by rw [abs_of_pos a0]; linarith only [k1, pK])
  obtain ⟨m, hm⟩ := sc hx (by rw [abs_of_pos (by linarith only [h2, a0])]; linarith only [k1, h2])
  have e : (x - a) * 2 ^ 53 = ((m - n : ℤ) : ℝ) * 2 ^ K := by push_cast; linarith only [hn, hm]
  have ne : m - n ≠ 0 := fun h => hne (by rw [h, Int.cast_zero, zero_mul] at e; have := (mul_eq_zero.1 e).resolve_right (by positivity); linarith only [this])
  have one : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ne
  have e' := congrArg abs e
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53), abs_of_pos pK] at e'
  have := mul_le_mul_of_nonneg_right one pK.le
  rw [pow_succ] at k2
  linarith only [this, e', k2]

end Mathri.Special.GammaInc
