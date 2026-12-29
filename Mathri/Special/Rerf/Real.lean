/-
The real facts behind `rerf`: its sign and its ends, what an error of `erf` does to its reciprocal, and
the residual step `q + q·(1 - q·s)` of the quotient `1/s`.
-/
module

public import Mathri.Special.Rerf.Spec
public import Mathlib.Tactic.Linarith
import Mathri.Erf.F64.Range
import Mathri.Erf.F64.Tiny
import Mathri.Erf.F64.Row.Tail
import Mathri.Erf.F64.P0.Spec
import FloatLib.Numerics.Enclosure.Special.Erf

@[expose] public section

namespace Mathri.Special.Rerf

open FloatLib.Numerics (erf erf_neg erf_pos erf_lt_one strictMono_erf)

theorem rerf_pos {x : ℝ} (h : 0 < x) : 0 < rerf x := one_div_pos.2 (erf_pos h)

theorem one_lt_rerf {x : ℝ} (h : 0 < x) : 1 < rerf x := by
  unfold rerf; rw [lt_div_iff₀ (erf_pos h), one_mul]; exact erf_lt_one x

theorem abs_rerf (x : ℝ) : |rerf x| = rerf |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h, rerf_neg, abs_of_neg]
    have := rerf_pos (neg_pos.2 h); rw [rerf_neg] at this; linarith only [this]
  · subst h; unfold rerf; simp [FloatLib.Numerics.erf_zero]
  · rw [abs_of_pos h, abs_of_pos (rerf_pos h)]

/-- A value near `F > 0` has a reciprocal near `1/F`. -/
theorem recip_near {S F e : ℝ} (hF : 0 < F) (he0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20) (h : |S - F| ≤ e * F) :
    0 < S ∧ |1 / S - 1 / F| ≤ e * (1 + 1 / 2 ^ 19) * (1 / F) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 := mul_le_mul_of_nonneg_right he hF.le
  have hS : (1 - 1 / 2 ^ 20) * F ≤ S := by linarith only [h1, h3]
  have hS0 : 0 < S := lt_of_lt_of_le (mul_pos (by norm_num) hF) hS
  refine ⟨hS0, ?_⟩
  rw [show 1 / S - 1 / F = (F - S) / S * (1 / F) by field_simp, abs_mul, abs_of_pos (one_div_pos.2 hF)]
  refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.2 hF).le
  rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0, abs_sub_comm]
  have h4 := mul_le_mul_of_nonneg_left hS (mul_nonneg he0 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 19))
  have h5 := mul_nonneg he0 hF.le
  linarith only [h, h4, h5, show e * (1 + 1 / 2 ^ 19) * ((1 - 1 / 2 ^ 20) * F) =
    e * F * (1 + (1 / 2 ^ 20 - 1 / 2 ^ 39)) by ring, mul_nonneg h5 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 20 - 1 / 2 ^ 39)]

/-- **The residual step** of `1/S`: `E + L` is near `S`, `Q` near `1/E` and `r` near `1 - Q·E - Q·L`. -/
theorem recip_step {S E L Q r : ℝ} (hS : 0 < S) (hE : |E - S| ≤ 1 / 2 ^ 52 * S)
    (hL : |L - (S - E)| ≤ 1 / 2 ^ 100 * S) (hQ0 : 0 < Q) (hQ : |Q * E - 1| ≤ 1 / 2 ^ 52)
    (hr : |r - (1 - Q * E - Q * L)| ≤ 1 / 2 ^ 100) :
    |r| ≤ 1 / 2 ^ 50 ∧ Q ≤ 2 * (1 / S) ∧ |Q * (1 + r) - 1 / S| ≤ 1 / 2 ^ 95 * (1 / S) := by
  have hSi : 0 < 1 / S := one_div_pos.2 hS
  obtain ⟨e1, e2⟩ := abs_le.1 hE
  obtain ⟨q1, q2⟩ := abs_le.1 hQ
  -- `Q·S` is near `1`
  have hQS : Q * S ≤ 5 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (show S * (1 - 1 / 2 ^ 52) ≤ E by linarith only [e1]) hQ0.le
    have h2 : 0 ≤ Q * S := by positivity
    linarith only [h1, q2, h2]
  have hQ2 : Q ≤ 2 * (1 / S) := by
    rw [mul_one_div, le_div_iff₀ hS]; linarith only [hQS]
  set d := 1 - Q * S with hd
  have hdE : |Q * E - Q * S| ≤ 5 / 4 * (1 / 2 ^ 52) := by
    rw [← mul_sub, abs_mul, abs_of_pos hQ0]
    have h1 := mul_le_mul_of_nonneg_left hE hQ0.le
    linarith only [h1, hQS]
  have hd1 : |d| ≤ 9 / 4 * (1 / 2 ^ 52) := by
    have h1 := abs_sub_le 1 (Q * E) (Q * S)
    rw [abs_sub_comm 1 (Q * E)] at h1
    linarith only [h1, hQ, hdE]
  have hQL : |Q * (L - (S - E))| ≤ 5 / 4 * (1 / 2 ^ 100) := by
    rw [abs_mul, abs_of_pos hQ0]
    have h1 := mul_le_mul_of_nonneg_left hL hQ0.le
    linarith only [h1, hQS]
  have hrd : |r - d| ≤ 9 / 4 * (1 / 2 ^ 100) := by
    have e : r - d = (r - (1 - Q * E - Q * L)) - Q * (L - (S - E)) := by rw [hd]; ring
    rw [e]
    have h1 := abs_sub (r - (1 - Q * E - Q * L)) (Q * (L - (S - E)))
    linarith only [h1, hr, hQL]
  refine ⟨?_, hQ2, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub r d
    have : (9 : ℝ) / 4 * (1 / 2 ^ 100) + 9 / 4 * (1 / 2 ^ 52) ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [h1, hrd, hd1, this]
  · have e : Q * (1 + r) - 1 / S = (Q * S * (r - d) - d * d) * (1 / S) := by
      rw [hd]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hSi]
    refine mul_le_mul_of_nonneg_right ?_ hSi.le
    have h1 := abs_sub (Q * S * (r - d)) (d * d)
    rw [abs_mul, abs_mul d, abs_of_pos (mul_pos hQ0 hS)] at h1
    have h2 := mul_le_mul hQS hrd (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hd1 hd1 (abs_nonneg _) (by positivity)
    linarith only [h1, h2, h3, show (5 : ℝ) / 4 * (9 / 4 * (1 / 2 ^ 100)) +
      9 / 4 * (1 / 2 ^ 52) * (9 / 4 * (1 / 2 ^ 52)) ≤ 1 / 2 ^ 95 by norm_num]

/-- **Below `2^-30`**, `1/erf a` is `c/a` for `c` near `√π/2`. -/
theorem rerf_small {a c : ℝ} (ha : 0 < a) (h1 : a ≤ 1 / 2 ^ 30) (hc : c = 7982422502469483 / 2 ^ 53) :
    |c / a - rerf a| ≤ 7 / 8 * (1 / 2 ^ 54) * rerf a := by
  have hF := erf_pos ha
  have hl := Mathri.Erf.erf_lin ha.le (h1.trans (le_of_eq (by norm_num)))
  have hk := Mathri.Erf.k0_close
  generalize 2 / √Real.pi = k at hl hk
  unfold rerf
  have e : c / a - 1 / erf a = (c * erf a / a - 1) * (1 / erf a) := by field_simp
  rw [e, abs_mul, abs_of_pos (one_div_pos.2 hF)]
  refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.2 hF).le
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  unfold Mathri.Erf.tC at k1 k2
  push_cast at k1 k2
  have r1 : erf a / a ≤ k + 1 / 2 ^ 61 := by
    rw [div_le_iff₀ ha]; linarith only [l2]
  have r2 : k - 1 / 2 ^ 61 ≤ erf a / a := by
    rw [le_div_iff₀ ha]; linarith only [l1]
  rw [show c * erf a / a = c * (erf a / a) by ring, hc]
  generalize erf a / a = t at r1 r2
  rw [abs_le]
  constructor <;> linarith only [r1, r2, k1, k2]

/-- **From `5.96` on**, `1/erf a` is `1` to within `2^-53`. -/
theorem rerf_large {a : ℝ} (h : 95 / 16 ≤ a) : 1 < rerf a ∧ rerf a ≤ 1 + 1 / 2 ^ 53 := by
  have h0 : 0 < a := lt_of_lt_of_le (by norm_num) h
  refine ⟨one_lt_rerf h0, ?_⟩
  obtain ⟨b1, b2⟩ := Mathri.Erf.erf_big64 h
  unfold rerf
  rw [div_le_iff₀ (erf_pos h0)]
  linarith only [b1, b2]

/-! ## The ends of the binary32 range -/

/-- `1/erf` falls on the positive reals. -/
theorem rerf_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : rerf y ≤ rerf x :=
  one_div_le_one_div_of_le (erf_pos hx) (strictMono_erf.monotone h)

/-- **The overflow**: up to `1858552·2^-149`, `1/erf x` is past `2^128`. -/
theorem rerf_big {x : ℝ} (hx : 0 < x) (h : x ≤ 1858552 / 2 ^ 149) : 2 ^ 128 < rerf x := by
  refine lt_of_lt_of_le ?_ (rerf_anti hx h)
  have h1 := (abs_le.1 (rerf_small (a := 1858552 / 2 ^ 149) (by positivity) (by norm_num) rfl)).2
  have h2 := rerf_pos (show (0 : ℝ) < 1858552 / 2 ^ 149 by positivity)
  generalize rerf (1858552 / 2 ^ 149) = R at h1 h2 ⊢
  norm_num at h1 ⊢
  linarith only [h1, h2]

/-- **The top of the finite range**: from `1858553·2^-149` on, `1/erf x` is well below `2^128 - 2^104`. -/
theorem rerf_top {x : ℝ} (h : 1858553 / 2 ^ 149 ≤ x) : rerf x * (1 + 1 / 2 ^ 40) ≤ 2 ^ 128 - 2 ^ 104 := by
  have h0 : (0 : ℝ) < 1858553 / 2 ^ 149 := by positivity
  have h3 := rerf_anti h0 h
  have h1 := (abs_le.1 (rerf_small (a := 1858553 / 2 ^ 149) h0 (by norm_num) rfl)).1
  generalize rerf (1858553 / 2 ^ 149) = R at h1 h3
  norm_num at h1 ⊢
  linarith only [h1, h3]

private theorem erf_31_8 : (1 : ℚ) - 1 / 2 ^ 24 * (3 / 4) < (FloatLib.Numerics.Enclosure.erf (31 / 8) 80).lo := by
  decide +kernel

/-- **From `31/8` on**, `1/erf x` is in `(1, 1 + 2^-24)`. -/
theorem rerf_far {x : ℝ} (h : 31 / 8 ≤ x) : 1 < rerf x ∧ rerf x < 1 + 1 / 2 ^ 24 := by
  have h0 : 0 < x := lt_of_lt_of_le (by norm_num) h
  refine ⟨one_lt_rerf h0, ?_⟩
  have h1 := ((FloatLib.Numerics.Enclosure.converges_erf (31 / 8)).contains 80).1
  have h2 := (Rat.cast_lt (K := ℝ)).2 erf_31_8
  have h3 := strictMono_erf.monotone h
  push_cast at h1 h2
  unfold rerf
  rw [div_lt_iff₀ (erf_pos h0)]
  linarith only [h1, h2, h3]

/-- **The binary32 kernel's quotient** `N/K`, for `K` near `erf x` and `N` near `1`. -/
theorem quot_near {K e N : ℝ} (he : e ≠ 0) (hK : |K - e| ≤ 1 / 2 ^ 50 * |e|) (hN : |N - 1| ≤ 1 / 2 ^ 52) :
    K ≠ 0 ∧ |N / K - 1 / e| ≤ 21 / 16 * (1 / 2 ^ 50) * |1 / e| ∧ |K| ≤ 2 * |e| := by
  have hp := abs_pos.2 he
  have h1 := abs_sub_abs_le_abs_sub e K
  rw [abs_sub_comm] at h1
  have hKl : (1 - 1 / 2 ^ 50) * |e| ≤ |K| := by linarith only [h1, hK]
  have hK0 : 0 < |K| := lt_of_lt_of_le (mul_pos (by norm_num) hp) hKl
  have hKn := abs_pos.1 hK0
  have h2 := abs_sub_abs_le_abs_sub K e
  refine ⟨hKn, ?_, by linarith only [h2, hK, hp]⟩
  rw [show N / K - 1 / e = ((N - 1) * e - (K - e)) / K * (1 / e) by field_simp; ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, div_le_iff₀ hK0]
  have h3 := abs_sub ((N - 1) * e) (K - e)
  rw [abs_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right hN hp.le
  linarith only [h3, h4, hK, hKl, hp]

end Mathri.Special.Rerf
