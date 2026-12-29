/-
The error of the oscillating form against `|f| + 2|D|` (`osc_real`), `D = x·f'`: `|f| + 2|D|` is at least 0.95 of the amplitude, as `D` is at
least 8 times the amplitude times the other quadrature `P·sin θ + Q·cos θ`, less what `U` and `G` allow.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Special.BesselN.F32

private theorem turn_le {p q c t : ℝ} (hc : c ^ 2 + t ^ 2 = 1) : p * |c| + q * |t| ≤ √(p ^ 2 + q ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← sq_abs c, ← sq_abs t] at hc
  nlinarith only [sq_nonneg (p * |t| - q * |c|), hc]

/-- **The error in reals.** `A = a·√U` is the amplitude, `θ` the phase, `φ` the computed one. -/
theorem osc_real {U G P Q P1 Q1 θ φ e a A f D v p q ph qh : ℝ} (U0 : 0 < U) (U1 : U ≤ 1 / 8) (G0 : 0 ≤ G) (G1 : G ≤ 101 / 1000) (a0 : 0 < a)
    (hA : A = a * √U) (hP : 989 / 1000 ≤ P ∧ P ≤ 1002 / 1000) (hQ : |Q| ≤ 1 / 16) (hP1 : |P1| ≤ 1 / 32) (hQ1 : |Q1| ≤ 1 / 16)
    (hf : |A * (P * Real.cos θ - Q * Real.sin θ) - f| ≤ 329 / 100 * (6824248 / 2 ^ 50) * (U + G / 3) * A)
    (hD : |a * (√U * (-((U + G) / U) * ((P / 2 + P1) * Real.cos θ - (Q / 2 + Q1) * Real.sin θ) - 1 / U * (P * Real.sin θ + Q * Real.cos θ))) - D| * √U ≤
      37 / 10 * (6824248 / 2 ^ 50) * (U + G / 3) * a)
    (hφ : ∃ m : ℤ, |φ + 2 * Real.pi * m - θ| ≤ e) (e1 : e ≤ 86 / 10 ^ 6) (e2 : e * (U + G) ≤ 1 / 10 ^ 12)
    (hp : |ph - P| ≤ p + 1 / 2 ^ 41) (hq : |qh - Q| ≤ q + 1 / 2 ^ 41)
    (hs : √(p ^ 2 + q ^ 2) + 329 / 100 * (6824248 / 2 ^ 50) * (U + G / 3) ≤ 5051 / 10 ^ 12)
    (hv : |v - (ph * Real.cos φ - qh * Real.sin φ) * A| ≤ 53 / 10 ^ 11 * A) : |v - f| ≤ 1 / 10 ^ 8 * (|f| + 2 * |D|) := by
  obtain ⟨m, hm⟩ := hφ
  have e0 : 0 ≤ e := (abs_nonneg _).trans hm
  have sU : 0 < √U := Real.sqrt_pos.2 U0
  have sU2 : √U * √U = U := Real.mul_self_sqrt U0.le
  have A0 : 0 < A := by rw [hA]; positivity
  set δ := φ + 2 * Real.pi * m - θ with hδ
  have hc : Real.cos φ = Real.cos (θ + δ) := by
    rw [show θ + δ = φ + m * (2 * Real.pi) by rw [hδ]; ring, Real.cos_add_int_mul_two_pi]
  have ht : Real.sin φ = Real.sin (θ + δ) := by
    rw [show θ + δ = φ + m * (2 * Real.pi) by rw [hδ]; ring, Real.sin_add_int_mul_two_pi]
  set c := Real.cos θ with hcd
  set t := Real.sin θ with htd
  have ct : c ^ 2 + t ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  have c1 : |c| ≤ 1 := Real.abs_cos_le_one θ
  have t1 : |t| ≤ 1 := Real.abs_sin_le_one θ
  set g := P * c - Q * t with hg
  set Z := P * t + Q * c with hZ
  set X := (P / 2 + P1) * c - (Q / 2 + Q1) * t with hX
  have gz : g ^ 2 + Z ^ 2 = P ^ 2 + Q ^ 2 := by rw [hg, hZ]; linear_combination (P ^ 2 + Q ^ 2) * ct
  have P2 : (989 / 1000) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP.1 2
  have P3 : P ^ 2 ≤ (1002 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith only [hP.1]) hP.2 2
  have Q3 : Q ^ 2 ≤ (1 / 16) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hQ 2
  have g1 : |g| ≤ 101 / 100 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [sq_abs]; norm_num at P3 Q3 ⊢; linarith only [gz, P3, Q3, sq_nonneg Z]
  have x1 : |X| ≤ |g| / 2 + 3 / 32 := by
    have k1 : |P1 * c| ≤ 1 / 32 := by rw [abs_mul]; exact (mul_le_mul hP1 c1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have k2 : |Q1 * t| ≤ 1 / 16 := by rw [abs_mul]; exact (mul_le_mul hQ1 t1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have s1 := abs_add_le (g / 2 + P1 * c) (-(Q1 * t))
    have s2 := abs_add_le (g / 2) (P1 * c)
    rw [show g / 2 + P1 * c + -(Q1 * t) = X by rw [hX, hg]; ring, abs_neg] at s1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at s2
    linarith only [k1, k2, s1, s2]
  set E := 37 / 10 * (6824248 / 2 ^ 50) * (U + G / 3) with hE
  have E1 : E ≤ 1 / 10 ^ 8 := by rw [hE]; norm_num; linarith only [U1, G1]
  set F := 329 / 100 * (6824248 / 2 ^ 50) * (U + G / 3) with hF
  have F0 : 0 ≤ F := by rw [hF]; positivity
  -- `Z` by `D`
  set d := |D| / A with hd
  have d0 : 0 ≤ d := div_nonneg (abs_nonneg _) A0.le
  have dA : |D| = d * A := by rw [hd]; field_simp
  have z1 : |Z| ≤ d * U + E + (U + G) * |X| := by
    rw [← abs_of_pos sU, ← abs_mul, abs_of_pos sU,
      show (a * (√U * (-((U + G) / U) * X - 1 / U * Z)) - D) * √U = -(a * ((U + G) * X + Z)) - D * √U by
        have : (a * (√U * (-((U + G) / U) * X - 1 / U * Z)) - D) * √U = a * (√U * √U) * (-((U + G) / U) * X - 1 / U * Z) - D * √U := by ring
        rw [this, sU2]; field_simp; ring] at hD
    have s1 : a * |(U + G) * X + Z| ≤ |D| * √U + E * a := by
      have := abs_sub_abs_le_abs_sub (-(a * ((U + G) * X + Z))) (D * √U)
      rw [abs_neg, abs_mul, abs_of_pos a0, abs_mul D, abs_of_pos sU] at this
      linarith only [this, hD]
    rw [dA, show d * A * √U + E * a = a * (d * U + E) by rw [hA]; linear_combination d * a * sU2] at s1
    have s2 := le_of_mul_le_mul_left s1 a0
    have s3 := abs_sub_abs_le_abs_sub Z (-((U + G) * X))
    rw [abs_neg, abs_mul (U + G), abs_of_nonneg (by linarith only [U0, G0] : 0 ≤ U + G), sub_neg_eq_add, add_comm Z] at s3
    linarith only [s2, s3]
  -- the lower bound
  have f1 : |g| * A ≤ |f| + F * A := by
    have := abs_sub_abs_le_abs_sub (A * g) f
    rw [abs_mul, abs_of_pos A0] at this
    linarith only [this, hf]
  have F1 : F ≤ 5051 / 10 ^ 12 := by linarith only [hs, Real.sqrt_nonneg (p ^ 2 + q ^ 2)]
  have ug : (U + G) * |X| ≤ 226 / 1000 * |X| := mul_le_mul_of_nonneg_right (by linarith only [U1, G1]) (abs_nonneg _)
  have low : 95 / 100 * A ≤ |f| + 19 / 10 * |D| := by
    rw [dA]
    have : 951 / 1000 ≤ |g| + 19 / 10 * d := by
      by_contra hh
      rw [not_le] at hh
      have g2 : |g| ≤ 951 / 1000 := by linarith only [hh, d0]
      have g3 : g ^ 2 ≤ (951 / 1000) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g2 2
      have z2 : 26 / 100 ≤ |Z| := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) ?_
        rw [sq_abs]; norm_num at g3 P2 ⊢; linarith only [gz, g3, P2, sq_nonneg Q]
      have d1 : d * U ≤ d * (1 / 8) := mul_le_mul_of_nonneg_left U1 d0
      norm_num at E1
      linarith only [hh, z2, z1, d1, E1, ug, x1, g2, abs_nonneg g]
    have := mul_le_mul_of_nonneg_right this A0.le
    norm_num at F1
    have F2 := mul_le_mul_of_nonneg_right F1 A0.le
    rw [add_mul] at this
    linarith only [this, f1, F2, A0]
  -- the errors
  set c' := Real.cos φ with hc'
  set t' := Real.sin φ with ht'
  have ct' : c' ^ 2 + t' ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have r1 : |(ph * c' - qh * t') - (P * c' - Q * t')| ≤ √(p ^ 2 + q ^ 2) + 2 / 2 ^ 41 := by
    have k1 : |c'| ≤ 1 := Real.abs_cos_le_one φ
    have k2 : |t'| ≤ 1 := Real.abs_sin_le_one φ
    have k3 := turn_le (p := p) (q := q) ct'
    have k4 := abs_sub ((ph - P) * c') ((qh - Q) * t')
    rw [abs_mul, abs_mul] at k4
    have k5 := mul_le_mul_of_nonneg_right hp (abs_nonneg c')
    have k6 := mul_le_mul_of_nonneg_right hq (abs_nonneg t')
    rw [show (ph * c' - qh * t') - (P * c' - Q * t') = (ph - P) * c' - (qh - Q) * t' by ring]
    norm_num at k5 k6 ⊢; linarith only [k1, k2, k3, k4, k5, k6]
  have r2 : |(P * c' - Q * t') - g| ≤ 3736 / 10 ^ 12 + (1 / 10 ^ 12 * d + 3 / 10 ^ 12) := by
    rw [hc, ht, Real.cos_add, Real.sin_add, ← hcd, ← htd,
      show P * (c * Real.cos δ - t * Real.sin δ) - Q * (t * Real.cos δ + c * Real.sin δ) - g = -(g * (1 - Real.cos δ)) - Z * Real.sin δ by
        rw [hg, hZ]; ring]
    have k1 : |1 - Real.cos δ| ≤ e ^ 2 / 2 := by
      have a1 := Real.one_sub_sq_div_two_le_cos (x := δ)
      have a2 : δ ^ 2 ≤ e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
      rw [abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one δ))]; linarith only [a1, a2]
    have k2 : |Real.sin δ| ≤ e := (Real.abs_sin_le_abs).trans hm
    have k3 : e ^ 2 ≤ (86 / 10 ^ 6) ^ 2 := pow_le_pow_left₀ e0 e1 2
    have k4 : |g * (1 - Real.cos δ)| ≤ 101 / 100 * ((86 / 10 ^ 6) ^ 2 / 2) := by
      rw [abs_mul]; exact mul_le_mul g1 (k1.trans (by linarith only [k3])) (abs_nonneg _) (by norm_num)
    have k5 : |Z * Real.sin δ| ≤ 1 / 10 ^ 12 * d + 3 / 10 ^ 12 := by
      rw [abs_mul]
      have x2 : |X| ≤ 1 := by linarith only [x1, g1]
      have eU : e * U ≤ 1 / 10 ^ 12 := (mul_le_mul_of_nonneg_left (by linarith only [G0]) e0).trans e2
      have b1 := mul_le_mul eU le_rfl d0 (by norm_num)
      have b2 := mul_le_mul e2 x2 (abs_nonneg _) (by norm_num)
      have b3 := mul_le_mul e1 E1 (by rw [hE]; positivity) (by norm_num)
      refine (mul_le_mul z1 k2 (abs_nonneg _) ((abs_nonneg _).trans z1)).trans ?_
      calc (d * U + E + (U + G) * |X|) * e = e * U * d + e * E + e * (U + G) * |X| := by ring
        _ ≤ _ := by norm_num at b1 b2 b3 ⊢; linarith only [b1, b2, b3]
    have k6 := abs_sub (-(g * (1 - Real.cos δ))) (Z * Real.sin δ)
    rw [abs_neg] at k6
    norm_num [-abs_mul] at k4 k5 k6 ⊢; linarith only [k4, k5, k6]
  have r3 : |(ph * c' - qh * t') * A - A * g| ≤ (√(p ^ 2 + q ^ 2) + 2 / 2 ^ 41 + (3736 / 10 ^ 12 + (1 / 10 ^ 12 * d + 3 / 10 ^ 12))) * A := by
    rw [show (ph * c' - qh * t') * A - A * g = ((ph * c' - qh * t') - g) * A by ring, abs_mul, abs_of_pos A0]
    exact mul_le_mul_of_nonneg_right ((abs_sub_le _ _ _).trans (add_le_add r1 r2)) A0.le
  have s1 := abs_sub_le v ((ph * c' - qh * t') * A) f
  have s2 := abs_sub_le ((ph * c' - qh * t') * A) (A * g) f
  have s3 := mul_le_mul_of_nonneg_right hs A0.le
  have r4 : (√(p ^ 2 + q ^ 2) + 2 / 2 ^ 41 + (3736 / 10 ^ 12 + (1 / 10 ^ 12 * d + 3 / 10 ^ 12))) * A = (√(p ^ 2 + q ^ 2) + F) * A - F * A +
      (2 / 2 ^ 41 + 3739 / 10 ^ 12) * A + 1 / 10 ^ 12 * |D| := by rw [dA]; ring
  rw [r4] at r3
  have D0 := abs_nonneg D
  norm_num at hv s3 r3 ⊢
  linarith only [hv, s1, s2, s3, r3, hf, low, D0, A0]

end Mathri.Special.BesselN.F32
