/-
`Π(ν, jπ ± r)` for `1 ≤ j` by the complete integral `A = Π(ν, π/2)` and `Π(ν, r)`: what the sum loses against its parts.

- `ν < 1` (`join_lt`): `Π = 2jA ± Π(r)`, `0 ≤ Π(r) ≤ A`, so `2jA ≤ 2Π` and `Π(r) ≤ Π`;
- `1 < ν` (`join_gt`): `A < 0` and `Π(r) = T - X`: `2j|A| ≤ 2|Π| + T` and `X ≤ |Π| + T/2`.

`2^-333 ≤ |A| ≤ 2^56` for the arguments of the program (`comp_box`).
-/
module

public import Mathri.Special.Ellint3.F64.QOk
import Mathri.Special.Ellint3.F32.Size
import Mathri.Special.Ellint3.F32.Value
import Mathri.Special.Real.EllPRed
import Mathri.Special.Real.EllPCond
import Mathri.Special.Real.CelPi
import Mathri.Special.Real.CelSize
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real Filter Topology

set_option exponentiation.threshold 2000

variable {ν m r σ : ℝ} {j : ℕ}

/-- The period and the sign. -/
theorem join_eq (m0 : 0 ≤ m) (m1 : m < 1) (hν : ν ≠ 1) (r0 : 0 < r) (r1 : r ≤ π / 2) (c0 : 0 < cos r) (hσ : σ = 1 ∨ σ = -1)
    (hw : 1 - ν * sin r ^ 2 ≠ 0) : incP ν m (j * π + σ * r) = 2 * j * incP ν m (π / 2) + σ * incP ν m r := by
  have a := ang_top m0 m1
  have s0 : 0 < sin r := sin_pos_of_pos_of_lt_pi r0 (by linarith only [r1, pi_pos])
  have h : In0 m r := ⟨⟨m0, m1.le, r0.le, r1, by
    have := mul_le_mul_of_nonneg_left (sin_sq_le_one r) m0; linarith only [this, m1]⟩, s0, c0⟩
  have l := lim0 h hw
  have t : Tendsto (cutP ν m (π / 2)) (𝓝[>] 0) (𝓝 (incP ν m (π / 2))) := by
    rcases lt_or_gt_of_ne hν with q | q
    · exact (incP_int a (by rw [sin_pi_div_two]; linarith only [q])).2.2
    · exact (comp_gt m0 m1 q).2
  have l' : Tendsto (cutP ν m (σ * r)) (𝓝[>] 0) (𝓝 (σ * incP ν m r)) := by
    rcases hσ with s | s <;> rw [s]
    · rwa [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul]; exact l.neg.congr fun ε => (cutP_neg ν m r ε).symm
  have := incP_shift m1 t l' (j : ℤ)
  push_cast at this
  exact this

theorem gG_join (hσ : σ = 1 ∨ σ = -1) : gG ν m (j * π + σ * r) = gG ν m r := by
  have k : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e : sin (j * π + σ * r) ^ 2 = sin r ^ 2 := by
    rw [add_comm, sin_add_nat_mul_pi, mul_pow, k, one_mul]
    rcases hσ with s | s <;> rw [s] <;> simp
  unfold gG dl
  rw [e, (sq_eq_sq_iff_abs_eq_abs _ _).1 e]

/-- **`ν < 1`.** -/
theorem join_lt (m0 : 0 ≤ m) (m1 : m < 1) (hν : ν < 1) (r0 : 0 ≤ r) (r1 : r ≤ π / 2) (hσ : σ = 1 ∨ σ = -1) (j1 : 1 ≤ j) :
    0 ≤ incP ν m r ∧ 0 < incP ν m (π / 2) ∧ 2 * j * incP ν m (π / 2) ≤ 2 * (2 * j * incP ν m (π / 2) + σ * incP ν m r) ∧
      incP ν m r ≤ 2 * j * incP ν m (π / 2) + σ * incP ν m r := by
  have h : Ang m r := (ang_top m0 m1).sub r0 r1
  have g := comp_ge m0 m1 hν h
  have p := (compPi_size m0 m1 hν).1
  have A0 : 0 < incP ν m (π / 2) := lt_of_lt_of_le (div_pos (by positivity) (Real.sqrt_pos.2 (by linarith only [hν]))) p
  have B0 : 0 ≤ incP ν m r := by
    have hb : ν * sin r ^ 2 < 1 := by
      rcases le_total 0 ν with q | q
      · linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one r) q, hν]
      · linarith only [mul_nonneg (neg_nonneg.2 q) (sq_nonneg (sin r))]
    rw [(incP_int h hb).1]
    refine intervalIntegral.integral_nonneg r0 fun θ _ => ?_
    unfold piI
    refine inv_nonneg.2 (mul_nonneg ?_ (Real.sqrt_nonneg _))
    rcases le_total 0 ν with q | q
    · linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) q, hν]
    · linarith only [mul_nonneg (neg_nonneg.2 q) (sq_nonneg (sin θ))]
  have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have JA := mul_le_mul_of_nonneg_right J A0.le
  refine ⟨B0, A0, ?_, ?_⟩ <;> rcases hσ with s | s <;> rw [s] <;> linarith only [JA, g, B0]

/-- **`1 < ν`.** -/
theorem join_gt (m0 : 0 ≤ m) (m1 : m < 1) (hν : 1 < ν) (r0 : 0 ≤ r) (r1 : r ≤ π / 2) (hσ : σ = 1 ∨ σ = -1) (j1 : 1 ≤ j) {T : ℝ} (T0 : 0 ≤ T)
    (e : incP ν m r = T - incX (m / ν) m r) :
    0 ≤ incX (m / ν) m r ∧ incX (m / ν) m r ≤ -incP ν m (π / 2) ∧
      2 * j * -incP ν m (π / 2) ≤ 2 * |2 * j * incP ν m (π / 2) + σ * incP ν m r| + T ∧
      incX (m / ν) m r ≤ |2 * j * incP ν m (π / 2) + σ * incP ν m r| + T / 2 := by
  have n0 : 0 < ν := by linarith only [hν]
  have N1 : m / ν < 1 := (div_lt_one n0).2 (m1.trans hν)
  obtain ⟨x0, x1⟩ := incX_mono (div_nonneg m0 n0.le) N1 (ang_top m0 m1) r0 r1
  rw [(comp_gt m0 m1 hν).1, neg_neg]
  rw [e]
  have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have JA := mul_le_mul_of_nonneg_right J (x0.trans x1)
  have a := neg_abs_le (2 * j * -incX (m / ν) m (π / 2) + σ * (T - incX (m / ν) m r))
  have z := abs_nonneg (2 * j * -incX (m / ν) m (π / 2) + σ * (T - incX (m / ν) m r))
  refine ⟨x0, x1, ?_, ?_⟩ <;> rcases hσ with s | s <;> rw [s] at a z ⊢ <;> linarith only [JA, x0, x1, T0, a, z]

/-- **The size of the complete integral.** -/
theorem comp_box (m0 : 1 / 2 ^ 80 ≤ m) (m1 : m ≤ 1 - 1 / 2 ^ 54) (_n0 : 1 / 2 ^ 80 ≤ |ν|) (n1 : |ν| ≤ 2 ^ 251) (hν : ν < 1 → 1 / 2 ^ 54 ≤ 1 - ν) (hn : ν ≠ 1) :
    1 / 2 ^ 333 ≤ |incP ν m (π / 2)| ∧ |incP ν m (π / 2)| ≤ 2 ^ 56 := by
  have mp : 0 < m := lt_of_lt_of_le (by positivity) m0
  have m1' : m < 1 := by linarith only [m1, (by positivity : (0 : ℝ) < 1 / 2 ^ 54)]
  have p3 := pi_gt_three
  have p4 := pi_le_four
  have b0 : 1 / 2 ^ 27 ≤ √(1 - m) := Real.le_sqrt_of_sq_le (by norm_num at m1 ⊢; linarith only [m1])
  have b1 : √(1 - m) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mp])
  have B0 : 0 < √(1 - m) := lt_of_lt_of_le (by positivity) b0
  have nv := abs_le.1 n1
  rcases lt_or_gt_of_ne hn with q | q
  · obtain ⟨l, u⟩ := compPi_size mp.le m1' q
    have d0 : 1 / 2 ^ 27 ≤ √(1 - ν) := Real.le_sqrt_of_sq_le (by have := hν q; norm_num at this ⊢; linarith only [this])
    have D0 : 0 < √(1 - ν) := lt_of_lt_of_le (by positivity) d0
    have d1 : √(1 - ν) ≤ 2 ^ 126 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [← pow_mul]; linarith only [nv.1, (by norm_num : (1 : ℝ) + 2 ^ 251 ≤ 2 ^ (126 * 2))]⟩
    have l' : 1 / 2 ^ 126 ≤ π / 2 / √(1 - ν) := div_le_div₀ (by positivity) (by linarith only [p3]) D0 d1
    have A0 : 0 < incP ν m (π / 2) := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) l') l
    rw [abs_of_pos A0]
    refine ⟨(le_trans (by norm_num) l').trans l, u.trans ?_⟩
    rw [div_div]
    refine (div_le_div₀ zero_le_two (by linarith only [p4]) (by positivity) (mul_le_mul d0 b0 (by positivity) D0.le)).trans (by norm_num)
  · have n0' : 0 < ν := by linarith only [q]
    have mn : m / ν < m := div_lt_self mp q
    have mn0 : 0 < m / ν := by positivity
    have P0 : √(1 - m) ≤ √(1 - m / ν) := Real.sqrt_le_sqrt (by linarith only [mn])
    have P1 : √(1 - m / ν) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mn0])
    have PP : 0 < √(1 - m / ν) := B0.trans_le P0
    rw [compPi_gt mp.le m1' q, abs_neg]
    obtain ⟨l, u⟩ := cJ0_size B0 b1 PP
    generalize cJ 1 √(1 - m) √(1 - m / ν) 0 (√(1 - m / ν))⁻¹ = J at *
    have c0 : 0 < √(1 - m / ν) * (1 + √(1 - m / ν)) := by positivity
    have l' : 1 / 2 ≤ J := by
      refine le_trans ?_ l
      exact div_le_div₀ (by positivity) (by linarith only [p3]) c0 ((mul_le_mul P1 (by linarith only [P1] : 1 + √(1 - m / ν) ≤ 2) (by positivity) zero_le_one).trans (by norm_num))
    have u' : J ≤ 2 ^ 55 := by
      refine u.trans ?_
      rw [div_div]
      refine (div_le_div₀ zero_le_two (by linarith only [p4]) (by positivity)
        (mul_le_mul (mul_le_mul (b0.trans P0) (by linarith only [PP] : 1 ≤ 1 + √(1 - m / ν)) zero_le_one PP.le) b0 (by positivity) c0.le)).trans (by norm_num)
    rw [abs_of_nonneg (by have : 0 ≤ J := by linarith only [l']
                          positivity)]
    constructor
    · have a : 1 / 2 ^ 331 ≤ m / ν := by
        rw [le_div_iff₀ n0']
        have := mul_le_mul_of_nonneg_left nv.2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 331)
        linarith only [this, m0, (by norm_num : (1 : ℝ) / 2 ^ 331 * 2 ^ 251 = 1 / 2 ^ 80)]
      exact le_trans (by norm_num) (mul_le_mul a l' (by norm_num) mn0.le)
    · exact (mul_le_mul (by linarith only [mn, m1'] : m / ν ≤ 1) u' (by linarith only [l']) zero_le_one).trans (by norm_num)

end Mathri.Special.Ellint3.F64
