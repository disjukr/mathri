/-
`T - X` in the first quadrant for `1 < ν` (`quad_pole`): the error is paid by `Π` and by `gG` in the two ways that `QOk` states.
-/
module

public import Mathri.Special.Ellint3.F64.QuadReal
public import Mathri.Special.Ellint3.F64.Sum
import Mathri.Special.Ellint3.F64.PoleX
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Special.Ellint3.F32 (In0)

set_option exponentiation.threshold 2000

variable {ν m r L k : ℝ} {p q : Pair}

/-- The sizes; also at the pole. -/
theorem pole_fin {T X : ℝ} (hp : Wp (2 ^ 21) (9 / 8) 380 p T) (T0 : T ≠ 0) (hX : Wp (4360 / 10000 * 2 ^ 47) (9 / 8) 700 q X) :
    Fin64 (rAdd p (pNeg q)).1 ∧ Fin64 (rAdd p (pNeg q)).2 ∧ |val (rAdd p (pNeg q)).1| ≤ 2 ^ 800 ∧ |val (rAdd p (pNeg q)).2| ≤ 2 ^ 800 ∧
      |val (rAdd p (pNeg q)).1 + val (rAdd p (pNeg q)).2 - (T - X)| ≤ (2 ^ 21 * |T| + 4360 / 10000 * 2 ^ 47 * |X| + 2 ^ 7 * (|T| + |X|)) / 2 ^ 100 ∧
      |val (rAdd p (pNeg q)).2| ≤ 1 / 2 ^ 50 * (|T| + |X|) := by
  obtain ⟨f1, f2, e, b1, b2⟩ := wp_sum (hp.mono le_rfl le_rfl (by norm_num : 380 ≤ 700)) hX.neg (by norm_num) (by norm_num) (by norm_num) T0
  rw [abs_neg] at e b1 b2
  have B : |T| + |X| ≤ 2 ^ 701 := by
    refine (add_le_add (hp.hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 380 ≤ 700))) hX.hi).trans (le_of_eq ?_); ring
  have B2 : (3 : ℝ) * 2 ^ 701 ≤ 2 ^ 800 := by norm_num
  have M := add_nonneg (abs_nonneg T) (abs_nonneg X)
  exact ⟨f1, f2, b1.trans (by linarith only [B, B2]), b2.trans (by linarith only [B, B2, M]), by rwa [← sub_eq_add_neg] at e, b2⟩

/-- The bounds, on the reals. -/
private theorem pay {Λ L e gc G q X P u c T : ℝ} (u0 : 0 < u) (hT : T = Λ * u) (hP : P = T - X) (e0 : 0 ≤ e) (L0 : 0 ≤ L) (hd : |L - Λ| ≤ e / 2 ^ 53)
    (e1 : e + 19 / 100 * Λ ≤ 48 / 100 * gc) (e2 : e + 437 / 1000 * Λ ≤ 71 / 100 * gc) (e3 : q ≤ Λ) (q0 : 0 ≤ q) (hg : gc * u = c * G) (G0 : 0 ≤ G) (c1 : c ≤ 1)
    (hX : 68 / 100 ≤ c → X ≤ 736 / 1000 * q * u) :
    0 ≤ T ∧ 0 ≤ (e + L / 2 ^ 24) * u ∧ (e + L / 2 ^ 24) * u + 19 / 100 * T ≤ 49 / 100 * G ∧ 437 / 1000 * X + (e + L / 2 ^ 24) * u ≤ 4996 / 10000 * |P| + 49 / 100 * G ∧
      |L * u - T| ≤ e * u / 2 ^ 53 ∧ L * u ≤ T + G := by
  have Λ0 := q0.trans e3
  have gc0 : 0 ≤ gc := by linarith only [e1, e0, Λ0]
  have cG : c * G ≤ G := mul_le_of_le_one_left G0 c1
  have L1 : L ≤ Λ + e / 2 ^ 53 := by linarith only [(abs_le.1 hd).2]
  have a1 := mul_le_mul_of_nonneg_right (show e + L / 2 ^ 24 + 19 / 100 * Λ ≤ 49 / 100 * gc by linarith only [e1, L1, e0, Λ0, gc0]) u0.le
  have a2 := mul_le_mul_of_nonneg_right (show e + L / 2 ^ 24 + 437 / 1000 * Λ ≤ 72 / 100 * gc by linarith only [e2, L1, e0, Λ0, gc0]) u0.le
  have a3 := mul_le_mul_of_nonneg_right (show L ≤ Λ + gc by linarith only [e1, L1, e0, Λ0, gc0]) u0.le
  have T0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨T0, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [hT]; linarith only [a1, hg, cG]
  · have P1 := le_abs_self P
    have P2 := neg_abs_le P
    rcases le_total (68 / 100) c with h | h
    · have x1 := hX h
      have x2 := mul_le_mul_of_nonneg_right e3 u0.le
      linarith only [x1, x2, a1, hg, cG, hT, hP, P1, T0, G0]
    · have := mul_le_mul_of_nonneg_right h G0
      linarith only [a2, this, hg, hT, hP, P2, T0, G0, abs_nonneg P]
  · rw [hT, ← sub_mul, abs_mul, abs_of_pos u0]
    have := mul_le_mul_of_nonneg_right hd u0.le
    linarith only [this]
  · rw [hT]; linarith only [a3, hg, cG]

/-- **`1 < ν`.** -/
theorem quad_pole (h : In0 m r) (g : Geo ν m (Real.sin r ^ 2)) (hw : 1 - ν * Real.sin r ^ 2 ≠ 0) (es : √(Real.sin r ^ 2) = Real.sin r)
    (ec : √(1 - Real.sin r ^ 2) = Real.cos r) (L0 : 0 < L) (hp : Wp (2 ^ 21) (9 / 8) 380 p (L / √((ν - 1) * (1 - m / ν))))
    (hX : Wp (4360 / 10000 * 2 ^ 47) (9 / 8) 700 q (incX (m / ν) m r))
    (hL : ∃ e, 0 ≤ e ∧ |L - lamP ν m (Real.sin r ^ 2)| ≤ e / 2 ^ 53 ∧ e + 19 / 100 * lamP ν m (Real.sin r ^ 2) ≤ 48 / 100 * gc ν m (Real.sin r ^ 2) ∧
        e + 437 / 1000 * lamP ν m (Real.sin r ^ 2) ≤ 71 / 100 * gc ν m (Real.sin r ^ 2) ∧
        min (gD' m (Real.sin r ^ 2)) (gY' ν m (Real.sin r ^ 2)) / max (gD' m (Real.sin r ^ 2)) (gY' ν m (Real.sin r ^ 2)) ≤ lamP ν m (Real.sin r ^ 2)) :
    ∃ T E, incP ν m r = T - incX (m / ν) m r ∧ 0 ≤ T ∧ 0 ≤ E ∧ E + 19 / 100 * T ≤ 49 / 100 * gG ν m r ∧
      437 / 1000 * incX (m / ν) m r + E ≤ 4996 / 10000 * |incP ν m r| + 49 / 100 * gG ν m r ∧
      |val (rAdd p (pNeg q)).1 + val (rAdd p (pNeg q)).2 - incP ν m r| ≤ (437 / 1000 * incX (m / ν) m r + E) / 2 ^ 53 ∧
      |val (rAdd p (pNeg q)).2| ≤ 1 / 2 ^ 48 * (T + incX (m / ν) m r + gG ν m r) := by
  obtain ⟨a, b, c, -⟩ := g.base
  obtain ⟨D0, Y0, V0, -, -, -⟩ := g.pos
  have k0 := Real.sqrt_pos.2 (mul_pos (sub_pos.2 g.v1) c)
  have X0 := incX_nn h.toAng a.le (by linarith only [c])
  have eT := T_log h g hw es ec
  have w0 := abs_pos.2 hw
  have hG : gc ν m (Real.sin r ^ 2) * (√((ν - 1) * (1 - m / ν)))⁻¹ = Real.cos r * gG ν m r := by
    unfold gc gH gG gY' dl
    rw [es, ec, abs_of_pos h.S0]
    field_simp
  have hx : 68 / 100 ≤ Real.cos r → incX (m / ν) m r ≤ 736 / 1000 * (min (gD' m (Real.sin r ^ 2)) (gY' ν m (Real.sin r ^ 2)) / max (gD' m (Real.sin r ^ 2)) (gY' ν m (Real.sin r ^ 2))) *
      (√((ν - 1) * (1 - m / ν)))⁻¹ := fun hc => by
    rw [← div_eq_mul_inv, le_div_iff₀ k0]; exact X_le_T g h.toAng h.S0 hc
  obtain ⟨e, e0, hd, e1, e2, e3⟩ := hL
  have G0 : 0 ≤ gG ν m r := by unfold gG dl; positivity
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := pay (P := incP ν m r) (inv_pos.2 k0) (div_eq_mul_inv _ _) (by rw [eT]; ring) e0 L0.le hd e1 e2 e3
    (div_nonneg (le_min D0.le Y0.le) (D0.le.trans (le_max_left _ _))) hG G0 (Real.cos_le_one r) hx
  have Lp := mul_pos L0 (inv_pos.2 k0)
  obtain ⟨-, -, -, -, s1, s2⟩ := pole_fin hp (div_pos L0 k0).ne' hX
  rw [div_eq_mul_inv L, abs_of_pos Lp, abs_of_nonneg X0] at s1 s2
  refine ⟨_, _, by rw [eT]; ring, t0, t1, t2, t3, ?_, s2.trans ?_⟩
  · have t4 := abs_le.1 t4
    have s1 := abs_le.1 s1
    rw [abs_le]
    norm_num at t4 s1 ⊢
    constructor <;> linarith only [t4.1, t4.2, s1.1, s1.2, eT, X0, Lp]
  · linarith only [t5, X0, t0, G0]

end Mathri.Special.Ellint3.F64
