/-
The arguments of the kernel: `P` and `Q` in binary64, one of them exact and the other rounded once (`In`), and `log p` from both of them (`lp_near`):
`(1 - P) - Q` is exactly what `P` lacks of `p`.
-/
module

public import Mathri.Special.GammaIncInv.F32.Fn
public import Mathri.Special.GammaInc.F32.Kern
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc

/-- What is needed of the programs called. -/
def KerOK (K : Ker) : Prop := ∃ em, Mathri.Special.GammaInc.F32.KerOK ⟨K.ex, em, K.lg⟩

/-! ## One operation -/

section
variable {X Y : Binary64}

private theorem e1000 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem add_r (hX : Fin64 X) (hY : Fin64 Y) (h : |val X + val Y| ≤ 2 ^ 1000) :
    Fin64 (X + Y) ∧ |val (X + Y) - (val X + val Y)| ≤ 1 / 2 ^ 53 * |val X + val Y| + 1 / 2 ^ 1000 := by
  have f := add_fin hX hY (h.trans e1000); exact ⟨f, by rw [add_val f]; exact rn64 _⟩
theorem sub_r (hX : Fin64 X) (hY : Fin64 Y) (h : |val X - val Y| ≤ 2 ^ 1000) :
    Fin64 (X - Y) ∧ |val (X - Y) - (val X - val Y)| ≤ 1 / 2 ^ 53 * |val X - val Y| + 1 / 2 ^ 1000 := by
  have f := sub_fin hX hY (h.trans e1000); exact ⟨f, by rw [sub_val f]; exact rn64 _⟩
theorem mul_r (hX : Fin64 X) (hY : Fin64 Y) (h : |val X * val Y| ≤ 2 ^ 1000) :
    Fin64 (X * Y) ∧ |val (X * Y) - val X * val Y| ≤ 1 / 2 ^ 53 * |val X * val Y| + 1 / 2 ^ 1000 := by
  have f := mul_fin hX hY (h.trans e1000); exact ⟨f, by rw [mul_val f]; exact rn64 _⟩
theorem div_r (hX : Fin64 X) (hY : Fin64 Y) (h0 : val Y ≠ 0) (h : |val X / val Y| ≤ 2 ^ 1000) :
    Fin64 (X / Y) ∧ |val (X / Y) - val X / val Y| ≤ 1 / 2 ^ 53 * |val X / val Y| + 1 / 2 ^ 1000 := by
  have f := div_fin hX hY h0 (h.trans e1000); exact ⟨f, by rw [div_val hY f]; exact rn64 _⟩
end

theorem one64 : Fin64 (cN 1) ∧ val (cN 1) = 1 := by
  obtain ⟨f, v⟩ := cN_spec (n := 1) (by norm_num); exact ⟨f, by rw [v]; norm_num⟩

/-! ## The arguments -/

/-- `P` and `Q` for `p + q = 1`; `D` is `(1 - P) - Q`. -/
structure In (A P Q : Binary64) (a p q : ℝ) : Prop where
  pq : p + q = 1
  p0 : 1 / 2 ^ 149 ≤ p
  q0 : 1 / 2 ^ 149 ≤ q
  a0 : 1 / 2 ^ 149 ≤ a
  a1 : a ≤ 340282346638528859811704183484516925440
  fA : Fin64 A
  eA : val A = a
  fP : Fin64 P
  hP : |val P - p| ≤ 1 / 2 ^ 52 * p
  fQ : Fin64 Q
  hQ : |val Q - q| ≤ 1 / 2 ^ 52 * q
  dq : |p - val P| ≤ q
  fD : Fin64 (cN 1 - P - Q)
  hD : val (cN 1 - P - Q) = p - val P

private theorem small1000 {x : ℝ} (h : 1 / 2 ^ 149 ≤ x) : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 200 * x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [one_div_mul_one_div, ← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `1 - Y` for a binary64 `Y` in `(0, 1)`: the rounding, and that `1` less the result, and what is lost, are binary64 values. -/
theorem one_sub {Y : Binary64} (fY : Fin64 Y) (y0 : 1 / 2 ^ 149 ≤ val Y) (y1 : 1 / 2 ^ 149 ≤ 1 - val Y) :
    Fin64 (cN 1 - Y) ∧ |val (cN 1 - Y) - (1 - val Y)| ≤ 1 / 2 ^ 52 * (1 - val Y) ∧ |val (cN 1 - Y) - (1 - val Y)| ≤ val Y ∧
      Fin64 (cN 1 - (cN 1 - Y)) ∧ val (cN 1 - (cN 1 - Y)) = 1 - val (cN 1 - Y) ∧
      Fin64 (cN 1 - (cN 1 - Y) - Y) ∧ val (cN 1 - (cN 1 - Y) - Y) = 1 - val Y - val (cN 1 - Y) := by
  obtain ⟨f1, v1⟩ := one64
  have Y0 : 0 < val Y := lt_of_lt_of_le (by positivity) y0
  have Y1 : 0 < 1 - val Y := lt_of_lt_of_le (by positivity) y1
  have b1 : |val (cN 1) - val Y| = 1 - val Y := by rw [v1, abs_of_pos Y1]
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) ↔ (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) by rw [zpow_one]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fS : Fin64 (cN 1 - Y) := sub_fin f1 fY (by rw [b1]; linarith only [y0, Y0, big])
  have vS := sub_val fS
  rw [v1] at vS
  -- the error is at most `val Y`, as `1` is a binary64 value
  have e2 : |val (cN 1 - Y) - (1 - val Y)| ≤ val Y := by
    have g1 : OnGrid 1 := by have := onGrid_val f1; rwa [v1] at this
    have := Model.abs_roundAt_sub_le_abs_sub (fmt := fmt) ((onGrid_iff _).2 g1) (1 - val Y)
    rw [vS]; refine this.trans ?_
    rw [show (1 : ℝ) - (1 - val Y) = val Y by ring, abs_of_pos Y0]
  have e3 : |val (cN 1 - Y) - (1 - val Y)| ≤ 1 / 2 ^ 52 * (1 - val Y) := by
    have := rn64 (1 - val Y)
    rw [← vS, abs_of_pos Y1] at this
    linarith only [this, small1000 y1, Y1]
  obtain ⟨k1, k2⟩ := abs_le.1 e3
  -- `1` less the result
  have g2 : OnGrid (1 - val (cN 1 - Y)) := by
    obtain ⟨E, E1, E2⟩ := exists_binade Y0.ne'
    have E3 : E < 0 := by
      by_contra hc
      have : (1 : ℝ) ≤ 2 ^ E := one_le_zpow₀ (by norm_num) (not_lt.1 hc)
      rw [abs_of_pos Y0] at E1; linarith only [this, E1, Y1]
    have E4 : -1022 ≤ E := by
      by_contra hc
      have h1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
      rw [abs_of_pos Y0] at E2; exact absurd y0 (not_le.2 (E2.trans_le (h1.trans h2.le)))
    rw [vS]
    refine sub_round_onGrid (-53) E ⟨2 ^ 53, by norm_num⟩ (onGrid_val fY) E1 E2 (by omega) ?_ E4
    rw [abs_of_pos Y1]; norm_num; linarith only [Y0]
  have g3 : OnGrid (1 - val Y - val (cN 1 - Y)) := by
    have := add_err_onGrid (a := 1) (b := -val Y) (by have := onGrid_val f1; rwa [v1] at this) (onGrid_neg (onGrid_val fY))
    rw [vS]; rwa [← sub_eq_add_neg] at this
  have l2 : (2 : ℝ) ≤ 2 ^ 1000 := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have f2 := (sub_r f1 fS (by rw [v1]; rw [abs_le]; constructor <;> linarith only [k1, k2, Y0, Y1, l2])).1
  have v2 : val (cN 1 - (cN 1 - Y)) = 1 - val (cN 1 - Y) := by
    have := sub_exact f2 (by rw [v1]; exact g2); rwa [v1] at this
  have e4 : val (cN 1 - (cN 1 - Y)) - val Y = 1 - val Y - val (cN 1 - Y) := by rw [v2]; ring
  have f3 := (sub_r f2 fY (by rw [e4, abs_le]; constructor <;> linarith only [k1, k2, Y0, Y1, l2])).1
  exact ⟨fS, e3, e2, f2, v2, f3, by rw [← e4]; exact sub_exact f3 (by rw [e4]; exact g3)⟩

/-! ## `log p` -/

theorem lp_near {K : Ker} (hK : KerOK K) {A P Q : Binary64} {a p q : ℝ} (h : In A P Q a p q) :
    Ab 40 ((cN 1 - P - Q) / P + K.lg.run P) (Real.log p) (2 * -Real.log p) := by
  obtain ⟨em, hK⟩ := hK
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h.p0
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have p1 : p = 1 - q := by linarith only [h.pq]
  obtain ⟨c1, c2⟩ := abs_le.1 h.hP
  have P0 : 0 < val P := by linarith only [c1, p0]
  -- `p = P·(1 + w)`
  set w := (p - val P) / val P with hw
  have w1 : |w| ≤ 1 / 2 ^ 51 := by
    rw [hw, abs_div, abs_of_pos P0, div_le_iff₀ P0, abs_sub_comm]; linarith only [h.hP, c1, p0]
  set l := -Real.log p with hl
  have lq : q ≤ l := by have := Real.log_le_sub_one_of_pos p0; rw [hl]; linarith only [this, p1]
  have l0 : 0 < l := q0.trans_le lq
  have w2 : |w| ≤ 4 * l := by
    rcases le_total p (1 / 2) with hp | hp
    · have : 1 / 2 ≤ q := by linarith only [hp, p1]
      linarith only [w1, this, lq]
    · rw [hw, abs_div, abs_of_pos P0, div_le_iff₀ P0]
      have e := h.dq
      have : 1 / 4 ≤ val P := by linarith only [c1, hp]
      have k := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * l)
      linarith only [e, k, lq]
  have ep : p = val P * (1 + w) := by rw [hw]; field_simp; ring
  have w3 := (abs_le.1 w1).1
  have w4 : 0 < 1 + w := by linarith only [w3]
  have el : Real.log p = Real.log (val P) + Real.log (1 + w) := by rw [ep, Real.log_mul P0.ne' w4.ne']
  have lw : |Real.log (1 + w) - w| ≤ 1 / 2 ^ 48 * l := by
    have g1 := Real.log_le_sub_one_of_pos w4
    have g2 := Real.one_sub_inv_le_log_of_pos w4
    have g3 : w - w ^ 2 * 2 ≤ 1 - (1 + w)⁻¹ := by
      rw [show 1 - (1 + w)⁻¹ = w / (1 + w) by field_simp; ring, le_div_iff₀ w4]
      have : 0 ≤ w ^ 2 * (1 + 2 * w) := mul_nonneg (sq_nonneg _) (by linarith only [w3])
      linarith only [this]
    have g4 : w ^ 2 ≤ 1 / 2 ^ 51 * (4 * l) := by
      rw [← sq_abs, pow_two]; exact mul_le_mul w1 w2 (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, g4, l0]
  have l1 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 200 * l := small1000 (h.q0.trans lq)
  have l3 : l ≤ 2 ^ 8 := by
    have := Real.log_le_log (by positivity) h.p0
    have l2 := Real.log_two_lt_d9
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; rw [hl]; linarith only [this, l2]
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- the quotient
  have e1 : val (cN 1 - P - Q) / val P = w := by rw [h.hD]
  obtain ⟨f1, d1⟩ := div_r h.fD h.fP P0.ne' (by rw [e1]; linarith only [w1, big])
  rw [e1] at d1
  obtain ⟨f2, d2⟩ := Mathri.Special.GammaInc.F32.lg_ab hK h.fP P0
  have L1 : |Real.log (val P)| ≤ 6 * l := by
    obtain ⟨a1, a2⟩ := abs_le.1 lw
    obtain ⟨a3, a4⟩ := abs_le.1 w2
    rw [abs_le]; constructor <;> linarith only [el, hl, a1, a2, a3, a4, l0]
  obtain ⟨b1, b2⟩ := abs_le.1 d1
  obtain ⟨b3, b4⟩ := abs_le.1 d2
  obtain ⟨b5, b6⟩ := abs_le.1 lw
  obtain ⟨b7, b8⟩ := abs_le.1 w2
  obtain ⟨b9, b10⟩ := abs_le.1 L1
  have s1 : |val ((cN 1 - P - Q) / P) + val (K.lg.run P)| ≤ 2 * l := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, b3, b4, b5, b6, w2, L1, l1, l0, el, hl]
  obtain ⟨f3, d3⟩ := add_r f1 f2 (s1.trans (by linarith only [l3, big]))
  obtain ⟨b11, b12⟩ := abs_le.1 d3
  refine ⟨f3, by rw [abs_le]; constructor <;> linarith only [hl, l0], ?_⟩
  rw [abs_le]; push_cast
  constructor <;> linarith only [b1, b2, b3, b4, b5, b6, b11, b12, w2, L1, l1, l0, el, hl, s1]

end Mathri.Special.GammaIncInv.F32
