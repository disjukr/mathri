/-
`Π(n, φ)` for `n > 1`, `0 < φ < π/2`, on both sides of the pole, under a small change of `m`: at most `24ε·gG` (`pole_near`).
The logarithm of the pole, `tL b E = log(1 + G/|E² - b²|)/(2b)`, changes by a relative `8ε` where `b`, `E` and `E² - b²` do by `ε`
(`tL_near`), for `log(1 + a)` changes by less than `a` does, relatively.
-/
module

public import Mathri.Special.Ellint3.F32.Value
public import Mathri.Special.Ellint3.F64.QOk
import Mathri.Special.Ellint3.F64.ArgsInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real

variable {ν m m' φ ε : ℝ}

/-- `log(1 + a)`. -/
private theorem log1_near {a a' : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (h1 : a' ≤ (1 + 4 * ε) * a) (h2 : (1 - 4 * ε) * a ≤ a') :
    log (1 + a') ≤ (1 + 16 / 3 * ε) * log (1 + a) ∧ (1 - 16 / 3 * ε) * log (1 + a) ≤ log (1 + a') := by
  have p : 0 < 1 + a := by linarith only [a0]
  have c : 0 ≤ (1 - 4 * ε) * a := mul_nonneg (by linarith only [e1]) a0
  have p' : 0 < 1 + a' := by linarith only [c, h2]
  -- `a/(1 + a) ≤ log(1 + a)`
  have l : a / (1 + a) ≤ log (1 + a) := by
    have := Real.one_sub_inv_le_log_of_pos p
    rwa [show 1 - (1 + a)⁻¹ = a / (1 + a) by field_simp; ring] at this
  have q0 : 0 ≤ a / (1 + a) := div_nonneg a0 p.le
  have L0 := q0.trans l
  constructor
  · have := log_le_sub_one_of_pos (div_pos p' p)
    rw [log_div p'.ne' p.ne'] at this
    have t : (1 + a') / (1 + a) - 1 ≤ 4 * ε * (a / (1 + a)) := by
      rw [show (1 + a') / (1 + a) - 1 = (a' - a) / (1 + a) by field_simp; ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [h1]) p.le
    have u := mul_le_mul_of_nonneg_left l e0
    linarith only [this, t, u, mul_nonneg e0 L0]
  · have := log_le_sub_one_of_pos (div_pos p p')
    rw [log_div p.ne' p'.ne'] at this
    have t : (1 + a) / (1 + a') - 1 ≤ 16 / 3 * ε * (a / (1 + a)) := by
      rw [show (1 + a) / (1 + a') - 1 = (a - a') / (1 + a') by field_simp; ring, ← mul_div_assoc, div_le_div_iff₀ p' p]
      have k1 : 3 / 4 * (1 + a) ≤ 1 + a' := by linarith only [h2, mul_le_mul_of_nonneg_right e1 a0, a0]
      have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 3) e0) a0)
      have k3 := mul_le_mul_of_nonneg_right (show a - a' ≤ 4 * ε * a by linarith only [h2]) p.le
      linarith only [k2, k3]
    have u := mul_le_mul_of_nonneg_left l e0
    linarith only [this, t, u]

private theorem minmax {b b' D D' : ℝ} (e1 : ε ≤ 1 / 16) (hb1 : b' ≤ (1 + ε) * b) (hb2 : (1 - ε) * b ≤ b')
    (hD1 : D' ≤ (1 + ε) * D) (hD2 : (1 - ε) * D ≤ D') (e0 : 0 ≤ ε) :
    (min b' D' ≤ (1 + ε) * min b D ∧ (1 - ε) * min b D ≤ min b' D') ∧ max b' D' ≤ (1 + ε) * max b D ∧ (1 - ε) * max b D ≤ max b' D' := by
  have p : 0 ≤ 1 + ε := by linarith only [e0]
  have q : 0 ≤ 1 - ε := by linarith only [e1]
  rw [mul_min_of_nonneg _ _ p, mul_min_of_nonneg _ _ q, mul_max_of_nonneg _ _ p, mul_max_of_nonneg _ _ q]
  exact ⟨⟨min_le_min hb1 hD1, min_le_min hb2 hD2⟩, max_le_max hb1 hD1, max_le_max hb2 hD2⟩

/-- **The logarithm of the pole.** -/
theorem tL_near {b b' D D' : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (b0 : 0 < b) (D0 : 0 < D) (hW : D ^ 2 - b ^ 2 ≠ 0) (hb : |b' - b| ≤ ε * b) (hD : |D' - D| ≤ ε * D)
    (h : |(|D' ^ 2 - b' ^ 2| - |D ^ 2 - b ^ 2|)| ≤ ε * |D ^ 2 - b ^ 2|) : |tL b' D' - tL b D| ≤ 8 * ε * tL b D := by
  have ab := abs_le.1 hb
  have aD := abs_le.1 hD
  have aW := abs_le.1 h
  have W0 := abs_pos.2 hW
  obtain ⟨⟨m1, m2⟩, M1, M2⟩ := minmax (b := b) (D := D) (b' := b') (D' := D') e1 (by linarith only [ab.2]) (by linarith only [ab.1]) (by linarith only [aD.2])
    (by linarith only [aD.1]) e0
  have n0 : 0 < min b D := lt_min b0 D0
  have N0 : 0 < max b D := lt_max_of_lt_left b0
  unfold tL
  generalize |D ^ 2 - b ^ 2| = W at *
  generalize |D' ^ 2 - b' ^ 2| = W' at *
  generalize min b D = x at *
  generalize min b' D' = x' at *
  generalize max b D = y at *
  generalize max b' D' = y' at *
  have ex : 0 < 1 - ε := by linarith only [e1]
  have x0' : 0 < x' := (mul_pos ex n0).trans_le m2
  have y0' : 0 < y' := (mul_pos ex N0).trans_le M2
  have W0' : 0 < W' := by linarith only [aW.1, mul_le_mul_of_nonneg_right e1 W0.le, W0]
  have b0' : 0 < b' := by linarith only [ab.1, mul_le_mul_of_nonneg_right e1 b0.le, b0]
  have g0 : 0 < 2 * x * (y + x) := by positivity
  have g1 : 2 * x' * (y' + x') ≤ (1 + ε) ^ 2 * (2 * x * (y + x)) := by
    have := mul_le_mul m1 (add_le_add M1 m1) (by positivity) (by positivity)
    linarith only [this]
  have g2 : (1 - ε) ^ 2 * (2 * x * (y + x)) ≤ 2 * x' * (y' + x') := by
    have := mul_le_mul m2 (add_le_add M2 m2) (by positivity) x0'.le
    linarith only [this]
  generalize 2 * x * (y + x) = G at *
  generalize 2 * x' * (y' + x') = G' at *
  have a0 : 0 < G / W := div_pos g0 W0
  have ee := mul_le_mul_of_nonneg_left e1 e0
  have h1 : G' / W' ≤ (1 + 4 * ε) * (G / W) := by
    rw [div_le_iff₀ W0', show (1 + 4 * ε) * (G / W) * W' = (1 + 4 * ε) * (W' / W) * G by field_simp]
    refine g1.trans (mul_le_mul_of_nonneg_right ?_ g0.le)
    have : 1 - ε ≤ W' / W := by rw [le_div_iff₀ W0]; linarith only [aW.1]
    have := mul_le_mul_of_nonneg_left this (by linarith only [e0] : 0 ≤ 1 + 4 * ε)
    linarith only [this, ee, e0]
  have h2 : (1 - 4 * ε) * (G / W) ≤ G' / W' := by
    rw [le_div_iff₀ W0', show (1 - 4 * ε) * (G / W) * W' = (1 - 4 * ε) * (W' / W) * G by field_simp]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ g0.le) g2
    have : W' / W ≤ 1 + ε := by rw [div_le_iff₀ W0]; linarith only [aW.2]
    have := mul_le_mul_of_nonneg_left this (by linarith only [e1] : 0 ≤ 1 - 4 * ε)
    linarith only [this, ee, e0, sq_nonneg ε]
  obtain ⟨l1, l2⟩ := log1_near a0.le e0 e1 h1 h2
  have L0 : 0 ≤ log (1 + G / W) := log_nonneg (by linarith only [a0])
  generalize log (1 + G / W) = L at *
  generalize log (1 + G' / W') = L' at *
  have T0 : 0 ≤ L / (2 * b) := by positivity
  rw [abs_le]
  constructor
  · have : (1 - 8 * ε) * (L / (2 * b)) ≤ L' / (2 * b') := by
      rw [le_div_iff₀ (by positivity), show (1 - 8 * ε) * (L / (2 * b)) * (2 * b') = (1 - 8 * ε) * (b' / b) * L by field_simp]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ L0) l2
      have : b' / b ≤ 1 + ε := by rw [div_le_iff₀ b0]; linarith only [ab.2]
      have := mul_le_mul_of_nonneg_left this (by linarith only [e1] : 0 ≤ 1 - 8 * ε)
      linarith only [this, e0, sq_nonneg ε]
    linarith only [this]
  · have : L' / (2 * b') ≤ (1 + 8 * ε) * (L / (2 * b)) := by
      rw [div_le_iff₀ (by positivity), show (1 + 8 * ε) * (L / (2 * b)) * (2 * b') = (1 + 8 * ε) * (b' / b) * L by field_simp]
      refine l1.trans (mul_le_mul_of_nonneg_right ?_ L0)
      have : 1 - ε ≤ b' / b := by rw [le_div_iff₀ b0]; linarith only [ab.1]
      have := mul_le_mul_of_nonneg_left this (by linarith only [e0] : 0 ≤ 1 + 8 * ε)
      linarith only [this, ee, e0]
    linarith only [this]

/-- `√`. -/
private theorem sqrt_near {B B' : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (B0 : 0 ≤ B) (h : |B' - B| ≤ ε * B) : |√B' - √B| ≤ ε * √B := by
  have a := abs_le.1 h
  have q := Real.sq_sqrt B0
  have s0 := Real.sqrt_nonneg B
  have ee := mul_le_mul_of_nonneg_left e1 e0
  have t : ε * ε * B ≤ ε * B := mul_le_mul_of_nonneg_right (by linarith only [ee, e0]) B0
  rw [abs_le]
  constructor
  · have : (1 - ε) * √B ≤ √B' := Real.le_sqrt_of_sq_le (by rw [mul_pow, q]; linarith only [a.1, t])
    linarith only [this]
  · have : √B' ≤ (1 + ε) * √B := (Real.sqrt_le_left (mul_nonneg (by linarith only [e0]) s0)).2 (by
      rw [mul_pow, q]; linarith only [a.2, mul_nonneg e0 B0, mul_nonneg (sq_nonneg ε) B0])
    linarith only [this]

private theorem bR_sq {σ : ℝ} (hν : 1 < ν) (hN : m / ν < 1) (s0 : 0 ≤ σ) : bR ν m σ ^ 2 = (ν - 1) * (1 - m / ν) * σ := by
  have k := mul_pos (by linarith only [hν] : 0 < ν - 1) (by linarith only [hN] : 0 < 1 - m / ν)
  unfold bR
  rw [Real.sq_sqrt (by positivity), abs_of_pos k]

/-- **`T` for `ν > 1`.** -/
theorem T_near (h : In0 m φ) (h' : In0 m' φ) (hν : 1 < ν) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hw : 1 - ν * sin φ ^ 2 ≠ 0)
    (hm : |m' - m| ≤ ε * (1 - m * sin φ ^ 2)) (hN : |m' - m| ≤ ε * (1 - m / ν)) :
    |tR ν m' (sin φ ^ 2) (cos φ) (dl m' φ) - tR ν m (sin φ ^ 2) (cos φ) (dl m φ)| ≤ 8 * ε * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) := by
  have n0 : 0 < ν := by linarith only [hν]
  have N1 : m / ν < 1 := (div_lt_one n0).2 (h.m1.trans_lt hν)
  have N1' : m' / ν < 1 := (div_lt_one n0).2 (h'.m1.trans_lt hν)
  have C0 := h.C0
  have σ0 : 0 < sin φ ^ 2 := pow_pos h.S0 2
  have hm1 : |m' - m| * sin φ ^ 2 ≤ ε * (1 - m * sin φ ^ 2) := (mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one φ)).trans hm
  have hb := ch_le σ0.le le_rfl e0 hm1
  have b2 := bR_sq hν N1 σ0.le
  have b2' := bR_sq hν N1' σ0.le
  have y0 : 0 < 1 - m / ν * sin φ ^ 2 := h.d.trans_le (dl_le_pN h.m0 hν.le φ)
  have y0' : 0 < 1 - m' / ν * sin φ ^ 2 := h'.d.trans_le (dl_le_pN h'.m0 hν.le φ)
  have e := sq_diff n0.ne' h.hC h.hD
  have e' := sq_diff n0.ne' h.hC h'.hD
  have ey : |1 - m' / ν * sin φ ^ 2 - (1 - m / ν * sin φ ^ 2)| ≤ ε * (1 - m / ν * sin φ ^ 2) := by
    rw [show 1 - m' / ν * sin φ ^ 2 - (1 - m / ν * sin φ ^ 2) = (1 - m' * sin φ ^ 2 - (1 - m * sin φ ^ 2)) / ν by field_simp; ring, abs_div, abs_of_pos n0]
    exact ((div_le_self (abs_nonneg _) hν.le).trans hb).trans (mul_le_mul_of_nonneg_left (dl_le_pN h.m0 hν.le φ) e0)
  have b0 : 0 < bR ν m (sin φ ^ 2) := Real.sqrt_pos.2 (mul_pos (abs_pos.2 (mul_ne_zero (by linarith only [hν]) (by linarith only [N1]))) σ0)
  have hD : |dl m' φ - dl m φ| ≤ ε * dl m φ := sqrt_near e0 e1 h.d.le hb
  have hB : |bR ν m' (sin φ ^ 2) - bR ν m (sin φ ^ 2)| ≤ ε * bR ν m (sin φ ^ 2) := by
    refine sqrt_near e0 e1 (by positivity) ?_
    have ν0 : 0 < ν - 1 := by linarith only [hν]
    rw [abs_of_pos (mul_pos ν0 (by linarith only [N1'])), abs_of_pos (mul_pos ν0 (by linarith only [N1])),
      show (ν - 1) * (1 - m' / ν) * sin φ ^ 2 - (ν - 1) * (1 - m / ν) * sin φ ^ 2 = -((ν - 1) * sin φ ^ 2 * ((m' - m) / ν)) by field_simp; ring,
      abs_neg, abs_mul, abs_of_pos (mul_pos ν0 σ0), abs_div, abs_of_pos n0]
    have := mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg (m' - m)) hν.le).trans hN) (mul_pos ν0 σ0).le
    linarith only [this]
  unfold tR
  rw [ite_eq_right hν.not_gt, ite_eq_right hν.ne', ite_eq_right hν.not_gt, ite_eq_right hν.ne']
  rw [← b2] at e
  rw [← b2'] at e'
  refine tL_near e0 e1 b0 (mul_pos h.D0 C0) (by rw [e]; exact mul_ne_zero hw y0.ne') hB ?_ ?_
  · rw [← sub_mul, abs_mul, abs_of_pos C0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hD C0.le
  · rw [e, e', abs_mul, abs_mul, abs_of_pos y0, abs_of_pos y0', ← mul_sub, abs_mul, abs_abs]
    have := mul_le_mul_of_nonneg_left ey (abs_nonneg (1 - ν * sin φ ^ 2))
    linarith only [this]

theorem gG_nn (ν m φ : ℝ) : 0 ≤ gG ν m φ := div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- **`Π` for `ν > 1` in the first quadrant.** -/
theorem pole_near (h : In0 m φ) (h' : In0 m' φ) (hν : 1 < ν) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hw : 1 - ν * sin φ ^ 2 ≠ 0)
    (hm : |m' - m| ≤ ε * (1 - m * sin φ ^ 2)) (hN : |m' - m| ≤ ε * (1 - m / ν)) : |incP ν m' φ - incP ν m φ| ≤ 24 * ε * gG ν m φ := by
  have n0 : 0 < ν := by linarith only [hν]
  have N1 : m / ν < 1 := (div_lt_one n0).2 (h.m1.trans_lt hν)
  have N1' : m' / ν < 1 := (div_lt_one n0).2 (h'.m1.trans_lt hν)
  have S0 := h.S0
  have P0 : 0 < |1 - ν * sin φ ^ 2| * dl m φ := mul_pos (abs_pos.2 hw) h.D0
  have t := mul_le_mul_of_nonneg_left (T_near h h' hν e0 e1 hw hm hN) S0.le
  have x := X_near h.toAng h'.toAng hν e0 e1 hm hw
  have tl := T_le h hν.le N1 hw
  rw [piT h n0.ne' N1 hw, piT h' n0.ne' N1' hw]
  have g : gG ν m φ = sin φ / (|1 - ν * sin φ ^ 2| * dl m φ) := by unfold gG; rw [abs_of_pos S0]
  have a1 : sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) ≤ gG ν m φ := by
    rw [g]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right S0.le (cos_le_one φ)) P0.le
  have a2 : φ / (|1 - ν * sin φ ^ 2| * dl m φ) ≤ 8 / 5 * gG ν m φ := by
    rw [g, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ P0.le
    have := mul_le_sin h.p0 h.p1
    have k : 5 / 8 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith only [pi_lt_d2]
    linarith only [this, mul_le_mul_of_nonneg_right k h.p0]
  rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub] at t
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) from fun a b c d => by ring]
  refine (abs_sub _ _).trans ?_
  have u1 := mul_le_mul_of_nonneg_left (tl.trans (mul_le_mul_of_nonneg_left a1 zero_le_two)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) e0)
  have u2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) e0)
  linarith only [t, x, u1, u2]

end Mathri.Special.Ellint3.F64
