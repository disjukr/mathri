/-
The terms of the end that `F(k, φ)` and `E(k, φ)` share: `1/a` in a pair (`pInv`, `pInv_near`) and `μ = (f/a)²`, `P(μ) - 1`,
`S = as/U` and `τ·S·(C/U)·μ` (`sumV`, `sumV_ok`).
-/
module

public import Mathri.Special.F64.EllSumInv
public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.F64.EllPoly
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {a f U s C τ T δ K : ℝ}

/-- What `sumV` promises, `W = τ·S`. -/
structure SumOK (w : SumV) (μ S R W : ℝ) : Prop where
  fm : Fin64 w.mu
  fp : Fin64 w.p0
  fS : Fin64 w.S
  fG : Fin64 w.G
  mu : |val w.mu - μ| ≤ 23 / 1000 / 2 ^ 53
  p0 : |val w.p0 - (ellP μ - 1)| ≤ 8 / 1000 / 2 ^ 53
  S2 : |val w.S - S| ≤ 10 / 2 ^ 53
  G : |val w.G - W * R * μ| ≤ 57 / 1000 / 2 ^ 53 * |W| + 9 / 2 ^ 900

theorem p0T_eq (μ : ℝ) : ellP μ - 1 = μ * p0T μ := by unfold ellP p0T; ring

theorem sumV_ok (b : Bool) {ia hf ah Uh sh Ch ht : Binary64} (a0 : 1 / 32 ≤ a) (a1 : a ≤ 1) (fi : Fin64 ia) (hi : |val ia - 1 / a| ≤ 5 / 2 / 2 ^ 53 * (1 / a))
    (ff : Fin64 hf) (hF : |val hf - f| ≤ 13 / 100 / 2 ^ 53 * a) (f0 : 0 ≤ f) (f1 : f ≤ 381 / 10000 * a)
    (fa : Fin64 ah) (ha : |val ah - a| ≤ 5 / 4 / 2 ^ 53 * a) (fU : Fin64 Uh) (hU : |val Uh - U| ≤ 4 / 2 ^ 53 * U) (fs : Fin64 sh) (hs : |val sh - s| ≤ 5 / 4 / 2 ^ 53 * s)
    (fC : Fin64 Ch) (hC : |val Ch - C| ≤ 4 / 2 ^ 53 * C) (U0 : 1 / 2 ^ 40 ≤ U) (U2 : U ≤ 2) (s0 : 0 < s) (s1 : s ≤ 2) (C0 : 0 < C) (S1 : a * s ≤ U) (R1 : C ≤ U)
    (ft : Fin64 ht) (ht1 : |val ht| ≤ 1) :
    SumOK (sumV b ia hf ah Uh sh Ch ht) ((f / a) ^ 2) (a * s / U) (C / U) (val ht * (a * s / U)) := by
  have ap : 0 < a := by linarith only [a0]
  have Up : 0 < U := lt_of_lt_of_le (by positivity) U0
  have big : (4096 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  obtain ⟨fo, vo⟩ := dq_one_ok
  have V0 : 0 < 1 / a := by positivity
  have aV : a * (1 / a) = 1 := by field_simp
  -- `v = f/a`
  obtain ⟨v0, v1⟩ : 0 ≤ f / a ∧ f / a ≤ 381 / 10000 := ⟨by positivity, by rw [div_le_iff₀ ap]; exact f1⟩
  have m0 : (f / a) ^ 2 ≤ 146 / 100000 := (pow_le_pow_left₀ v0 v1 2).trans (by norm_num)
  obtain ⟨g1, e1⟩ := mulN ff fi hF hi (A := 381 / 10000 * a) (B := 1 / a) (by rw [abs_of_nonneg f0]; exact f1) (le_of_eq (abs_of_pos V0)) (by
    rw [show (381 / 10000 * a + 13 / 100 / 2 ^ 53 * a) * (1 / a + 5 / 2 / 2 ^ 53 * (1 / a)) = (381 / 10000 + 13 / 100 / 2 ^ 53) * (1 + 5 / 2 / 2 ^ 53) * (a * (1 / a)) by ring, aV]
    exact le_trans (by norm_num) big)
  have e1 : |val (hf * ia) - f / a| ≤ 27 / 100 / 2 ^ 53 := by
    rw [show f * (1 / a) = f / a by ring,
      show 381 / 10000 * a * (5 / 2 / 2 ^ 53 * (1 / a)) + 1 / a * (13 / 100 / 2 ^ 53 * a) + 13 / 100 / 2 ^ 53 * a * (5 / 2 / 2 ^ 53 * (1 / a)) +
        1 / 2 ^ 53 * ((381 / 10000 * a + 13 / 100 / 2 ^ 53 * a) * (1 / a + 5 / 2 / 2 ^ 53 * (1 / a))) + 1 / 2 ^ 1000 =
        (381 / 10000 * (5 / 2 / 2 ^ 53) + 13 / 100 / 2 ^ 53 + 13 / 100 / 2 ^ 53 * (5 / 2 / 2 ^ 53) + 1 / 2 ^ 53 * ((381 / 10000 + 13 / 100 / 2 ^ 53) * (1 + 5 / 2 / 2 ^ 53))) * (a * (1 / a)) + 1 / 2 ^ 1000 by ring, aV] at e1
    exact e1.trans (by norm_num)
  obtain ⟨g2, e2⟩ := mulN g1 g1 e1 e1 (A := 381 / 10000) (B := 381 / 10000) (by rw [abs_of_nonneg v0]; exact v1) (by rw [abs_of_nonneg v0]; exact v1)
    (le_trans (by norm_num) big)
  rw [← sq] at e2
  have e2 : |val (hf * ia * (hf * ia)) - (f / a) ^ 2| ≤ 23 / 1000 / 2 ^ 53 := e2.trans (by norm_num)
  -- `P - 1`
  have m00 : 0 ≤ (f / a) ^ 2 := sq_nonneg _
  obtain ⟨g3, e3⟩ := p0_near b g2 m00 (m0.trans (by norm_num)) (e2.trans (by norm_num))
  have Pb : |p0T ((f / a) ^ 2)| ≤ 251 / 1000 := by
    have h1 := mul_le_mul m0 m0 m00 (by norm_num)
    have p3 : 0 ≤ (f / a) ^ 2 * (f / a) ^ 2 * (f / a) ^ 2 := by positivity
    have p3' := mul_le_mul_of_nonneg_left m0 (mul_nonneg m00 m00)
    have p4 := mul_le_mul h1 h1 (mul_nonneg m00 m00) (by norm_num)
    have p4' : 0 ≤ (f / a) ^ 2 * (f / a) ^ 2 * ((f / a) ^ 2 * (f / a) ^ 2) := by positivity
    unfold p0T
    generalize (f / a) ^ 2 = μ at *
    rw [abs_of_nonneg (by positivity)]
    linarith only [m0, m00, h1, p3, p3', p4, p4']
  obtain ⟨g4, e4⟩ := mulN g2 g3 e2 e3 (le_of_eq (abs_of_nonneg m00)) Pb (by
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add m0 le_rfl) (by positivity)) (le_trans (by norm_num) big))
  rw [← p0T_eq] at e4
  have e4 : |val (hf * ia * (hf * ia) * p0F b (hf * ia * (hf * ia))) - (ellP ((f / a) ^ 2) - 1)| ≤ 8 / 1000 / 2 ^ 53 := by linarith only [e4, m0, m00, t1, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 53 / 2 ^ 40)]
  -- the reciprocal of `U`
  have iU0 : 0 < 1 / U := by positivity
  have iU1 : 1 / U ≤ 2 ^ 40 := by rw [div_le_iff₀ Up]; linarith only [U0, (by norm_num : (2 : ℝ) ^ 40 * (1 / 2 ^ 40) = 1)]
  have iU2 : 1 / 2 ≤ 1 / U := by rw [le_div_iff₀ Up]; linarith only [U2]
  obtain ⟨g5, e5⟩ := divN (ex := 0) (X := 1) fo fU (by rw [vo, sub_self, abs_zero]) le_rfl Up hU (by positivity) (by norm_num) (Q := 1 / U) (le_of_eq (abs_of_pos iU0))
    (by rw [zero_div, add_zero]; exact iU1.trans (by norm_num))
  have e5 : |val (d64 0x3ff0000000000000 / Uh) - 1 / U| ≤ 51 / 10 / 2 ^ 53 * (1 / U) := by
    rw [zero_div, zero_add] at e5; linarith only [e5, iU2, iU0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900)]
  -- `S`
  have as0 : 0 < a * s := mul_pos ap s0
  have as2 : a * s ≤ 2 := (mul_le_mul a1 s1 s0.le (by norm_num)).trans (by norm_num)
  have s64 : (64 : ℝ) * 2 ^ 40 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨g6, e6⟩ := mulN fa fs ha hs (le_of_eq (abs_of_pos ap)) (le_of_eq (abs_of_pos s0)) (by linarith only [as2, as0, big])
  have e6 : |val (ah * sh) - a * s| ≤ 351 / 100 / 2 ^ 53 * (a * s) + 1 / 2 ^ 1000 := by linarith only [e6, as0]
  have S0 : 0 < a * s / U := by positivity
  have S2 : a * s / U ≤ 1 := by rw [div_le_one Up]; exact S1
  have tU : 1 / U * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 960 := by
    have := mul_le_mul_of_nonneg_right iU1 t0.le; exact this.trans (by norm_num)
  obtain ⟨g7, e7⟩ := mulN g6 g5 e6 e5 (le_of_eq (abs_of_pos as0)) (le_of_eq (abs_of_pos iU0)) (by
    have := mul_le_mul_of_nonneg_left iU1 as0.le
    have q : a * s * (1 / U) = a * s / U := by ring
    linarith only [q, S2, S0, tU, big, (by norm_num : (1 : ℝ) / 2 ^ 960 ≤ 1)])
  have eq7 : a * s * (1 / U) = a * s / U := by ring
  rw [eq7] at e7
  have e7 : |val (ah * sh * (d64 0x3ff0000000000000 / Uh)) - a * s / U| ≤ 97 / 10 / 2 ^ 53 * (a * s / U) + 1 / 2 ^ 950 := by
    linarith only [e7, eq7, tU, S0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 960), (by norm_num : (1 : ℝ) / 2 ^ 960 * 8 ≤ 1 / 2 ^ 950)]
  -- `C/U`
  have R0 : 0 < C / U := by positivity
  have R2 : C / U ≤ 1 := by rw [div_le_one Up]; exact R1
  have eq8 : C * (1 / U) = C / U := by ring
  obtain ⟨g8, e8⟩ := mulN fC g5 hC e5 (le_of_eq (abs_of_pos C0)) (le_of_eq (abs_of_pos iU0)) (by linarith only [eq8, R2, R0, big])
  rw [eq8] at e8
  have e8 : |val (Ch * (d64 0x3ff0000000000000 / Uh)) - C / U| ≤ 102 / 10 / 2 ^ 53 * (C / U) + 1 / 2 ^ 950 := by
    linarith only [e8, eq8, R0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 950)]
  have t950 : (1 : ℝ) / 2 ^ 950 ≤ 1 / 2 ^ 100 := by norm_num
  have p950 : (0 : ℝ) < 1 / 2 ^ 950 := by positivity
  have SR0 : 0 < a * s / U * (C / U) := by positivity
  have SR1 : a * s / U * (C / U) ≤ a * s / U := mul_le_of_le_one_right S0.le R2
  obtain ⟨g9, e9⟩ := mulN g7 g8 e7 e8 (le_of_eq (abs_of_pos S0)) (le_of_eq (abs_of_pos R0)) (by
    refine le_trans (mul_le_mul (show _ ≤ (4 : ℝ) by linarith only [S2, S0, t950, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)])
      (show _ ≤ (4 : ℝ) by linarith only [R2, R0, t950, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)]) (by positivity) (by norm_num)) (by linarith only [big]))
  have x1 := mul_le_mul_of_nonneg_right S2 p950.le
  have x2 := mul_le_mul_of_nonneg_right R2 p950.le
  have e9 : |val (ah * sh * (d64 0x3ff0000000000000 / Uh) * (Ch * (d64 0x3ff0000000000000 / Uh))) - a * s / U * (C / U)| ≤
      21 / 2 ^ 53 * (a * s / U) + 1 / 2 ^ 945 := by
    linarith only [e9, SR1, SR0, x1, x2, p950, (by norm_num : (1 : ℝ) / 2 ^ 950 * (1 / 2 ^ 950) ≤ 1 / 2 ^ 950), (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 950),
      (by norm_num : (1 : ℝ) / 2 ^ 950 * 32 ≤ 1 / 2 ^ 945)]
  -- `τ·μ`
  have T0 := abs_nonneg (val ht)
  obtain ⟨g10, e10⟩ := mulN ft g2 (X := val ht) (ex := 0) (by rw [sub_self, abs_zero]) e2 le_rfl (B := 146 / 100000) (by rw [abs_of_nonneg m00]; exact m0) (by
    refine le_trans (mul_le_mul_of_nonneg_right (show |val ht| + 0 ≤ 1 by linarith only [ht1]) (by positivity)) (le_trans (by norm_num) big))
  have e10 : |val (ht * (hf * ia * (hf * ia))) - val ht * (f / a) ^ 2| ≤ 245 / 10000 / 2 ^ 53 * |val ht| + 1 / 2 ^ 1000 := by linarith only [e10, T0]
  -- `G`
  have Tm : |val ht * (f / a) ^ 2| ≤ 146 / 100000 * |val ht| := by
    rw [abs_mul, abs_of_nonneg m00]; have := mul_le_mul_of_nonneg_left m0 T0; linarith only [this]
  have t945 : (1 : ℝ) / 2 ^ 945 ≤ 1 / 2 ^ 100 := by norm_num
  have p945 : (0 : ℝ) < 1 / 2 ^ 945 := by positivity
  obtain ⟨g11, e11⟩ := mulN g9 g10 e9 e10 (le_of_eq (abs_of_pos SR0)) Tm (by
    refine le_trans (mul_le_mul (show _ ≤ (4 : ℝ) by linarith only [S2, SR1, S0, t945, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)])
      (show _ ≤ (4 : ℝ) by linarith only [ht1, T0, t1, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)]) (by positivity) (by norm_num)) (by linarith only [big]))
  refine ⟨g2, g4, g7, g11, e2, e4, ?_, ?_⟩
  · refine e7.trans ?_
    linarith only [S2, (by norm_num : (1 : ℝ) / 2 ^ 950 ≤ 1 / 2 ^ 60)]
  · change |val (_ * (Ch * _) * (ht * _)) - _| ≤ _
    rw [show val ht * (a * s / U) * (C / U) * (f / a) ^ 2 = a * s / U * (C / U) * (val ht * (f / a) ^ 2) by ring]
    refine e11.trans ?_
    rw [abs_mul, abs_of_pos S0]
    have y1 := mul_le_mul_of_nonneg_right SR1 T0
    have y2 := mul_le_mul_of_nonneg_right ht1 p945.le
    have y3 := mul_le_mul_of_nonneg_right S2 t0.le
    have y4 : 0 ≤ a * s / U * |val ht| := by positivity
    have y5 := mul_le_mul_of_nonneg_right SR1 t0.le
    linarith only [y1, y2, y3, y4, y5, t0, p945, (by norm_num : (1 : ℝ) / 2 ^ 945 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 945), (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 945),
      (by norm_num : (1 : ℝ) / 2 ^ 945 * 32 ≤ 1 / 2 ^ 900)]

end Mathri.Special.F64
