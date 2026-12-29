/-
The terms that the ends of `F` and `E` share, with errors by the size `ν` of `f/a` (`sumV_near`).
-/
module

public import Mathri.Special.F64.EllSumF
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {a f U s C ν : ℝ}

/-- `S·C/U`. -/
theorem SR_near {ah Uh sh Ch : Binary64} (ap : 0 < a) (a1 : a ≤ 1) (fa : Fin64 ah) (ha : |val ah - a| ≤ 5 / 4 / 2 ^ 53 * a)
    (fU : Fin64 Uh) (hU : |val Uh - U| ≤ 4 / 2 ^ 53 * U) (fs : Fin64 sh) (hs : |val sh - s| ≤ 5 / 4 / 2 ^ 53 * s)
    (fC : Fin64 Ch) (hC : |val Ch - C| ≤ 4 / 2 ^ 53 * C) (U0 : 1 / 2 ^ 40 ≤ U) (U2 : U ≤ 2) (s0 : 0 < s) (s1 : s ≤ 2) (C0 : 0 < C) (S1 : a * s ≤ U) (R1 : C ≤ U) :
    Fin64 (ah * sh * (d64 0x3ff0000000000000 / Uh) * (Ch * (d64 0x3ff0000000000000 / Uh))) ∧
    |val (ah * sh * (d64 0x3ff0000000000000 / Uh) * (Ch * (d64 0x3ff0000000000000 / Uh))) - a * s / U * (C / U)| ≤
      21 / 2 ^ 53 * (a * s / U) + 1 / 2 ^ 945 := by
  have Up : 0 < U := lt_of_lt_of_le (by positivity) U0
  have big : (4096 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  obtain ⟨fo, vo⟩ := dq_one_ok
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
  exact ⟨g9, e9⟩

/-- The error of `μ`. -/
noncomputable def eMu (ν : ℝ) : ℝ := (81 / 10 * ν ^ 2 + 27 / 100 * ν) / 2 ^ 53 + 1 / 2 ^ 100

/-- **The shared terms.** -/
theorem sumV_near (b : Bool) {ia hf ah Uh sh Ch ht : Binary64} (a0 : 1 / 32 ≤ a) (a1 : a ≤ 1) (fi : Fin64 ia) (hi : |val ia - 1 / a| ≤ 5 / 2 / 2 ^ 53 * (1 / a))
    (ff : Fin64 hf) (hF : |val hf - f| ≤ 13 / 100 / 2 ^ 53 * a) (f0 : 0 ≤ f) (ν1 : ν ≤ 381 / 10000) (f1 : f ≤ ν * a)
    (fa : Fin64 ah) (ha : |val ah - a| ≤ 5 / 4 / 2 ^ 53 * a) (fU : Fin64 Uh) (hU : |val Uh - U| ≤ 4 / 2 ^ 53 * U) (fs : Fin64 sh) (hs : |val sh - s| ≤ 5 / 4 / 2 ^ 53 * s)
    (fC : Fin64 Ch) (hC : |val Ch - C| ≤ 4 / 2 ^ 53 * C) (U0 : 1 / 2 ^ 40 ≤ U) (U2 : U ≤ 2) (s0 : 0 < s) (s1 : s ≤ 2) (C0 : 0 < C) (S1 : a * s ≤ U) (R1 : C ≤ U)
    (ft : Fin64 ht) (ht1 : |val ht| ≤ 1) :
    |val (sumV b ia hf ah Uh sh Ch ht).mu - (f / a) ^ 2| ≤ eMu ν ∧
      |val (sumV b ia hf ah Uh sh Ch ht).G - val ht * (a * s / U) * (C / U) * (f / a) ^ 2| ≤ (eMu ν + 24 * ν ^ 2 / 2 ^ 53 + 1 / 2 ^ 100) * |val ht * (a * s / U)| + 9 / 2 ^ 900 := by
  have ap : 0 < a := by linarith only [a0]
  have Up : 0 < U := lt_of_lt_of_le (by positivity) U0
  have big : (4096 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  have V0 : 0 < 1 / a := by positivity
  have aV : a * (1 / a) = 1 := by field_simp
  have ν0 : 0 ≤ ν := nonneg_of_mul_nonneg_left (f0.trans f1) ap
  obtain ⟨v0, v1⟩ : 0 ≤ f / a ∧ f / a ≤ ν := ⟨by positivity, by rw [div_le_iff₀ ap]; exact f1⟩
  have m0 : (f / a) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ v0 v1 2
  have νq : 0 ≤ ν ^ 2 := sq_nonneg _
  have νn : ν ^ 2 ≤ 381 / 10000 * ν := by rw [sq]; exact mul_le_mul_of_nonneg_right ν1 ν0
  obtain ⟨g1, e1⟩ := mulN ff fi hF hi (A := ν * a) (B := 1 / a) (by rw [abs_of_nonneg f0]; exact f1) (le_of_eq (abs_of_pos V0)) (by
    rw [show (ν * a + 13 / 100 / 2 ^ 53 * a) * (1 / a + 5 / 2 / 2 ^ 53 * (1 / a)) = (ν + 13 / 100 / 2 ^ 53) * (1 + 5 / 2 / 2 ^ 53) * (a * (1 / a)) by ring, aV]
    linarith only [ν1, big])
  have e1 : |val (hf * ia) - f / a| ≤ (351 / 100 * ν + 1301 / 10000) / 2 ^ 53 := by
    rw [show f * (1 / a) = f / a by ring,
      show ν * a * (5 / 2 / 2 ^ 53 * (1 / a)) + 1 / a * (13 / 100 / 2 ^ 53 * a) + 13 / 100 / 2 ^ 53 * a * (5 / 2 / 2 ^ 53 * (1 / a)) +
        1 / 2 ^ 53 * ((ν * a + 13 / 100 / 2 ^ 53 * a) * (1 / a + 5 / 2 / 2 ^ 53 * (1 / a))) + 1 / 2 ^ 1000 =
        (ν * (5 / 2 / 2 ^ 53) + 13 / 100 / 2 ^ 53 + 13 / 100 / 2 ^ 53 * (5 / 2 / 2 ^ 53) + 1 / 2 ^ 53 * ((ν + 13 / 100 / 2 ^ 53) * (1 + 5 / 2 / 2 ^ 53))) * (a * (1 / a)) + 1 / 2 ^ 1000 by ring, aV] at e1
    linarith only [e1, ν0, t1]
  obtain ⟨e, he⟩ : ∃ e, e = (351 / 100 * ν + 1301 / 10000) / 2 ^ 53 := ⟨_, rfl⟩
  rw [← he] at e1
  have e0 : 0 ≤ e := (abs_nonneg _).trans e1
  have es : e ≤ 1 / 2 ^ 53 / 3 := by rw [he]; linarith only [ν1]
  obtain ⟨g2, e2⟩ := mulN g1 g1 e1 e1 (A := ν) (B := ν) (by rw [abs_of_nonneg v0]; exact v1) (by rw [abs_of_nonneg v0]; exact v1)
    ((mul_le_mul (show ν + e ≤ 1 by linarith only [ν1, es]) (show ν + e ≤ 1 by linarith only [ν1, es]) (by linarith only [ν0, e0]) (by norm_num)).trans (by linarith only [big]))
  rw [← sq] at e2
  have e2 : |val (hf * ia * (hf * ia)) - (f / a) ^ 2| ≤ eMu ν := by
    have h1 : ν * e = (351 / 100 * ν ^ 2 + 1301 / 10000 * ν) / 2 ^ 53 := by rw [he]; ring
    have h2 := mul_le_mul_of_nonneg_left es e0
    unfold eMu
    linarith only [e2, h1, h2, es, ν0, νq, e0, t1]
  have E0 : 0 ≤ eMu ν := (abs_nonneg _).trans e2
  have E1 : eMu ν ≤ 1 / 2 ^ 53 := by unfold eMu; linarith only [νn, ν1, ν0]
  obtain ⟨g9, e9⟩ := SR_near ap a1 fa ha fU hU fs hs fC hC U0 U2 s0 s1 C0 S1 R1
  have S0 : 0 < a * s / U := by positivity
  have S2 : a * s / U ≤ 1 := by rw [div_le_one Up]; exact S1
  have R0 : 0 < C / U := by positivity
  have R2 : C / U ≤ 1 := by rw [div_le_one Up]; exact R1
  have SR0 : 0 < a * s / U * (C / U) := by positivity
  have SR1 : a * s / U * (C / U) ≤ a * s / U := mul_le_of_le_one_right S0.le R2
  have T0 := abs_nonneg (val ht)
  have m00 : 0 ≤ (f / a) ^ 2 := sq_nonneg _
  have νT := mul_nonneg νq T0
  have ET := mul_nonneg E0 T0
  have E1T := mul_le_mul_of_nonneg_right E1 T0
  obtain ⟨g10, e10⟩ := mulN ft g2 (X := val ht) (ex := 0) (by rw [sub_self, abs_zero]) e2 le_rfl (B := ν ^ 2) (by rw [abs_of_nonneg m00]; exact m0) (by
    refine (mul_le_mul (show |val ht| + 0 ≤ 1 by linarith only [ht1]) (show ν ^ 2 + eMu ν ≤ 1 by linarith only [E1, νn, ν1]) (by positivity) (by norm_num)).trans (by linarith only [big]))
  have e10 : |val (ht * (hf * ia * (hf * ia))) - val ht * (f / a) ^ 2| ≤ (eMu ν + 101 / 100 * ν ^ 2 / 2 ^ 53) * |val ht| + 1 / 2 ^ 106 * |val ht| + 1 / 2 ^ 1000 := by linarith only [e10, T0, νT, ET, E1T]
  have Tm : |val ht * (f / a) ^ 2| ≤ ν ^ 2 * |val ht| := by
    rw [abs_mul, abs_of_nonneg m00]; have := mul_le_mul_of_nonneg_left m0 T0; linarith only [this]
  have t945 : (1 : ℝ) / 2 ^ 945 ≤ 1 / 2 ^ 100 := by norm_num
  have p945 : (0 : ℝ) < 1 / 2 ^ 945 := by positivity
  refine ⟨e2, ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = |val ht| := ⟨_, rfl⟩
  rw [← hH] at T0 νT ET E1T e10 Tm ht1
  obtain ⟨g11, e11⟩ := mulN g9 g10 e9 e10 (le_of_eq (abs_of_pos SR0)) Tm (by
    refine le_trans (mul_le_mul (show _ ≤ (4 : ℝ) by linarith only [S2, SR1, S0, t945, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)])
      (show _ ≤ (4 : ℝ) by linarith only [ht1, T0, t1, νT, ET, E1T, (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1), mul_le_mul_of_nonneg_right (show ν ^ 2 ≤ 1 by linarith only [νn, ν1]) T0]) (by positivity) (by norm_num)) (by linarith only [big]))
  change |val (_ * (Ch * _) * (ht * _)) - _| ≤ _
  rw [show val ht * (a * s / U) * (C / U) * (f / a) ^ 2 = a * s / U * (C / U) * (val ht * (f / a) ^ 2) by ring]
  refine e11.trans ?_
  rw [abs_mul, abs_of_pos S0, ← hH]
  -- the error of `τμ`
  obtain ⟨y, hy⟩ : ∃ y, y = (eMu ν + 101 / 100 * ν ^ 2 / 2 ^ 53) * H + 1 / 2 ^ 106 * H + 1 / 2 ^ 1000 := ⟨_, rfl⟩
  rw [← hy]
  obtain ⟨S, hS⟩ : ∃ S, S = a * s / U := ⟨_, rfl⟩
  rw [← hS] at S0 S2 SR0 SR1 ⊢
  generalize S * (C / U) = P at *
  have ν2 : ν ^ 2 * H ≤ 2 / 1000 * H := mul_le_mul_of_nonneg_right (by linarith only [νn, ν1]) T0
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 11 / 10 / 2 ^ 53 * H + 1 / 2 ^ 1000 := by rw [hy]; linarith only [E1T, ν2, T0]
  have HS : 0 ≤ H * S := mul_nonneg T0 S0.le
  have c1 := mul_le_mul_of_nonneg_right SR1 y0
  have c2 := mul_le_mul_of_nonneg_left y1 S0.le
  have c3 := mul_le_mul_of_nonneg_right SR1 νT
  have c4 := mul_le_mul_of_nonneg_right S2 t0.le
  have c5 := mul_le_mul_of_nonneg_left y1 p945.le
  have c6 := mul_le_mul_of_nonneg_left (show ν ^ 2 * H ≤ 1 by linarith only [ν2, ht1]) p945.le
  have c7 : S * y = eMu ν * (H * S) + 101 / 100 * (ν ^ 2 * H * S) / 2 ^ 53 + 1 / 2 ^ 106 * (H * S) + S * (1 / 2 ^ 1000) := by rw [hy]; ring
  have c8 := mul_le_mul_of_nonneg_right ν2 S0.le
  have c9 : 0 ≤ ν ^ 2 * H * S := mul_nonneg νT S0.le
  have d1 := mul_le_mul_of_nonneg_left ht1 p945.le
  have z1 : (1 : ℝ) / 2 ^ 945 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 945 := by norm_num
  have z2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 945 := by norm_num
  have z3 : (1 : ℝ) / 2 ^ 945 * 32 ≤ 1 / 2 ^ 900 := by norm_num
  have c10 : (P + (21 / 2 ^ 53 * S + 1 / 2 ^ 945)) * (ν ^ 2 * H + y) ≤ (1 + 21 / 2 ^ 53) * (ν ^ 2 * H * S) + (1 + 21 / 2 ^ 53) * (S * y) + 1 / 2 ^ 945 * (ν ^ 2 * H) + 1 / 2 ^ 945 * y := by
    linarith only [c1, c3]
  linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, d1, z1, z2, z3, HS, p945]

end Mathri.Special.F64
