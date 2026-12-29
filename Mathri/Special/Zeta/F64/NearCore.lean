/-
The sum of `Mathri.Special.Zeta.F64.Near` from the errors of its eight powers (`core`): the sum of terms, the part that
is not a term, and the last rounding.
-/
module

public import Mathri.Special.Zeta.F64.Terms
public import Mathri.Special.Zeta.Bounds
import Mathri.Special.Zeta.F64.Bnd
import Mathri.Special.F64.BackAbs

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The running sum over all direct terms. -/
theorem run6 {B : ℝ} {P0 P1 P2 P3 P4 P5 P6 : Binary64 × Binary64 × Binary64} {Y0 Y1 Y2 Y3 Y4 Y5 Y6 : ℝ}
    (h0 : Trm Y0 P0.1 P0.2.1) (h1 : Trm Y1 P1.1 P1.2.1) (h2 : Trm Y2 P2.1 P2.2.1) (h3 : Trm Y3 P3.1 P3.2.1)
    (h4 : Trm Y4 P4.1 P4.2.1) (h5 : Trm Y5 P5.1 P5.2.1) (h6 : Trm Y6 P6.1 P6.2.1)
    (l1 : val P1.1 ≤ val P0.1) (l2 : val P2.1 ≤ val P0.1) (l3 : val P3.1 ≤ val P0.1) (l4 : val P4.1 ≤ val P0.1)
    (l5 : val P5.1 ≤ val P0.1) (l6 : val P6.1 ≤ val P0.1)
    (hB : val P0.1 + val P1.1 + val P2.1 + val P3.1 + val P4.1 + val P5.1 + val P6.1 ≤ B) (B1 : B ≤ 2 ^ 899) :
    let r1 := addF P0.1 P0.2.1 P1
    let r2 := addF r1.1 r1.2 P2
    let r3 := addF r2.1 r2.2 P3
    let r4 := addF r3.1 r3.2 P4
    let r5 := addF r4.1 r4.2 P5
    let r6 := addF r5.1 r5.2 P6
    Run (val P0.1) (val P0.1 + val P1.1 + val P2.1 + val P3.1 + val P4.1 + val P5.1 + val P6.1)
      (val P0.2.1 + val P1.2.1 + val P2.2.1 + val P3.2.1 + val P4.2.1 + val P5.2.1 + val P6.2.1) B 6 r6.1 r6.2 := by
  have t0 := h0.T0
  have t1 := h1.T0
  have t2 := h2.T0
  have t3 := h3.T0
  have t4 := h4.T0
  have t5 := h5.T0
  have t6 := h6.T0
  have R1 := (Run.start h0.fT h0.fW t0 h0.aW B).step (th := P1.2.2) (by norm_num) t0 h1.fT h1.fW t1 h1.aW l1
    (by linarith only [hB, t2, t3, t4, t5, t6]) B1
  have R2 := R1.step (th := P2.2.2) (by norm_num) t0 h2.fT h2.fW t2 h2.aW l2 (by linarith only [hB, t3, t4, t5, t6]) B1
  have R3 := R2.step (th := P3.2.2) (by norm_num) t0 h3.fT h3.fW t3 h3.aW l3 (by linarith only [hB, t4, t5, t6]) B1
  have R4 := R3.step (th := P4.2.2) (by norm_num) t0 h4.fT h4.fW t4 h4.aW l4 (by linarith only [hB, t5, t6]) B1
  have R5 := R4.step (th := P5.2.2) (by norm_num) t0 h5.fT h5.fW t5 h5.aW l5 (by linarith only [hB, t6]) B1
  exact R5.step (th := P6.2.2) (by norm_num) t0 h6.fT h6.fW t6 h6.aW l6 hB B1

/-- The errors together. -/
private theorem asm {τ ω T W A C Kc a Y0 Y7 σ Sd Ss SL z δ : ℝ} (hY0 : 0 ≤ Y0) (h0 : Y0 ≤ σ) (hτ : 0 ≤ τ)
    (Ta : T * a ≤ 1002 / 1000 * (5257 / 100000 / 12 * Y0))
    (Tr : T * (Kc - a) ≤ 1002 / 1000 * (9 / 100000 * Y0))
    (hM : τ + T * A ≤ 1007 / 1000 * σ)
    (h1 : |SL - (τ + ω)| ≤ 6 * (33 / 10000 / 2 ^ 53 * (τ + T * A) + 1 / 2 ^ 990))
    (h2 : |z - (SL + (T + W) * C)| ≤ 1 / 2 ^ 53 * (121 / 10000 * (τ + T * A) + 52 / 10 * (T * Kc)) +
      1002 / 1000 * (T * (1 / 2 ^ 95 * A + 1 / 2 ^ 53 * (763 / 100 * a + 20 * (Kc - a) + 203 / 100 * Kc))) + 1 / 2 ^ 989)
    (h3 : |Sd - (τ + ω)| ≤ τ * (1 / 2 ^ 55 - 1 / 2 ^ 62) + 7 * (2 : ℝ) ^ (-879 : ℤ))
    (h4 : |Sd - Ss| ≤ 101 / 100 / 2 ^ 59 * Y0) (h5 : |σ - (Ss + Y7 * C)| ≤ 1 / 2 ^ 57 * Y0)
    (h6 : |Y7 * C - (T + W) * C| ≤ T * (A + Kc) * (1 / 2 ^ 55 - 1 / 2 ^ 62) + δ)
    (hδ : δ ≤ 1 / 2 ^ 62 * Y0 + (2 : ℝ) ^ (-833 : ℤ)) :
    |z - σ| ≤ 29 / 2 ^ 59 * σ + (2 : ℝ) ^ (-825 : ℤ) := by
  have t1 := abs_add_le (z - (SL + (T + W) * C)) (SL - (τ + ω))
  have t2 := abs_sub (z - (SL + (T + W) * C) + (SL - (τ + ω))) (Sd - (τ + ω))
  have t3 := abs_add_le (z - (SL + (T + W) * C) + (SL - (τ + ω)) - (Sd - (τ + ω))) (Sd - Ss)
  have t4 := abs_sub (z - (SL + (T + W) * C) + (SL - (τ + ω)) - (Sd - (τ + ω)) + (Sd - Ss)) (Y7 * C - (T + W) * C)
  have t5 := abs_sub (z - (SL + (T + W) * C) + (SL - (τ + ω)) - (Sd - (τ + ω)) + (Sd - Ss) - (Y7 * C - (T + W) * C))
    (σ - (Ss + Y7 * C))
  rw [show z - (SL + (T + W) * C) + (SL - (τ + ω)) - (Sd - (τ + ω)) + (Sd - Ss) - (Y7 * C - (T + W) * C) -
    (σ - (Ss + Y7 * C)) = z - σ by ring] at t5
  have n0 : (1 : ℝ) / 2 ^ 989 = 1 / 2 ^ 990 * 2 := by norm_num
  have n1 : (1 : ℝ) / 2 ^ 990 * 8 ≤ 2 ^ (-833 : ℤ) := by norm_num
  have n2 : (7 : ℝ) * 2 ^ (-879 : ℤ) ≤ 2 ^ (-833 : ℤ) := by norm_num
  have n3 : (3 : ℝ) * 2 ^ (-833 : ℤ) ≤ 2 ^ (-825 : ℤ) := by norm_num
  have m1 : |z - σ| ≤ 1 / 2 ^ 53 * (121 / 10000 * (τ + T * A) + 52 / 10 * (T * Kc)) +
      1002 / 1000 * (1 / 2 ^ 95 * (T * A) + 1 / 2 ^ 53 * (763 / 100 * (T * a) + 20 * (T * (Kc - a)) + 203 / 100 * (T * Kc))) +
      198 / 10000 / 2 ^ 53 * (τ + T * A) + (τ + T * A) * (1 / 2 ^ 55 - 1 / 2 ^ 62) + T * Kc * (1 / 2 ^ 55 - 1 / 2 ^ 62) +
      101 / 100 / 2 ^ 59 * Y0 + 1 / 2 ^ 57 * Y0 + 1 / 2 ^ 62 * Y0 + 3 * (2 : ℝ) ^ (-833 : ℤ) := by
    linarith only [t1, t2, t3, t4, t5, h1, h2, h3, h4, h5, h6, hδ, n0, n1, n2]
  clear t1 t2 t3 t4 t5 h1 h2 h3 h4 h5 h6 hδ n0 n1 n2
  linarith only [m1, n3, hM, Ta, Tr, hY0, h0, hτ]

/-- A last power that is dropped is small enough for it. -/
theorem drop {s q : ℝ} {K : ℤ} (hK : (1 : ℝ) ≤ 2 ^ K) (s0 : 1 < s) (q0 : 0 < q) (q1 : q ≤ 2 ^ 13)
    (h : 2 ^ K * (q + 7) ^ (-s) ≤ (2 : ℝ) ^ (-879 : ℤ)) :
    2 ^ K * (q + 7) ^ (-s) * ((q + 7) / (s - 1) + 1 / 2 + s / (q + 7) * em (s / (q + 7)) (1 / (q + 7)) bM 1) ≤
      1 / 2 ^ 62 * (2 ^ K * q ^ (-s)) + (2 : ℝ) ^ (-833 : ℤ) := by
  have x0 : 0 < q + 7 := by linarith only [q0]
  have sp : 0 < s := by linarith only [s0]
  have px := Real.rpow_pos_of_pos x0 (-s)
  have pq := Real.rpow_pos_of_pos q0 (-s)
  have s60 : 62 ≤ s := by
    have a : (2 : ℝ) ^ (-(14 * s)) ≤ 2 ^ (-879 : ℝ) := by
      have b : ((2 : ℝ) ^ (14 : ℝ)) ^ (-s) ≤ (q + 7) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos x0 (by norm_num; linarith only [q1]) (by linarith only [sp])
      rw [← Real.rpow_mul (by norm_num), show (14 : ℝ) * -s = -(14 * s) by ring] at b
      have c := mul_le_mul_of_nonneg_right hK px.le
      have d : (2 : ℝ) ^ (-879 : ℤ) = 2 ^ (-879 : ℝ) := by rw [← Real.rpow_intCast]; norm_num
      rw [← d]; linarith only [b, c, h]
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 a
    linarith only [this]
  have a1 : (q + 7) / (s - 1) + 1 / 2 ≤ 2 ^ 9 := by
    have : (q + 7) / (s - 1) ≤ 2 ^ 8 := by rw [div_le_iff₀ (by linarith only [s0])]; linarith only [s60, q1]
    linarith only [this]
  have a0 : 0 ≤ (q + 7) / (s - 1) + 1 / 2 := by
    have := div_nonneg x0.le (by linarith only [s0] : 0 ≤ s - 1); linarith only [this]
  have m1 := mul_le_mul h a1 a0 (two_zpow_pos _).le
  have hv : 1 / (q + 7) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith only [q0])
  have ha : 0 < s / (q + 7) := div_pos sp x0
  have n1 : (2 : ℝ) ^ (-879 : ℤ) * 2 ^ 9 + 2 ^ (-879 : ℤ) * 2 ^ 45 ≤ 2 ^ (-833 : ℤ) := by norm_num
  have kq : 0 ≤ 1 / 2 ^ 62 * (2 ^ K * q ^ (-s)) := by positivity
  rcases le_total (s / (q + 7)) 12 with g | g
  · have c := corr_small ha (one_div_pos.2 x0) g hv
    have m2 := mul_le_mul_of_nonneg_left c (show 0 ≤ (2 : ℝ) ^ K * (q + 7) ^ (-s) by positivity)
    have m3 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 45 by positivity)
    rw [mul_add]
    generalize (2 : ℝ) ^ K * (q + 7) ^ (-s) * ((q + 7) / (s - 1) + 1 / 2) = u1 at *
    generalize (2 : ℝ) ^ K * (q + 7) ^ (-s) * (s / (q + 7) * em (s / (q + 7)) (1 / (q + 7)) bM 1) = u2 at *
    generalize (2 : ℝ) ^ K * (q + 7) ^ (-s) * 2 ^ 45 = u3 at *
    generalize (2 : ℝ) ^ (-879 : ℤ) * 2 ^ 9 = v1 at *
    generalize (2 : ℝ) ^ (-879 : ℤ) * 2 ^ 45 = v2 at *
    generalize 1 / 2 ^ 62 * ((2 : ℝ) ^ K * q ^ (-s)) = v3 at *
    generalize (2 : ℝ) ^ (-833 : ℤ) = v4 at *
    linarith only [m1, m2, m3, n1, kq]
  · have c := mul_le_mul_of_nonneg_left (corr_large sp q0 g) (two_zpow_pos K).le
    have n2 : (0 : ℝ) ≤ 2 ^ (-879 : ℤ) * 2 ^ 45 := by positivity
    linarith only [m1, c, n1, n2]

/-- The sum is no large number. -/
theorem hz_big {s q : ℝ} {K : ℤ} (hK : K = 0 ∨ K = 256) (s0 : 1 + 1 / 2 ^ 52 ≤ s) (q0 : 0 < q)
    (h : (2 : ℝ) ^ K * q ^ (-s) ≤ 2 ^ 896) : 2 ^ K * hz s q ≤ 2 ^ 897 := by
  have e : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  have s1 : 1 < s := by linarith only [s0, e]
  have x1 : 1 ≤ q + 1 := by linarith only [q0]
  have a := hz_le s1 (show 0 < q + 1 by linarith only [q0])
  have b1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith only [s1] : -s ≤ 0)
  have b2 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith only [s1] : 1 - s ≤ 0)
  have b3 : (q + 1) ^ (1 - s) / (s - 1) ≤ 2 ^ 52 := by
    rw [div_le_iff₀ (by linarith only [s1])]; linarith only [b2, s0]
  have k : (2 : ℝ) ^ K ≤ 2 ^ 256 := by rcases hK with k | k <;> rw [k] <;> norm_num
  have m := mul_le_mul k (show hz s (q + 1) ≤ 2 ^ 53 by norm_num at b3 ⊢; linarith only [a, b1, b3])
    (hz_pos s1 (by linarith only [q0])).le (by positivity)
  rw [hz_split s1 q0, mul_add]
  have n : (2 : ℝ) ^ 256 * 2 ^ 53 + 2 ^ 896 ≤ 2 ^ 897 := by norm_num
  linarith only [m, n, h]

/-- The formula, scaled. -/
theorem formula {s q : ℝ} (s1 : 1 < s) (q0 : 0 < q) : hz s q = q ^ (-s) + (q + 1) ^ (-s) + (q + 2) ^ (-s) +
    (q + 3) ^ (-s) + (q + 4) ^ (-s) + (q + 5) ^ (-s) + (q + 6) ^ (-s) + hz s (q + 7) := by
  have h := FloatLib.Numerics.zeta_eq_sum_add s1 q0 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
  rw [show (1 : ℝ) + q = q + 1 by ring, show (2 : ℝ) + q = q + 2 by ring, show (3 : ℝ) + q = q + 3 by ring,
    show (4 : ℝ) + q = q + 4 by ring, show (5 : ℝ) + q = q + 5 by ring, show (6 : ℝ) + q = q + 6 by ring] at h
  exact h

/-- The sum in numbers, everything scaled by `2^K`. -/
theorem core (b : Bool) {P0 P1 P2 P3 P4 P5 P6 P7 : Binary64 × Binary64 × Binary64} {H : Binary64 × Binary64}
    {Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y1' A R Kc a H7 σ : ℝ}
    (t0 : Trm Y0 P0.1 P0.2.1) (t1 : Trm Y1 P1.1 P1.2.1) (t2 : Trm Y2 P2.1 P2.2.1) (t3 : Trm Y3 P3.1 P3.2.1)
    (t4 : Trm Y4 P4.1 P4.2.1) (t5 : Trm Y5 P5.1 P5.2.1) (t6 : Trm Y6 P6.1 P6.2.1) (t7 : Trm Y7 P7.1 P7.2.1)
    (m1 : val P1.1 ≤ val P0.1) (m2 : val P2.1 ≤ val P0.1) (m3 : val P3.1 ≤ val P0.1) (m4 : val P4.1 ≤ val P0.1)
    (m5 : val P5.1 ≤ val P0.1) (m6 : val P6.1 ≤ val P0.1) (n0 : val P0.1 = 0 → val P7.1 = 0)
    (E1 : |Y1 - Y1'| ≤ 101 / 100 / 2 ^ 59 * Y0) (fo : σ = Y0 + Y1' + Y2 + Y3 + Y4 + Y5 + Y6 + H7) (h7 : 0 ≤ H7) (y1 : 0 ≤ Y1')
    (em : |H7 - Y7 * (A + R)| ≤ 1 / 2 ^ 57 * Y0) (c1 : Y7 * a ≤ 5257 / 100000 * Y0) (c2 : Y7 * (Kc - a / 12) ≤ 9 / 100000 * Y0)
    (c3 : Y7 * Kc ≤ 447 / 100000 * Y0)
    (dr : Y7 ≤ (2 : ℝ) ^ (-879 : ℤ) → Y7 * (A + Kc) ≤ 1 / 2 ^ 62 * Y0 + (2 : ℝ) ^ (-833 : ℤ)) (hb : σ ≤ 2 ^ 897)
    (fh : Fin64 H.1) (fhl : Fin64 H.2) (eh : |val H.1 - A| ≤ 7 / 2 ^ 53 * A) (bl : |val H.2| ≤ 102 / 100 * Kc + 8 / 2 ^ 53 * A)
    (A0 : 1 / 2 ≤ A) (A1 : A ≤ 2 ^ 64 + 1) (a0 : 0 < a) (ak : a / 12 ≤ Kc) (K2 : Kc ≤ 2 ^ 200) (cK : |R| ≤ Kc)
    (eC : |val H.1 + val H.2 - (A + R)| ≤ 1 / 2 ^ 95 * A + 1 / 2 ^ 53 * (763 / 100 * (a / 12) + 20 * (Kc - a / 12) + 203 / 100 * Kc)) :
    let r1 := addF P0.1 P0.2.1 P1
    let r2 := addF r1.1 r1.2 P2
    let r3 := addF r2.1 r2.2 P3
    let r4 := addF r3.1 r3.2 P4
    let r5 := addF r4.1 r4.2 P5
    let r6 := addF r5.1 r5.2 P6
    let p := P7.1 * H.1
    let T := t2s r6.1 p
    let r := T.1 + (T.2 + (r6.2 + (ma b P7.1 H.2 (pdTP (!b) P7.1 H.1 p) + P7.2.1 * (H.1 + H.2))))
    Fin64 r ∧ |val r| ≤ 2 ^ (1000 : ℤ) ∧ ∃ z, val r = Model.roundAt fmt z ∧
      |z - σ| ≤ 29 / 2 ^ 59 * σ + (2 : ℝ) ^ (-825 : ℤ) := by
  intro r1 r2 r3 r4 r5 r6
  have Y00 := t0.Y0
  have Y70 := t7.Y0
  have p2 := t2.Y0
  have p3 := t3.Y0
  have p4 := t4.Y0
  have p5 := t5.Y0
  have p6 := t6.Y0
  have T7 := t7.T0
  have T0 := t0.T0
  have K0 : 0 < Kc := by linarith only [a0, ak]
  have hY : Y0 ≤ σ := by rw [fo]; linarith only [h7, y1, p2, p3, p4, p5, p6]
  have TA := mul_nonneg T7 (show 0 ≤ A by linarith only [A0])
  obtain ⟨R1, R2⟩ := abs_le.1 cK
  have YR := mul_le_mul_of_nonneg_left (show -R ≤ Kc by linarith only [R1]) Y70.le
  have l7 := t7.le
  have ta := mul_le_mul_of_nonneg_right l7 (show 0 ≤ A by linarith only [A0])
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = val P0.1 + val P1.1 + val P2.1 + val P3.1 + val P4.1 + val P5.1 + val P6.1 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = val P0.2.1 + val P1.2.1 + val P2.2.1 + val P3.2.1 + val P4.2.1 + val P5.2.1 + val P6.2.1 := ⟨_, rfl⟩
  have τ0 : val P0.1 ≤ τ := by rw [hτ]; linarith only [t1.T0, t2.T0, t3.T0, t4.T0, t5.T0, t6.T0]
  have E1' := (abs_le.1 E1).2
  have em' := (abs_le.1 em).1
  have hM : τ + val P7.1 * A ≤ 1007 / 1000 * σ := by
    have : τ ≤ 1002 / 1000 * (Y0 + Y1 + Y2 + Y3 + Y4 + Y5 + Y6) := by
      rw [hτ]; linarith only [t0.le, t1.le, t2.le, t3.le, t4.le, t5.le, t6.le]
    linarith only [this, ta, YR, c3, fo, E1', em', hY, Y00]
  have M1 : τ + val P7.1 * A ≤ 2 ^ 897 * (1007 / 1000) := by linarith only [hM, hb]
  have n898 : (2 : ℝ) ^ 897 * (1008 / 1000) + 1 ≤ 2 ^ 898 := by norm_num
  have n899 : (2 : ℝ) ^ 898 ≤ 2 ^ 899 := by norm_num
  have hR := run6 (B := τ + val P7.1 * A) t0 t1 t2 t3 t4 t5 t6 m1 m2 m3 m4 m5 m6
    (by rw [← hτ]; linarith only [TA]) (by linarith only [M1, n898, n899])
  rw [← hτ, ← hω] at hR
  change Run _ τ ω _ 6 r6.1 r6.2 at hR
  clear_value r6
  obtain ⟨fS, fL, S0, -, aω, hS, err⟩ := hR
  push_cast at hS err
  have tk := mul_le_mul_of_nonneg_right l7 K0.le
  have TK : val P7.1 * Kc ≤ 1002 / 1000 * (447 / 100000 * Y0) := by linarith only [tk, c3]
  have Ta : val P7.1 * (a / 12) ≤ 1002 / 1000 * (5257 / 100000 / 12 * Y0) := by
    have := mul_le_mul_of_nonneg_right l7 a0.le; linarith only [this, c1]
  have Tr : val P7.1 * (Kc - a / 12) ≤ 1002 / 1000 * (9 / 100000 * Y0) := by
    have := mul_le_mul_of_nonneg_right l7 (sub_nonneg.2 ak); linarith only [this, c2]
  have e3 : (1 : ℝ) / 2 ^ 990 = 1 / 2 ^ 1000 * 1024 := by norm_num
  have e4 : (1 : ℝ) / 2 ^ 985 = 1 / 2 ^ 1000 * 32768 := by norm_num
  have e0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have e1 : (1 : ℝ) / 2 ^ 1000 * 1024 ≤ 1 := by norm_num
  have M0 : 0 ≤ τ + val P7.1 * A := by linarith only [TA, T0, τ0]
  have S1 := (abs_le.1 hS).2
  have tail := tail_core b (M := (1 + 1 / 2 ^ 40) * (τ + val P7.1 * A) + 1 / 2 ^ 990) (A := A) (K := Kc) (C := A + R)
    fS fL t7.fT t7.fW fh fhl (T0.trans S0)
    (t7.cs.imp And.left And.left) t7.aW eh bl A0 A1 K0.le K2 eC (by rw [e3]; linarith only [S1, M0, e0]) (by
      have a := abs_add_le (val r6.1 + val r6.2 - (τ + ω)) (ω - (val r6.1 - τ))
      rw [show val r6.1 + val r6.2 - (τ + ω) + (ω - (val r6.1 - τ)) = val r6.2 by ring] at a
      have b := abs_sub ω (val r6.1 - τ)
      rw [e3] at err
      rw [e3, e4]
      linarith only [a, b, err, hS, aω, M0, e0, TA]) (by
      by_cases c : val P7.1 = 0
      · rw [c, zero_mul]; rw [c] at M0; rw [e3]; linarith only [M0, e0]
      · have := t0.ge fun h => c (n0 h)
        rw [e3]; linarith only [TK, this, τ0, TA, e0, T0]) (by
      rw [e3]; linarith only [M1, n898, e1, M0])
  obtain ⟨f, g, z, vz, hz⟩ := tail
  refine ⟨f, g, z, vz, ?_⟩
  clear f g vz eh bl hS S1 aω fh fhl
  refine asm (τ := τ) (ω := ω) (SL := val r6.1 + val r6.2) (T := val P7.1) (W := val P7.2.1) (A := A) (C := A + R) (Kc := Kc) (a := a / 12) (Y0 := Y0) (Y7 := Y7)
    (Sd := Y0 + Y1 + Y2 + Y3 + Y4 + Y5 + Y6) (Ss := Y0 + Y1' + Y2 + Y3 + Y4 + Y5 + Y6) (δ := 1 / 2 ^ 62 * Y0 + (2 : ℝ) ^ (-833 : ℤ))
    Y00.le hY (T0.trans τ0) Ta Tr hM (by linarith only [err]) (hz.trans ?_) ?_ ?_ ?_ ?_ le_rfl
  · have : (1 : ℝ) / 2 ^ 989 = 1 / 2 ^ 1000 * 2048 := by norm_num
    rw [this, e3]; linarith only [M0, e0]
  · have d0 := t0.err
    have d1 := t1.err
    have d2 := t2.err
    have d3 := t3.err
    have d4 := t4.err
    have d5 := t5.err
    have d6 := t6.err
    rw [hτ, hω]
    rw [abs_le] at *
    constructor <;> linarith only [d0, d1, d2, d3, d4, d5, d6]
  · rw [show Y0 + Y1 + Y2 + Y3 + Y4 + Y5 + Y6 - (Y0 + Y1' + Y2 + Y3 + Y4 + Y5 + Y6) = Y1 - Y1' by ring]; exact E1
  · rw [show σ - (Y0 + Y1' + Y2 + Y3 + Y4 + Y5 + Y6 + Y7 * (A + R)) = H7 - Y7 * (A + R) by rw [fo]; ring]; exact em
  · rw [← sub_mul, abs_mul]
    have cC : |A + R| ≤ A + Kc := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith only [A0])]; linarith only [cK])
    have dp : 0 ≤ 1 / 2 ^ 62 * Y0 + (2 : ℝ) ^ (-833 : ℤ) := by positivity
    have ak' : 0 ≤ A + Kc := by linarith only [A0, K0]
    rcases t7.cs with ⟨c, d⟩ | ⟨-, d⟩
    · have w := t7.aW
      rw [c, mul_zero] at w
      rw [c, abs_eq_zero.1 (le_antisymm w (abs_nonneg _)), add_zero, sub_zero, abs_of_pos Y70, zero_mul, zero_mul, zero_add]
      exact (mul_le_mul_of_nonneg_left cC Y70.le).trans (dr d)
    · have := mul_le_mul d cC (abs_nonneg _) ((abs_nonneg _).trans d)
      linarith only [this, dp]

end Mathri.Special.Zeta.F64
