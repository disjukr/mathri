/-
The last step of fraction 1 in pairs (`fr1P_last`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1E
public import Mathri.Special.BetaincReg.F64.MidStart
public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {A V X : ℝ} {B : Binary64} {a x yA : Pair}

/-- The quotient `V`. -/
private theorem quo (b : Bool) {Y : ℝ} (hx : Dw 8 x X) (hw : Dw (2 ^ 8) yA Y) (X0 : 0 < X) (X1 : X < 1) (V1 : X / Y ≤ 5 / 34) (W0 : 1 ≤ Y) (W1 : Y ≤ 2 ^ 11) :
    Da (1 / 2 ^ 88) (pDivN b x yA) (X / Y) := by
  have W : 0 < Y := by linarith only [W0]
  have V0 : 0 ≤ X / Y := (div_pos X0 W).le
  have ex := hx.err
  have ew := hw.err
  rw [abs_of_pos X0] at ex
  rw [abs_of_pos W] at ew
  obtain ⟨x', hx'⟩ : ∃ x', x' = val x.1 + val x.2 := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = val yA.1 + val yA.2 := ⟨_, rfl⟩
  have sx := hx.self
  have sw := hw.self
  rw [← hx'] at ex sx
  rw [← hw'] at ew sw
  obtain ⟨x1, x2⟩ := abs_le.1 ex
  obtain ⟨w1, w2⟩ := abs_le.1 ew
  have xp : 0 < x' := by norm_num at x1; linarith
  have wp : 7 / 8 ≤ w' := by norm_num at w1; linarith
  have wq : w' ≤ 2 ^ 12 := by norm_num at w2 W1 ⊢; linarith
  have w0 : 0 < w' := by linarith
  have dq : |x' / w' - X / Y| ≤ 1 / 2 ^ 90 := by
    have e : x' / w' - X / Y = ((x' - X) + X / Y * (Y - w')) / w' := by field_simp; ring
    rw [e, abs_div, abs_of_pos w0, div_le_iff₀ w0]
    have a1 := abs_add_le (x' - X) (X / Y * (Y - w'))
    rw [abs_mul, abs_of_nonneg V0, abs_sub_comm Y] at a1
    have a2 := mul_le_mul_of_nonneg_left ew V0
    rw [show X / Y * (2 ^ 8 / 2 ^ 100 * Y) = 2 ^ 8 / 2 ^ 100 * X by field_simp] at a2
    have : X ≤ 1 := X1.le
    norm_num at a2 ex ⊢; linarith
  have q0 : 0 ≤ x' / w' := (div_pos xp w0).le
  have q1 : x' / w' ≤ 1 := by have := (abs_le.1 dq).2; norm_num at this; linarith
  have x9 : x' ≤ 2 := by norm_num at x2; linarith
  have d := pDivN_any b sx sw (M := 2 ^ 12) (by norm_num) (by norm_num) (by rw [abs_of_pos w0]; exact le_trans (by norm_num) wp) (by rw [abs_of_pos w0]; exact wq)
    (by rw [abs_of_nonneg q0]; exact q1.trans (by norm_num)) (by rw [abs_of_pos xp]; exact x9.trans (by norm_num))
  refine (d.to dq).mono ?_
  rw [abs_of_nonneg q0, abs_of_pos w0]
  have g : 2 ^ 12 / 2 ^ 870 / w' ≤ 1 / 2 ^ 100 := by rw [div_le_iff₀ w0]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left wp (by positivity))
  generalize 2 ^ 12 / 2 ^ 870 / w' = c at g ⊢
  norm_num at g ⊢; linarith

/-- The last step in pairs, at the double `T`. -/
theorem fr1P_last (b : Bool) {T : Binary64} {t : ℝ} (A8 : 8 ≤ A) (A1 : A ≤ 2 ^ 834) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (ha : Dw 0 a A)
    (hx : Dw 8 x X) (hw : Dw (2 ^ 8) yA ((1 - X) * A)) (X0 : 0 < X) (X1 : X < 1) (V1 : X / ((1 - X) * A) ≤ 5 / 34) (W0 : 1 ≤ (1 - X) * A) (W1 : (1 - X) * A ≤ 2 ^ 11)
    (fT : Fin64 T) (vT : val T = t) (t0 : 0 ≤ t) (t1 : t ≤ 10) {N M : ℝ} (hN : N = t * f1d A 1 + f1w A (val B) (X / ((1 - X) * A)) 1)
    (hM : M = N + f1v A (val B) (X / ((1 - X) * A)) 1 * t) :
    let o : Pair := (dK 1, dK 0)
    let X1 := pDivN b x yA
    let al := pDivN b o a
    let n := pAd2 (pMulD b (pAd2 o al) T) (pMul b X1 (pAd2 o (pMulD b al B)))
    Da (1 / 2 ^ 68) n N ∧ Da (1 / 2 ^ 68) (pAd2 n (pMulD b (pMul b X1 (t2s (dK 1) (-B))) T)) M := by
  intro o xq al n
  have A0 : 0 < A := by linarith
  have W : 0 < (1 - X) * A := by linarith
  have V0 : 0 ≤ X / ((1 - X) * A) := (div_pos X0 W).le
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  obtain ⟨fz, vz⟩ := dK_ok (k := 0) (by norm_num)
  rw [Nat.cast_one] at vo
  rw [Nat.cast_zero] at vz
  have i0 : 1 / 2 ^ 834 ≤ 1 / A := one_div_le_one_div_of_le A0 A1
  have i1 : 1 / A ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) A8
  have iA : 0 ≤ 1 / A := by positivity
  have ho : Dw 0 o 1 := by have := (Dw.single fo fz vz).1; rwa [vo] at this
  have ho' : Da (1 / 2 ^ 88) o 1 := Da.mono ho (by norm_num)
  -- `1/A`
  have rg1 : Rg 1 := ⟨by norm_num, by norm_num⟩
  have rgA : Rg A := ⟨by rw [abs_of_pos A0]; exact le_trans (by norm_num) A8, by rw [abs_of_pos A0]; exact A1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have rgi : Rg (1 / A) := ⟨by rw [abs_of_nonneg iA]; exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) i0,
    by rw [abs_of_nonneg iA]; exact i1.trans (by norm_num)⟩
  have hal : Da (1 / 2 ^ 88) al (1 / A) := Da.mono (Dw.div b ho ha (by norm_num) (by norm_num) le_rfl le_rfl rg1 rgA rgi).1 (by
    rw [abs_of_nonneg iA]; norm_num at i1 ⊢; linarith)
  -- `V`
  have hX1 : Da (1 / 2 ^ 88) xq (X / ((1 - X) * A)) := quo b hx hw X0 X1 V1 W0 W1
  -- `1 - B`
  have h1 : Da (1 / 2 ^ 88) (t2s (dK 1) (-B)) (1 - val B) := by
    have := (Dw.two fo (neg_fin fB) (by rw [vo, abs_one]; norm_num) (by rw [val_neg fB, abs_neg, abs_of_pos B0]; exact B1.trans (by norm_num))).1
    rw [vo, val_neg fB, ← sub_eq_add_neg] at this
    exact Da.mono this (by rw [zero_div, zero_mul]; positivity)
  rw [show f1d A 1 = 1 + 1 / A by unfold f1d; norm_num, show f1w A (val B) (X / ((1 - X) * A)) 1 = X / ((1 - X) * A) * (1 + 1 / A * val B) by
    unfold f1w; push_cast; ring] at hN
  rw [show f1v A (val B) (X / ((1 - X) * A)) 1 = X / ((1 - X) * A) * (1 - val B) by unfold f1v; push_cast; ring] at hM
  generalize X / ((1 - X) * A) = V at *
  generalize 1 / A = α at *
  have aB : 0 ≤ α * val B := mul_nonneg iA B0.le
  have aB1 : α * val B ≤ 1 / 8 * 1 := mul_le_mul i1 B1 B0.le (by norm_num)
  have b1 : ∀ {z : ℝ}, 0 ≤ z → z ≤ 32 → |z| ≤ 32 := fun h0 h => by rwa [abs_of_nonneg h0]
  have tz : |val T| ≤ 32 := b1 (by rw [vT]; exact t0) (by rw [vT]; linarith)
  have s1 := (Da.addG ho' hal (b1 (by norm_num) (by norm_num)) (b1 iA (by linarith)) le_rfl (by norm_num)).mulDG (b := b) fT (b1 (by linarith)
      (by linarith)) tz (by norm_num) (by norm_num)
  have s2 := hal.mulDG (b := b) fB (b1 iA (by linarith)) (b1 B0.le (by linarith)) le_rfl (by norm_num)
  have s3 := Da.addG (ho'.mono (show _ ≤ 70 * (1 / 2 ^ 88) by norm_num)) s2 (b1 (by norm_num) (by norm_num)) (b1 aB (by linarith)) (by norm_num) (by norm_num)
  have s4 := Da.mulG (b := b) (hX1.mono (show _ ≤ 3 * (70 * (1 / 2 ^ 88)) by norm_num)) s3 (b1 V0 (by linarith)) (b1 (by linarith) (by linarith)) (by norm_num)
      (by norm_num)
  have p1 : 0 ≤ (1 + α) * val T := by rw [vT]; positivity
  have p2 : (1 + α) * val T ≤ 9 / 8 * 10 := by rw [vT]; exact mul_le_mul (by linarith) t1 t0 (by norm_num)
  have p3 : 0 ≤ V * (1 + α * val B) := mul_nonneg V0 (by linarith)
  have p4 : V * (1 + α * val B) ≤ 5 / 34 * (9 / 8) := mul_le_mul V1 (by linarith) (by linarith) (by norm_num)
  have s5 := Da.addG (s1.mono (show _ ≤ 70 * (3 * (70 * (1 / 2 ^ 88))) by norm_num)) s4 (b1 p1 (by linarith)) (b1 p3 (by linarith)) (by norm_num) (by norm_num)
  have eN : (1 + α) * val T + V * (1 + α * val B) = N := by rw [hN, vT]; ring
  rw [eN] at s5
  have N0 : 0 ≤ N := by rw [← eN]; linarith
  have N1 : N ≤ 12 := by rw [← eN]; linarith
  refine ⟨s5.mono (by norm_num), ?_⟩
  have q0 : 0 ≤ V * (1 - val B) := mul_nonneg V0 (by linarith)
  have q1 : V * (1 - val B) ≤ 5 / 34 * 1 := mul_le_mul V1 (by linarith) (by linarith) (by norm_num)
  have m1 := (Da.mulG (b := b) hX1 h1 (b1 V0 (by linarith)) (b1 (by linarith) (by linarith)) le_rfl (by norm_num)).mulDG (b := b) fT (b1 q0 (by linarith)) tz
      (by norm_num) (by norm_num)
  have q2 : 0 ≤ V * (1 - val B) * val T := by rw [vT]; positivity
  have q3 : V * (1 - val B) * val T ≤ 5 / 34 * 1 * 10 := by rw [vT]; exact mul_le_mul q1 t1 t0 (by norm_num)
  have m2 := Da.addG s5 (m1.mono (show _ ≤ 3 * (70 * (3 * (70 * (1 / 2 ^ 88)))) by norm_num)) (b1 N0 (by linarith)) (b1 q2 (by linarith)) (by norm_num) (by norm_num)
  rw [vT, ← hM] at m2
  exact m2.mono (by norm_num)

end Mathri.Special.BetaincReg.F64
