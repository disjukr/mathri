/-
The exponent of the uniform form in binary64 (`miE_near`): `E = (d - a·log(1 + d/a)) + (-d - b·log(1 - d/b))`, `d = (a+b)·x - a`,
each part as `w·(d - 2a·w²·(1/3 + w²/5 + …))`, `w = d/(2a+d)`, from a `d` with a small relative error.
-/
module

public import Mathri.Special.BetaincReg.F32.Loop
public import Mathri.Special.BetaincReg.Unif
public import Mathri.Special.GammaInc.F32.Fn
import Mathri.Special.BetaincReg.F32.Lg
import Mathri.Special.GammaInc.F32.BigE
import Mathri.Special.GammaInc.Root
import Mathri.Special.GammaInc.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Erf (dq)

/-- `d - a·log(1 + d/a)`. -/
def eSF (A D : Binary64) : Binary64 :=
  let A2 := A + A
  let W := D / (A2 + D)
  let W2 := W * W
  W * (D - A2 * W2 * estF (sqs W2 4) (cs64 wA))

/-- `E`. -/
def miE (A B D : Binary64) : Binary64 := eSF A D + eSF B (-D)

/-- The exact value. -/
noncomputable def eS (a d : ℝ) : ℝ := d - a * Real.log (1 + d / a)

private theorem eS_real {a d : ℝ} (ha : 0 < a) (h1 : -(a / 2) ≤ d) (h2 : d ≤ a) :
    |d / (2 * a + d) * (d - 2 * a * (d / (2 * a + d)) ^ 2 * pv (wA.map dq) ((d / (2 * a + d)) ^ 2)) - eS a d| ≤ 9 / 2 ^ 42 * (d ^ 2 / (2 * a + d)) ∧
      4 / 5 * (d ^ 2 / (2 * a + d)) ≤ eS a d := by
  have p : 0 < 2 * a + d := by linarith only [h1, ha]
  rcases eq_or_ne d 0 with rfl | hd
  · simp [eS]
  set w := d / (2 * a + d) with hw
  have dw : d = w * (2 * a + d) := by rw [hw]; field_simp
  have wne : w ≠ 0 := div_ne_zero hd p.ne'
  have w3 : |w| ≤ 1 / 3 := by
    rw [hw, abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]; constructor <;> linarith only [h1, h2]
  have w0 := abs_nonneg w
  have w9 : w ^ 2 ≤ 1 / 9 := by rw [← sq_abs, sq]; exact (mul_le_mul w3 w3 w0 (by norm_num)).trans (by norm_num)
  have e1 : 1 - w = 2 * a / (2 * a + d) := by rw [hw]; field_simp; ring
  have e2 : 1 + w = 2 * (a + d) / (2 * a + d) := by rw [hw]; field_simp; ring
  have ad : 0 < a + d := by linarith only [h1, ha]
  have e4 : Real.log (1 + d / a) = 2 * w + 2 * w ^ 3 * atA w := by
    rw [← log_atA wne, e1, e2, ← Real.log_div (by positivity) (by positivity)]
    rw [div_div_div_cancel_right₀ p.ne']; congr 1; field_simp
  have ex : eS a d = w * (d - 2 * a * w ^ 2 * atA w) := by
    unfold eS; rw [e4]; linear_combination dw
  have near := atA_near 12 wne w3 (by norm_num)
  obtain ⟨-, o2, o3⟩ := wA_ok
  have r9 : |w ^ 2| ≤ ((1 / 9 : ℚ) : ℝ) := by rw [abs_of_nonneg (sq_nonneg w)]; push_cast; exact w9
  have o3' := abs_pv_le r9 (padd (wA.map dq) (psmul (-1) (atT 12)))
  have o2' := (abs_pv_le r9 (wA.map dq)).trans ((Rat.cast_le (K := ℝ)).2 o2)
  rw [pv_padd, pv_psmul] at o3'
  have o3'' : ((pabs (padd (wA.map dq) (psmul (-1) (atT 12))) (1 / 9) : ℚ) : ℝ) ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 o3; push_cast at this ⊢; exact this
  have nP : |atA w - pv (wA.map dq) (w ^ 2)| ≤ 9 / 2 ^ 41 := by
    have s1 := abs_sub_le (atA w) (pv (atT 12) (w ^ 2)) (pv (wA.map dq) (w ^ 2))
    rw [abs_sub_comm (pv (atT 12) (w ^ 2))] at s1
    push_cast at o3'
    rw [show pv (wA.map dq) (w ^ 2) + -1 * pv (atT 12) (w ^ 2) = pv (wA.map dq) (w ^ 2) - pv (atT 12) (w ^ 2) by ring] at o3'
    norm_num at near o3'' ⊢; linarith only [s1, near, o3', o3'']
  push_cast at o2'
  -- `2a·w² ≤ 0.45·|d|`
  have wd : w * d = d ^ 2 / (2 * a + d) := by rw [hw]; ring
  have wd' : |w| * |d| = d ^ 2 / (2 * a + d) := by
    rw [← abs_mul, wd, abs_of_nonneg (by positivity)]
  have aw : 2 * a * w ^ 2 ≤ 9 / 20 * |d| := by
    have q := mul_le_mul_of_nonneg_left w3 (by positivity : 0 ≤ 2 * a * |w|)
    have q2 := mul_le_mul_of_nonneg_right (by linarith only [h1] : 2 * a ≤ 4 / 3 * (2 * a + d)) w0
    have ds : |d| = |w| * (2 * a + d) := by nth_rw 1 [dw]; rw [abs_mul, abs_of_pos p]
    have z := mul_nonneg w0 p.le
    rw [ds, ← sq_abs w]; linarith only [q, q2, z]
  have Aq : 0 ≤ 2 * a * w ^ 2 := by positivity
  have k1 : |w * (2 * a * w ^ 2 * (atA w - pv (wA.map dq) (w ^ 2)))| ≤ |w| * (9 / 20 * |d| * (9 / 2 ^ 41)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg Aq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul aw nP (abs_nonneg _) (by positivity)) w0
  have k2 : |w * (2 * a * w ^ 2 * pv (wA.map dq) (w ^ 2))| ≤ |w| * (9 / 20 * |d| * (2 / 5)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg Aq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul aw (o2'.trans (by norm_num)) (abs_nonneg _) (by positivity)) w0
  have z0 : 0 ≤ d ^ 2 / (2 * a + d) := by positivity
  rw [show |w| * (9 / 20 * |d| * (9 / 2 ^ 41)) = 9 / 20 * (9 / 2 ^ 41) * (|w| * |d|) by ring, wd'] at k1
  rw [show |w| * (9 / 20 * |d| * (2 / 5)) = 9 / 20 * (2 / 5) * (|w| * |d|) by ring, wd'] at k2
  constructor
  · rw [ex, show w * (d - 2 * a * w ^ 2 * pv (wA.map dq) (w ^ 2)) - w * (d - 2 * a * w ^ 2 * atA w) =
      w * (2 * a * w ^ 2 * (atA w - pv (wA.map dq) (w ^ 2))) by ring]
    refine k1.trans ?_
    norm_num; linarith only [z0]
  · have t1 := (abs_le.1 k1).2
    have t2 := (abs_le.1 k2).2
    rw [ex, show w * (d - 2 * a * w ^ 2 * atA w) = w * d - w * (2 * a * w ^ 2 * pv (wA.map dq) (w ^ 2)) -
      w * (2 * a * w ^ 2 * (atA w - pv (wA.map dq) (w ^ 2))) by ring, wd]
    norm_num at t1; linarith only [t1, t2, z0]

/-- The parts are the exponent of the uniform form. -/
theorem eS_ue {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) :
    eS a ((a + b) * x - a) + eS b (-((a + b) * x - a)) = ue a b (((a + b) * x - a) / (x * b + (a - x * a))) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have S0 : 0 < x * b + (a - x * a) := by have := mul_pos h0 hb; have := mul_pos ha y0; linarith only [‹0 < x * b›, this]
  have r0 : 0 < a + b := by positivity
  have e1 : 1 + ((a + b) * x - a) / a = (a + b) * x / a := by field_simp; ring
  have e2 : 1 + -((a + b) * x - a) / b = (a + b) * (1 - x) / b := by field_simp; ring
  have f1 : 1 + ((a + b) * x - a) / (x * b + (a - x * a)) = 2 * (x * b) / (x * b + (a - x * a)) := by field_simp; ring
  have f2 : 1 - ((a + b) * x - a) / (x * b + (a - x * a)) = 2 * (a * (1 - x)) / (x * b + (a - x * a)) := by field_simp; ring
  have f3 : 1 - ((a + b) * x - a) / (x * b + (a - x * a)) * um a b = 2 * (a * b) / ((a + b) * (x * b + (a - x * a))) := by
    unfold um; field_simp; ring
  unfold eS ue
  rw [e1, e2, f1, f2, f3, Real.log_div (by positivity) ha.ne', Real.log_div (by positivity) hb.ne', Real.log_mul r0.ne' h0.ne', Real.log_mul r0.ne' y0.ne',
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) S0.ne', Real.log_div (by positivity) S0.ne',
    Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity),
    Real.log_mul ha.ne' hb.ne', Real.log_mul h0.ne' hb.ne', Real.log_mul ha.ne' y0.ne', Real.log_mul r0.ne' S0.ne']
  ring

/-- `E ≤ d²/((a+b)·x·(1-x))`. -/
theorem eS_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) :
    eS a ((a + b) * x - a) + eS b (-((a + b) * x - a)) ≤ ((a + b) * x - a) ^ 2 / ((a + b) * (x * (1 - x))) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have r0 : 0 < a + b := by positivity
  have k : ∀ {a d l : ℝ}, 0 < a → 0 < l → l = a + d → eS a d ≤ d ^ 2 / l := fun {a d l} ha hl e => by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hl ha)
    unfold eS
    have e1 : 1 + d / a = l / a := by rw [e]; field_simp
    rw [e1]
    have m := mul_le_mul_of_nonneg_left this ha.le
    have e2 : a * (1 - (l / a)⁻¹) = d - d ^ 2 / l := by rw [inv_div]; field_simp; rw [e]; ring
    linarith only [m, e2]
  have k1 := k (d := (a + b) * x - a) ha (mul_pos r0 h0) (by ring)
  have k2 := k (d := -((a + b) * x - a)) hb (mul_pos r0 y0) (by ring)
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  field_simp; ring

/-- One part. -/
theorem eSF_near {A D : Binary64} {a d : ℝ} (hA : Nr 0 A a) (a8 : 8 ≤ a) (a1 : a ≤ 2 ^ 128) (h1 : -(a / 2) ≤ d) (h2 : d ≤ a)
    (d0 : 1 / 2 ^ 300 ≤ |d|) (hD : Ab 2 D d |d|) : Nr 16384 (eSF A D) (eS a d) ∧ 1 / 2 ^ 760 ≤ eS a d := by
  have a0 : 0 < a := by linarith only [a8]
  have p : 0 < 2 * a + d := by linarith only [h1, a0]
  obtain ⟨r1, r2⟩ := eS_real a0 h1 h2
  have da : |d| ≤ a := by rw [abs_le]; constructor <;> linarith only [h1, h2, a0]
  have bδ : Bd 300 128 |d| := ⟨d0, da.trans a1⟩
  have bA2 : Bd 0 129 (a + a) := ⟨by norm_num; linarith only [a8], by norm_num at a1 ⊢; linarith only [a1]⟩
  have A2 := Nr.add hA hA (bA2.mid (by norm_num) (by norm_num)) (by norm_num)
  have bS : Bd 0 130 (2 * a + d) := ⟨by norm_num; linarith only [a8, h1], by norm_num at a1 ⊢; linarith only [a1, h2]⟩
  have S := (A2.mono (m := 2) (by norm_num) le_rfl).addK (K := 3) (e := 2 * a + d) hD (bS.mid (by norm_num) (by norm_num))
    (by rw [show a + a + d = 2 * a + d by ring, abs_of_pos p]) (by push_cast; linarith only [da, h1, a0]) (by norm_num)
  rw [show a + a + d = 2 * a + d by ring] at S
  have bV := bδ.div bS
  have W := hD.div S p (bV.mid (by norm_num) (by norm_num)) (by norm_num)
  set v := |d| / (2 * a + d) with hv
  set w := d / (2 * a + d) with hw
  have v3 : v ≤ 1 / 3 := by
    rw [hv, div_le_iff₀ p, abs_le]; constructor <;> linarith only [h1, h2]
  have W2 := W.mul W ((bV.mul bV).mid (by norm_num) (by norm_num)) (by norm_num)
  have v8 : v * v ≤ ((1 / 9 : ℚ) : ℝ) := by
    push_cast; exact (mul_le_mul v3 v3 bV.pos.le (by norm_num)).trans (by norm_num)
  have P := est_words (l := 4) (W := 1 / 9) wA_ok.1 (by decide) (by decide) (W2.mono le_rfl v8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num)
  have P' := P.mono (m := 1000) (by decide) (((Rat.cast_le (K := ℝ)).2 wA_ok.2.1).trans (by norm_num : _ ≤ (2 / 5 : ℝ)))
  have b25 : Bd 2 0 (2 / 5 : ℝ) := ⟨by norm_num, by norm_num⟩
  have Z1 := A2.mul W2 ((bA2.mul (bV.mul bV)).mid (by norm_num) (by norm_num)) (by norm_num)
  have Z2 := Z1.mul P' (((bA2.mul (bV.mul bV)).mul b25).mid (by norm_num) (by norm_num)) (by norm_num)
  have vδ : v * (2 * a + d) = |d| := by rw [hv]; field_simp
  have cap : (a + a) * (v * v) * (2 / 5) ≤ 1 / 5 * |d| := by
    have q1 := mul_le_mul_of_nonneg_left v3 (mul_pos (by linarith only [a0] : 0 < a + a) bV.pos).le
    have q2 := mul_le_mul_of_nonneg_right (by linarith only [h1] : a + a ≤ 4 / 3 * (2 * a + d)) bV.pos.le
    linarith only [q1, q2, vδ, bδ.pos]
  have bZ : Bd 300 129 (6 / 5 * |d|) := ⟨by linarith only [bδ.1, bδ.pos], by have := bδ.2; norm_num at this ⊢; linarith only [this]⟩
  have Z3 := (hD.mono (m := 1100) (by norm_num) le_rfl).subK (K := 1) (e := 6 / 5 * |d|) (Z2.mono (m := 1100) (by norm_num) le_rfl)
    (bZ.mid (by norm_num) (by norm_num)) ((abs_sub _ _).trans (by have := Z2.2.1; linarith only [this, cap]))
    (by push_cast; linarith only [cap, bδ.pos]) (by norm_num)
  have Z4 := W.mul Z3 ((bV.mul bZ).mid (by norm_num) (by norm_num)) (by norm_num)
  have vd : v * |d| = d ^ 2 / (2 * a + d) := by rw [hv, div_mul_eq_mul_div, ← sq, sq_abs]
  have lo := (bV.mul bδ).1
  have q0 := (bV.mul bδ).pos
  rw [vd] at lo q0
  have es : 0 < eS a d := by linarith only [r2, q0]
  refine ⟨⟨Z4.1, (abs_of_pos es).le, ?_⟩, by norm_num at lo ⊢; linarith only [lo, r2]⟩
  have k := Z4.2.2
  change |val (eSF A D) - _| ≤ _ at k
  rw [show w * (d - (a + a) * (w * w) * pv (wA.map dq) (w * w)) = w * (d - 2 * a * w ^ 2 * pv (wA.map dq) (w ^ 2)) by rw [← pow_two w]; ring,
    show v * (6 / 5 * |d|) = 6 / 5 * (v * |d|) by ring, vd] at k
  have s := abs_sub_le (val (eSF A D)) (w * (d - 2 * a * w ^ 2 * pv (wA.map dq) (w ^ 2))) (eS a d)
  norm_num at k r1 ⊢
  linarith only [s, k, r1, r2, q0]

private theorem eSF_zero {A D : Binary64} (hA : Fin64 A) (a8 : 8 ≤ val A) (a1 : val A ≤ 2 ^ 128) (hD : Fin64 D) (d0 : val D = 0) :
    Fin64 (eSF A D) ∧ val (eSF A D) = 0 := by
  have R0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
  have m0 : ∀ {U V : Binary64}, Fin64 U → Fin64 V → val U * val V = 0 → Fin64 (U * V) ∧ val (U * V) = 0 := fun fU fV h => by
    have f := mul_fin fU fV (by rw [h, abs_zero]; positivity)
    exact ⟨f, by rw [mul_val f, h, R0]⟩
  have nA := Nr.exact hA (by linarith only [a8]) 0
  have bA2 : Bd 0 129 (val A + val A) := ⟨by norm_num; linarith only [a8], by norm_num at a1 ⊢; linarith only [a1]⟩
  have A2 := Nr.add nA nA (bA2.mid (by norm_num) (by norm_num)) (by norm_num)
  have nD : Nr 1 D 0 := ⟨hD, by simp, by rw [d0]; simp⟩
  have S := Nr.add A2 nD (by rw [add_zero]; exact bA2.mid (by norm_num) (by norm_num)) (by norm_num)
  rw [add_zero] at S
  have s0 : 0 < val (A + A + D) := by
    have := (abs_le.1 S.2.2).1; norm_num at this; linarith only [this, a8]
  have fW := div_fin hD S.1 s0.ne' (by rw [d0, zero_div, abs_zero]; positivity)
  have vW : val (D / (A + A + D)) = 0 := by rw [div_val S.1 fW, d0, zero_div, R0]
  obtain ⟨f2, v2⟩ := m0 fW fW (by rw [vW, zero_mul])
  have P := est_words (l := 4) (W := 1 / 9) (k := 0) (w := 0) wA_ok.1 (by decide) (by decide) ⟨f2, by rw [abs_zero]; norm_num, by
    rw [v2, sub_zero, abs_zero]; norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  obtain ⟨f3, v3⟩ := m0 A2.1 f2 (by rw [v2, mul_zero])
  obtain ⟨f4, v4⟩ := m0 f3 P.1 (by rw [v3, zero_mul])
  have f5 := sub_fin hD f4 (by rw [d0, v4, sub_self, abs_zero]; positivity)
  exact m0 fW f5 (by rw [vW, zero_mul])

/-- What is known of `D`. -/
def DIn (D : Binary64) (d : ℝ) : Prop := Fin64 D ∧ ((d = 0 ∧ val D = 0) ∨ (1 / 2 ^ 300 ≤ |d| ∧ |val D - d| ≤ 2 / 2 ^ 52 * |d|))

theorem DIn.neg {D : Binary64} {d : ℝ} (h : DIn D d) : DIn (-D) (-d) := by
  obtain ⟨f, h⟩ := h
  refine ⟨neg_fin f, ?_⟩
  rw [val_neg f, neg_eq_zero, neg_eq_zero, abs_neg, show -val D - -d = -(val D - d) by ring, abs_neg]; exact h

/-- **The exponent.** -/
theorem miE_near {A B D : Binary64} {a b x : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (a8 : 8 ≤ a) (a1 : a ≤ 2 ^ 128)
    (b8 : 8 ≤ b) (b1 : b ≤ 2 ^ 128) (h0 : 0 < x) (h1 : x < 1) (hD : DIn D ((a + b) * x - a))
    (h3 : 3 * |(a + b) * x - a| ≤ x * b + (a - x * a)) :
    Nr 16385 (miE A B D) (ue a b (((a + b) * x - a) / (x * b + (a - x * a)))) ∧
      (ue a b (((a + b) * x - a) / (x * b + (a - x * a))) = 0 ∧ val (miE A B D) = 0 ∨
        1 / 2 ^ 760 ≤ ue a b (((a + b) * x - a) / (x * b + (a - x * a)))) := by
  have a0 : 0 < a := by linarith only [a8]
  have b0 : 0 < b := by linarith only [b8]
  rw [← eS_ue a0 b0 h0 h1]
  set d := (a + b) * x - a with hd
  have p1 := mul_pos h0 b0
  have p2 : 0 < a - x * a := by have := mul_pos a0 (by linarith only [h1] : 0 < 1 - x); linarith only [this]
  have p3 := mul_pos h0 a0
  have p4 : 0 < b - x * b := by have := mul_pos b0 (by linarith only [h1] : 0 < 1 - x); linarith only [this]
  have k1 := (le_abs_self d)
  have k2 := (neg_abs_le d)
  have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact a0.le) 0; rwa [hA.2] at this
  have nB : Nr 0 B b := by have := Nr.exact hB.1 (by rw [hB.2]; exact b0.le) 0; rwa [hB.2] at this
  have hD' := hD.neg
  obtain ⟨fD, ⟨z, v⟩ | ⟨g, k⟩⟩ := hD
  · obtain ⟨f', v'⟩ : Fin64 (-D) ∧ val (-D) = 0 := ⟨hD'.1, by rw [val_neg fD, v, neg_zero]⟩
    obtain ⟨f1, e1⟩ := eSF_zero hA.1 (by rw [hA.2]; exact a8) (by rw [hA.2]; exact a1) fD v
    obtain ⟨f2, e2⟩ := eSF_zero hB.1 (by rw [hB.2]; exact b8) (by rw [hB.2]; exact b1) f' v'
    have f := add_fin f1 f2 (by rw [e1, e2, add_zero, abs_zero]; positivity)
    have e : val (miE A B D) = 0 := by
      change val (_ + _) = 0
      rw [add_val f, e1, e2, add_zero, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]
    have z' : eS a d + eS b (-d) = 0 := by rw [z]; simp [eS]
    rw [z']
    exact ⟨⟨f, by simp, by rw [e]; simp⟩, .inl ⟨rfl, e⟩⟩
  · obtain ⟨f', q⟩ := hD'
    have q : |val (-D) - -d| ≤ 2 / 2 ^ 52 * |-d| := by
      rcases q with ⟨z, -⟩ | q
      · rw [neg_eq_zero] at z; rw [z, abs_zero] at g; exact absurd g (not_le.2 (one_div_pos.2 (pow_pos two_pos _)))
      · exact q.2
    obtain ⟨E1, l1⟩ := eSF_near nA a8 a1 (by linarith only [h3, k2, p1, p2, p3, hd]) (by linarith only [h3, k1, p1, p2, p3, hd]) g ⟨fD, le_rfl, by push_cast; exact k⟩
    obtain ⟨E2, l2⟩ := eSF_near nB b8 b1 (d := -d) (by linarith only [h3, k1, p1, p2, p4, hd]) (by linarith only [h3, k2, p1, p2, p4, hd]) ((abs_neg d).symm ▸ g)
      ⟨f', le_rfl, by push_cast; exact q⟩
    have t : (0 : ℝ) < 1 / 2 ^ 760 := by positivity
    have up : ∀ {a d : ℝ}, 0 < a → a ≤ 2 ^ 128 → -(a / 2) ≤ d → d ≤ a → eS a d ≤ 2 ^ 130 := fun {a d} a0 a1 h1 h2 => by
      have hl : 1 / 2 ≤ 1 + d / a := by have : -(1 / 2) ≤ d / a := by rw [le_div_iff₀ a0]; linarith only [h1]
                                        linarith only [this]
      have := Real.one_sub_inv_le_log_of_pos (x := 1 + d / a) (by linarith only [hl])
      have l2 : (1 + d / a)⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num) hl; norm_num at this ⊢; exact this
      have m := mul_le_mul_of_nonneg_left (by linarith only [this, l2] : -1 ≤ Real.log (1 + d / a)) a0.le
      unfold eS; norm_num at a1 ⊢; linarith only [m, h2, a1]
    have u1 := up a0 a1 (by linarith only [h3, k2, p1, p2, p3, hd] : -(a / 2) ≤ d) (by linarith only [h3, k1, p1, p2, p3, hd])
    have u2 := up b0 b1 (by linarith only [h3, k1, p1, p2, p4, hd] : -(b / 2) ≤ -d) (by linarith only [h3, k2, p1, p2, p4, hd])
    exact ⟨Nr.add E1 E2 (mid_of (n := 760) (by norm_num) (by linarith only [l1, l2, t]) ((add_le_add u1 u2).trans (by
      rw [show (2 : ℝ) ^ 130 + 2 ^ 130 = 2 ^ 131 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by norm_num), .inr (by linarith only [l1, l2, t])⟩

end Mathri.Special.BetaincReg.F32
