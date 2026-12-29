/-
`cot(πt)` for `|t| < 1/2` as `(1/4 - z)·Q(z)/t`, `z = t²`, over the reals, with `Q` near the polynomial
`polyQ` of `Mathri.Special.Cotpi.Data`: relatively within `2^-27` (`polyQ_cot`).
-/
module

public import Mathri.Special.Cotpi.Data
public import Mathri.Special.Cotpi.Spec
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.Cotpi

open Data Mathri.F64

private theorem fact13 : (Nat.factorial 13 : ℝ) = 6227020800 := by norm_num [Nat.factorial]

private theorem sin_tay (t : ℝ) : |Real.sin (piQ * t) - t * sT (t ^ 2)| ≤ |piQ * t| ^ 13 / 6227020800 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le (piQ * t) 12
  have e : ∑ i ∈ Finset.range (12 + 1), iteratedDeriv i Real.sin 0 * (piQ * t) ^ i / (i.factorial : ℝ) =
      t * sT (t ^ 2) := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
    unfold sT piQ
    ring
  rwa [e, fact13] at h

private theorem cos_tay (t : ℝ) : |Real.cos (piQ * t) - cT (t ^ 2)| ≤ |piQ * t| ^ 13 / 6227020800 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le (piQ * t) 12
  have e : ∑ i ∈ Finset.range (12 + 1), iteratedDeriv i Real.cos 0 * (piQ * t) ^ i / (i.factorial : ℝ) =
      cT (t ^ 2) := by
    simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial]
    unfold cT piQ
    ring
  rwa [e, fact13] at h

private theorem piQ_near : |Real.pi - piQ| ≤ 3 / 10 ^ 11 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  unfold piQ
  rw [abs_le]; constructor <;> linarith only [p1, p2]

/-- `|piQ·s|¹³/13!` for `0 ≤ s ≤ 1/4`. -/
private theorem rest13 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    |piQ * s| ^ 13 / 6227020800 ≤ 3 / 10 ^ 11 * s := by
  have hp : (0 : ℝ) ≤ piQ := by unfold piQ; norm_num
  have a : (piQ * s) ^ 12 ≤ (786 / 1000) ^ 12 := by
    refine pow_le_pow_left₀ (mul_nonneg hp h0) ?_ 12
    refine (mul_le_mul_of_nonneg_left h1 hp).trans ?_
    unfold piQ; norm_num
  rw [abs_of_nonneg (mul_nonneg hp h0), pow_succ, div_le_iff₀ (by norm_num)]
  have b : piQ * s ≤ 3142 / 1000 * s := mul_le_mul_of_nonneg_right (by unfold piQ; norm_num) h0
  refine (mul_le_mul a b (mul_nonneg hp h0) (by positivity)).trans ?_
  have c : ((786 : ℝ) / 1000) ^ 12 * (3142 / 1000) ≤ 3 / 10 ^ 11 * 6227020800 := by norm_num
  have := mul_le_mul_of_nonneg_right c h0
  linarith only [this]

/-- The sine and the cosine of `πs` for `0 ≤ s ≤ 1/4`. -/
private theorem tays {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    |Real.sin (Real.pi * s) - s * sT (s ^ 2)| ≤ 6 / 10 ^ 11 * s ∧
      |Real.cos (Real.pi * s) - cT (s ^ 2)| ≤ 6 / 10 ^ 11 * s := by
  have r := rest13 h0 h1
  have d : |Real.pi * s - piQ * s| ≤ 3 / 10 ^ 11 * s := by
    rw [← sub_mul, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_right piQ_near h0
  constructor
  · have a := (Real.abs_sin_sub_sin_le (Real.pi * s) (piQ * s)).trans d
    have b := (sin_tay s).trans r
    have t := abs_sub_le (Real.sin (Real.pi * s)) (Real.sin (piQ * s)) (s * sT (s ^ 2))
    linarith only [a, b, t]
  · have a := (Real.abs_cos_sub_cos_le (Real.pi * s) (piQ * s)).trans d
    have b := (cos_tay s).trans r
    have t := abs_sub_le (Real.cos (Real.pi * s)) (Real.cos (piQ * s)) (cT (s ^ 2))
    linarith only [a, b, t]

/-- The range of `polyQ`. -/
theorem polyQ_range {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 4) : 1 ≤ polyQ z ∧ polyQ z ≤ 2 := by
  have k : ∀ i : ℕ, 0 ≤ z ^ i ∧ z ^ i ≤ (1 / 4) ^ i := fun i => ⟨pow_nonneg h0 i, pow_le_pow_left₀ h0 h1 i⟩
  have a1 := k 1
  have a2 := k 2
  have a3 := k 3
  have a4 := k 4
  have a5 := k 5
  have a6 := k 6
  have a7 := k 7
  norm_num at a1 a2 a3 a4 a5 a6 a7
  unfold polyQ qQ0 qQ1 qQ2 qQ3 qQ4 qQ5 qQ6 qQ7
  push_cast
  constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2]

/-- The cross product for `0 < s ≤ 1/4`. -/
private theorem cross_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 4) :
    |(1 / 4 - s ^ 2) * polyQ (s ^ 2) * Real.sin (Real.pi * s) - s * Real.cos (Real.pi * s)| ≤
      1 / 2 ^ 27 * (s * Real.cos (Real.pi * s)) := by
  have z0 := sq_nonneg s
  have z1 : s ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  obtain ⟨es, ec⟩ := tays h0.le h1
  have eQ := polyQ_near z0 (by exact_mod_cast z1)
  obtain ⟨q0, q1⟩ := polyQ_range z0 (z1.trans (by norm_num))
  have hc : 69 / 100 ≤ Real.cos (Real.pi * s) := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * s)
    have hp : Real.pi * s ≤ 3142 / 1000 * (1 / 4) :=
      mul_le_mul (by linarith only [Real.pi_lt_d4]) h1 h0.le (by norm_num)
    have := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le h0.le) hp 2
    have h2 : ((3142 : ℝ) / 1000 * (1 / 4)) ^ 2 ≤ 62 / 100 := by norm_num
    linarith only [‹1 - (Real.pi * s) ^ 2 / 2 ≤ _›, this.trans h2]
  set N := (1 / 4 - s ^ 2) * polyQ (s ^ 2) with hN
  have bN : |N| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [z1]) (by linarith only [q0]))]
    refine (mul_le_mul (show 1 / 4 - s ^ 2 ≤ 1 / 4 by linarith only [z0]) q1 (by linarith only [q0]) (by norm_num)).trans
      (by norm_num)
  rw [show N * Real.sin (Real.pi * s) - s * Real.cos (Real.pi * s) = s * (N * sT (s ^ 2) - cT (s ^ 2)) +
    N * (Real.sin (Real.pi * s) - s * sT (s ^ 2)) - s * (Real.cos (Real.pi * s) - cT (s ^ 2)) by ring]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul N, abs_mul s (Real.cos _ - _), abs_of_pos h0]
  have m1 := mul_le_mul_of_nonneg_left eQ h0.le
  have m2 := mul_le_mul bN es (abs_nonneg _) (by norm_num)
  have m3 := mul_le_mul_of_nonneg_left ec h0.le
  have m4 : s * (6 / 10 ^ 11 * s) ≤ s * (6 / 10 ^ 11 * (1 / 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) h0.le
  have m5 := mul_le_mul_of_nonneg_left hc h0.le
  norm_num at m1 m2 m3 m4 m5 ⊢
  linarith only [m1, m2, m3, m4, m5, h0]

/-- The cross product for `1/4 ≤ s < 1/2`. -/
private theorem cross_far {s : ℝ} (h0 : 1 / 4 ≤ s) (h1 : s < 1 / 2) :
    |(1 / 4 - s ^ 2) * polyQ (s ^ 2) * Real.sin (Real.pi * s) - s * Real.cos (Real.pi * s)| ≤
      1 / 2 ^ 27 * (s * Real.cos (Real.pi * s)) := by
  obtain ⟨a, rfl⟩ : ∃ a, s = 1 / 2 - a := ⟨1 / 2 - s, by ring⟩
  have a0 : 0 < a := by linarith only [h1]
  have a1 : a ≤ 1 / 4 := by linarith only [h0]
  obtain ⟨es, ec⟩ := tays a0.le a1
  have eQ : |(1 - a) * polyQ ((1 / 2 - a) ^ 2) * cT (a ^ 2) - (1 / 2 - a) * sT (a ^ 2)| ≤ 3226 / 2 ^ 40 := by
    rcases le_total a (1 / 8) with h | h
    · exact (polyQ_far a0.le h).trans le_rfl
    · exact (polyQ_mid h a1).trans (by norm_num)
  obtain ⟨q0, q1⟩ := polyQ_range (sq_nonneg (1 / 2 - a))
    ((pow_le_pow_left₀ (by linarith only [h0]) h1.le 2).trans (by norm_num))
  have hc : Real.cos (Real.pi * (1 / 2 - a)) = Real.sin (Real.pi * a) := by
    rw [show Real.pi * (1 / 2 - a) = Real.pi / 2 - Real.pi * a by ring, Real.cos_pi_div_two_sub]
  have hs : Real.sin (Real.pi * (1 / 2 - a)) = Real.cos (Real.pi * a) := by
    rw [show Real.pi * (1 / 2 - a) = Real.pi / 2 - Real.pi * a by ring, Real.sin_pi_div_two_sub]
  have hj : 2 * a ≤ Real.sin (Real.pi * a) := by
    have := Real.mul_le_sin (x := Real.pi * a) (mul_nonneg Real.pi_pos.le a0.le) (by
      have := mul_le_mul_of_nonneg_left a1 Real.pi_pos.le; linarith only [this, Real.pi_pos])
    rwa [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at this
  rw [hc, hs]
  set Q := polyQ ((1 / 2 - a) ^ 2) with hQ
  rw [show (1 / 4 - (1 / 2 - a) ^ 2) * Q * Real.cos (Real.pi * a) - (1 / 2 - a) * Real.sin (Real.pi * a) =
    a * ((1 - a) * Q * cT (a ^ 2) - (1 / 2 - a) * sT (a ^ 2)) +
      a * ((1 - a) * Q) * (Real.cos (Real.pi * a) - cT (a ^ 2)) -
      (1 / 2 - a) * (Real.sin (Real.pi * a) - a * sT (a ^ 2)) by ring]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  have b1 : 0 ≤ (1 - a) * Q := mul_nonneg (by linarith only [a1]) (by linarith only [q0])
  have b2 : (1 - a) * Q ≤ 2 := (mul_le_mul (show 1 - a ≤ 1 by linarith only [a0]) q1 (by linarith only [q0])
    (by norm_num)).trans (by norm_num)
  have b3 : 0 ≤ 1 / 2 - a := by linarith only [h1, h0]
  rw [abs_mul, abs_mul (a * _), abs_mul (1 / 2 - a), abs_of_pos a0, abs_of_nonneg (mul_nonneg a0.le b1), abs_of_nonneg b3]
  have m1 := mul_le_mul_of_nonneg_left eQ a0.le
  have ec' : |Real.cos (Real.pi * a) - cT (a ^ 2)| ≤ 2 / 10 ^ 11 := ec.trans (by linarith only [a1])
  have m2 := mul_le_mul (mul_le_mul_of_nonneg_left b2 a0.le) ec' (abs_nonneg _) (by positivity)
  have m3 := mul_le_mul (show 1 / 2 - a ≤ 1 / 2 by linarith only [a0]) es (abs_nonneg _) (by norm_num)
  have m4 := mul_le_mul h0 hj (by positivity) b3
  norm_num at m1 m2 m3 m4 ⊢
  linarith only [m1, m2, m3, m4, a0]

/-- **`cot(πt)` from the polynomial**. -/
theorem polyQ_cot {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 1 / 2) :
    |(1 / 4 - t ^ 2) * polyQ (t ^ 2) / t - cotpiR t| ≤ 1 / 2 ^ 27 * |cotpiR t| := by
  have hs : 0 < |t| := abs_pos.2 h0
  have key : |(1 / 4 - t ^ 2) * polyQ (t ^ 2) * Real.sin (Real.pi * |t|) - |t| * Real.cos (Real.pi * |t|)| ≤
      1 / 2 ^ 27 * (|t| * Real.cos (Real.pi * |t|)) := by
    have := (le_total |t| (1 / 4)).elim (fun h => cross_near hs h) (fun h => cross_far h h1)
    rwa [sq_abs] at this
  have hsin : 0 < Real.sin (Real.pi * |t|) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs) (by
    have := mul_lt_mul_of_pos_left h1 Real.pi_pos; linarith only [this, Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi * |t|) := Real.cos_pos_of_mem_Ioo ⟨by
    have := mul_pos Real.pi_pos hs; linarith only [this, Real.pi_pos], by
    have := mul_lt_mul_of_pos_left h1 Real.pi_pos; linarith only [this]⟩
  have pos : |(1 / 4 - t ^ 2) * polyQ (t ^ 2) / |t| - cotpiR (|t|)| ≤ 1 / 2 ^ 27 * |cotpiR (|t|)| := by
    have hd := mul_pos hs hsin
    have e1 : (1 / 4 - t ^ 2) * polyQ (t ^ 2) / |t| - cotpiR (|t|) =
        ((1 / 4 - t ^ 2) * polyQ (t ^ 2) * Real.sin (Real.pi * |t|) - |t| * Real.cos (Real.pi * |t|)) /
          (|t| * Real.sin (Real.pi * |t|)) := by
      unfold cotpiR; rw [Real.cot_eq_cos_div_sin, div_sub_div _ _ hs.ne' hsin.ne']
    have e2 : |cotpiR (|t|)| = |t| * Real.cos (Real.pi * |t|) / (|t| * Real.sin (Real.pi * |t|)) := by
      unfold cotpiR; rw [Real.cot_eq_cos_div_sin, abs_of_pos (div_pos hcos hsin), mul_div_mul_left _ _ hs.ne']
    rw [e1, e2, abs_div, abs_of_pos hd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right key hd.le
  rcases abs_choice t with h | h
  · rwa [h] at pos
  · rw [h] at pos
    have e : cotpiR (-t) = -cotpiR t := by
      unfold cotpiR; rw [mul_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
    rwa [e, div_neg, ← neg_sub', abs_neg, abs_neg] at pos

end Mathri.Special.Cotpi
