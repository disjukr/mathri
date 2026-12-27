/-
The smallest `|x|` of `erfinv` in every rounding mode: `x·c` with `c` the binary64 next to `√π/2`,
in the caller's mode, within `4` ulp for `|x| ≤ 2^-27`, where `erf⁻¹ x = (√π/2)·x` up to `x²`,
relative.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Prog
public import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `erf y ≥ (2/√π)·(y - y³/3)` for `y ≥ 0`. -/
private theorem erf_low {y : ℝ} (h : 0 ≤ y) : 2 / √Real.pi * (y - y ^ 3 / 3) ≤ erf y := by
  unfold erf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : ∫ t in (0 : ℝ)..y, (1 - t ^ 2) = y - y ^ 3 / 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), integral_pow]
    norm_num
  rw [← e]
  refine intervalIntegral.integral_mono_on h
    ((continuous_const.sub (continuous_pow 2)).intervalIntegrable _ _)
    ((Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable _ _) fun t _ => ?_
  have := Real.add_one_le_exp (-t ^ 2)
  linarith only [this]

/-- The constant against `√π/2`. -/
private theorem c_spec : Fin64 (f64w wHalfPi) ∧ |val (f64w wHalfPi) - √Real.pi / 2| ≤ 8 / 10 / 2 ^ 54 ∧
    88 / 100 ≤ √Real.pi / 2 ∧ √Real.pi / 2 ≤ 89 / 100 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalfPi) (q := 7982422502469483 / 2 ^ 53) (by decide +kernel)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have lo : (1772453850905516027 : ℝ) / 10 ^ 18 ≤ √Real.pi :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) p1.le)
  have hi : √Real.pi ≤ 1772453850905516028 / 10 ^ 18 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, p2.le.trans (by norm_num)⟩
  refine ⟨f, ?_, by linarith only [lo], by linarith only [hi]⟩
  unfold f64w
  rw [v, abs_le]
  push_cast
  constructor <;> linarith only [lo, hi]

/-- `erf⁻¹ a` next to `0`. -/
private theorem inv_near {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 27) :
    √Real.pi / 2 * a ≤ erfInv a ∧ erfInv a ≤ √Real.pi / 2 * a * (1 + 2 / 10 / 2 ^ 53) := by
  have a1 : |a| < 1 := by
    rw [abs_of_nonneg h0]; exact h1.trans_lt (by norm_num)
  have e := erf_erfInv a1
  have y0 : 0 ≤ erfInv a := le_trans (by positivity) (mul_le_erfInv h0 (lt_of_abs_lt a1))
  have y2 := erfInv_le_two_mul h0 (h1.trans (by norm_num))
  obtain ⟨-, -, s1, s2⟩ := c_spec
  have sp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have c : √Real.pi / 2 * (2 / √Real.pi) = 1 := by field_simp
  have c' : 2 / √Real.pi * (√Real.pi / 2) = 1 := by field_simp
  generalize erfInv a = y at e y0 y2 ⊢
  have up := abs_erf_sub_erf_le y 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg y0, e, abs_of_nonneg h0] at up
  have low := erf_low y0
  rw [e] at low
  have l : √Real.pi / 2 * a ≤ y := by
    have := mul_le_mul_of_nonneg_left up (show 0 ≤ √Real.pi / 2 by positivity)
    rwa [← mul_assoc, c, one_mul] at this
  have low' : y - y ^ 3 / 3 ≤ √Real.pi / 2 * a := by
    have := mul_le_mul_of_nonneg_left low (show 0 ≤ √Real.pi / 2 by positivity)
    rwa [← mul_assoc, c, one_mul] at this
  -- `y ≤ 2^-26`, then `y ≤ 2^-27` and the cube again
  have cube : ∀ {b : ℝ}, y ≤ b → y ^ 3 ≤ y * b ^ 2 := fun hb => by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 hb 2) y0
    rwa [show y * y ^ 2 = y ^ 3 by ring] at this
  have c1 := cube (show y ≤ 1 / 2 ^ 26 by
    refine y2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)))
  have sa : √Real.pi / 2 * a ≤ 89 / 100 * (1 / 2 ^ 27) := mul_le_mul s2 h1 h0 (by norm_num)
  have y3 : y ≤ 1 / 2 ^ 27 := by
    norm_num at c1 low' sa ⊢; linarith only [c1, low', sa, y0]
  have c2 := cube y3
  refine ⟨l, ?_⟩
  norm_num at c2 low' ⊢; linarith only [c2, low', y0]

/-- **The kernel** on `0 ≤ a ≤ 2^-27`, against `erf⁻¹`, with the sign. -/
theorem tn_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 27) :
    Fin64 (mul64M m x (f64w wHalfPi)) ∧
      |val (mul64M m x (f64w wHalfPi)) - erfInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (val x)) := by
  obtain ⟨fc, ce, s1, s2⟩ := c_spec
  have cb : |val (f64w wHalfPi)| ≤ 1 := by
    have := (abs_le.1 ce)
    rw [abs_le]
    have e : (8 : ℝ) / 10 / 2 ^ 54 ≤ 1 / 100 := by norm_num
    constructor <;> linarith only [this.1, this.2, s1, s2, e]
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have pb : |val x * val (f64w wHalfPi)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (h.trans (by norm_num)) cb (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨f, e⟩ := mulM_err m hx fc (pb.trans big)
  refine ⟨f, ?_⟩
  -- the value at `|x|`
  have key : |val x * (√Real.pi / 2) - erfInv (val x)| ≤
        2 / 10 / 2 ^ 53 * |val x * (√Real.pi / 2)| ∧
      |val x * (√Real.pi / 2)| ≤ |erfInv (val x)| := by
    have n := inv_near (abs_nonneg (val x)) h
    have a1 : |(|val x|)| < 1 := by rw [abs_abs]; exact h.trans_lt (by norm_num)
    have hs : 0 ≤ √Real.pi / 2 := by positivity
    have ev : erfInv (val x) = erfInv (|val x|) ∧ val x = |val x| ∨
        erfInv (val x) = -erfInv (|val x|) ∧ val x = -|val x| := by
      rcases le_total 0 (val x) with h0 | h0
      · exact Or.inl ⟨by rw [abs_of_nonneg h0], (abs_of_nonneg h0).symm⟩
      · refine Or.inr ⟨?_, by rw [abs_of_nonpos h0, neg_neg]⟩
        have a2 : |val x| < 1 := h.trans_lt (by norm_num)
        rw [abs_of_nonpos h0, erfInv_neg (y := val x) a2, neg_neg]
    have t : |val x| * (√Real.pi / 2) = √Real.pi / 2 * |val x| := mul_comm _ _
    have p0 : 0 ≤ √Real.pi / 2 * |val x| := mul_nonneg hs (abs_nonneg _)
    have ax : |val x * (√Real.pi / 2)| = √Real.pi / 2 * |val x| := by
      rw [abs_mul, abs_of_nonneg hs, t]
    have d : |√Real.pi / 2 * |val x| - erfInv (|val x|)| ≤
        2 / 10 / 2 ^ 53 * (√Real.pi / 2 * |val x|) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [n.1])]; linarith only [n.2]
    have ey : |erfInv (val x)| = erfInv (|val x|) := by
      rcases ev with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact abs_of_nonneg (p0.trans n.1)
      · rw [abs_neg]; exact abs_of_nonneg (p0.trans n.1)
    rw [ax, ey]
    refine ⟨?_, n.1⟩
    rcases ev with ⟨e, ex⟩ | ⟨e, ex⟩
    · rw [e]
      nth_rewrite 1 [ex]
      rw [t]; exact d
    · rw [e]
      nth_rewrite 1 [ex]
      rw [show -|val x| * (√Real.pi / 2) - -erfInv (|val x|) =
        -(√Real.pi / 2 * |val x| - erfInv (|val x|)) by ring, abs_neg]
      exact d
  obtain ⟨k1, k2⟩ := key
  set Y := erfInv (val x)
  set s := √Real.pi / 2
  have hsx : |val x * s| = |val x| * s := by rw [abs_mul, abs_of_nonneg (show 0 ≤ s by positivity)]
  have c1 : |val x * val (f64w wHalfPi) - val x * s| ≤ 5 / 10 / 2 ^ 53 * |val x * s| := by
    rw [← mul_sub, abs_mul, hsx]
    have h1 := mul_le_mul_of_nonneg_left ce (abs_nonneg (val x))
    have h2 := mul_le_mul_of_nonneg_left s1 (abs_nonneg (val x))
    have := abs_nonneg (val x)
    norm_num at h1 h2 ⊢; linarith only [h1, h2, this]
  have c2 : |val x * val (f64w wHalfPi)| ≤ (1 + 5 / 10 / 2 ^ 53) * |val x * s| := by
    have := abs_sub_abs_le_abs_sub (val x * val (f64w wHalfPi)) (val x * s)
    linarith only [this, c1]
  have u1 := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have u2 := ulp64_ge_min Y
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by
    rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = -1075 + 1 by norm_num,
      zpow_add₀ (by norm_num)]; ring
  rw [hη, show u = 1 / 2 ^ 53 by norm_num] at e
  have t1 := abs_sub_le (val (mul64M m x (f64w wHalfPi))) (val x * val (f64w wHalfPi)) Y
  have t2 := abs_sub_le (val x * val (f64w wHalfPi)) (val x * s) Y
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  generalize (2 : ℝ) ^ (-1074 : ℤ) = μ at e u2
  have q0 := abs_nonneg (val x * s)
  generalize |val x * s| = A at k1 k2 c1 c2 q0
  norm_num at e t1 t2 k1 c1 c2 u1 ⊢
  linarith only [t1, t2, e, k1, k2, c1, c2, u1, u2, q0]

end Mathri.Special.Erfinv.F64.AnyMode
