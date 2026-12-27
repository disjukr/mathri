/-
Relative errors of the binary64 operations in any rounding mode, for the complex programs of the
directed modes: each operation adds at most `2·2^-52` to the error, on values of `2^-900` and up.
-/
module

public import Mathri.Complex.Err
public import Mathri.Complex.AnyModeArith
public import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-- A value an operation in any mode keeps a relative error at: zero, or in `[2^-900, 2^900]`. -/
def Rng (v : ℝ) : Prop := v = 0 ∨ ((2 : ℝ) ^ (-900 : ℤ) ≤ |v| ∧ |v| ≤ 2 ^ (900 : ℤ))

/-- A value within an eighth of one in range is finite. -/
private theorem fin_range {z v e : ℝ} (t : |z - v| ≤ e) (h : e ≤ 1 / 8 * |v|)
    (hi : |v| ≤ 2 ^ (900 : ℤ)) : |z| ≤ 2 ^ (1023 : ℤ) := by
  have h1 := abs_sub_abs_le_abs_sub z v
  have h2 : |z| ≤ 2 * 2 ^ (900 : ℤ) := by
    have h4 : (0 : ℝ) ≤ 2 ^ (900 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (900 : ℤ) = M at hi h4 ⊢
    linarith only [h1, h, t, hi, h4]
  refine h2.trans (le_of_eq_of_le ?_ (zpow_le_zpow_right₀ (by norm_num) (show (901 : ℤ) ≤ 1023 by norm_num)))
  rw [show (901 : ℤ) = 1 + 900 by norm_num, zpow_add₀ (by norm_num), zpow_one]

private theorem exact_zero {a : Binary64} {j : ℝ} (ha : Rel a 0 j) : val a = 0 := by
  have := ha.2
  rw [sub_zero, abs_zero, mul_zero] at this
  exact abs_nonpos_iff.1 this

private theorem rel_zero {w : Binary64} (hf : Fin64 w) (h : val w = 0) (k : ℝ) : Rel w 0 k :=
  ⟨hf, by rw [h, sub_zero, abs_zero, mul_zero]⟩

/-- A rounding of `z`, `z` within `k` of `v`. -/
theorem relM_round {r : Binary64} {z v k : ℝ} (hf : Fin64 r)
    (hr : |val r - z| ≤ 2 * F64.u * |z| + 2 * F64.η) (hz : |z - v| ≤ k * |v|) (hk : k ≤ 1 / 8)
    (hv : (2 : ℝ) ^ (-900 : ℤ) ≤ |v|) : Rel r v (k + 2 * ud) := by
  refine ⟨hf, ?_⟩
  have hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num
  rw [hu] at hr
  have hzv : |z| ≤ 9 / 8 * |v| := by
    have h1 := abs_sub_abs_le_abs_sub z v
    have h2 := mul_le_mul_of_nonneg_right hk (abs_nonneg v)
    linarith only [h1, h2, hz]
  have eta : 2 * F64.η ≤ 1 / 2 * (ud * |v|) := by
    have h1 : 4 * F64.η ≤ ud * 2 ^ (-900 : ℤ) := by
      unfold F64.η ud
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ ud by positivity)
    have h3 := h1.trans h2
    generalize ud * |v| = q at h3 ⊢
    linarith only [h3]
  have h3 := mul_le_mul_of_nonneg_left hzv (show (0 : ℝ) ≤ ud by positivity)
  have h4 := abs_sub_le (val r) z v
  have h5 : 0 ≤ ud * |v| := by positivity
  have e1 : ud * (9 / 8 * |v|) = 9 / 8 * (ud * |v|) := by ring
  have e2 : (k + 2 * ud) * |v| = k * |v| + 2 * (ud * |v|) := by ring
  rw [e2]
  rw [e1] at h3
  generalize ud * |v| = q at eta h3 h5 ⊢
  generalize ud * |z| = q' at h3 hr
  linarith only [h3, h4, hr, hz, eta, h5]

theorem relM_mul' (m : Mode) {a b : Binary64} {x y j k : ℝ} (ha : Rel a x j) (hb : Rel b y k)
    (hj : 0 ≤ j) (hjk : j + k + j * k ≤ 1 / 8) 
    (hv : Rng (x * y)) :
    Rel (ExecFloat.Binary.mul a b m) (x * y) (j + k + j * k + 2 * ud) := by
  have h64 : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := by positivity
  rcases hv with h0 | ⟨lo, hi⟩
  · have z : val a * val b = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h] at ha; rw [exact_zero ha, zero_mul]
      · rw [h] at hb; rw [exact_zero hb, mul_zero]
    obtain ⟨f, e⟩ := F64.mulM_exact m ha.1 hb.1 (by rw [z, abs_zero]; exact h64)
      (by rw [z]; exact F64.onGrid_zero)
    rw [h0]; exact rel_zero f (e.trans z) _
  have t := mul_rel hj ha.2 hb.2
  have hb' : |val a * val b| ≤ 2 ^ (1023 : ℤ) :=
    fin_range t (mul_le_mul_of_nonneg_right hjk (abs_nonneg _)) hi
  obtain ⟨f, e⟩ := F64.mulM_err m ha.1 hb.1 hb'
  exact relM_round f e t hjk lo

theorem relM_add (m : Mode) {a b : Binary64} {x y k : ℝ} (ha : Rel a x k) (hb : Rel b y k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ≤ 1 / 8) (hv : Rng (x + y)) :
    Rel (ExecFloat.Binary.add a b m) (x + y) (k + 2 * ud) := by
  have h64 : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := by positivity
  rcases hv with h0 | ⟨lo, hi⟩
  · obtain ⟨x0, y0⟩ := (add_eq_zero_iff_of_nonneg hx hy).1 h0
    rw [x0] at ha; rw [y0] at hb
    have z : val a + val b = 0 := by rw [exact_zero ha, exact_zero hb, add_zero]
    obtain ⟨f, e⟩ := F64.addM_exact m ha.1 hb.1 (by rw [z, abs_zero]; exact h64)
      (by rw [z]; exact F64.onGrid_zero)
    rw [h0]; exact rel_zero f (e.trans z) _
  have t := add_rel (mul_nonneg hx hy) ha.2 hb.2
  have hb' : |val a + val b| ≤ 2 ^ (1023 : ℤ) :=
    fin_range t (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hi
  obtain ⟨f, e⟩ := F64.addM_err m ha.1 hb.1 hb'
  exact relM_round f e t hk lo

theorem relM_sqrt (m : Mode) {a : Binary64} {x k : ℝ} (ha : Rel a x k) (hx : 0 ≤ x)
    (hk : k ≤ 1 / 8) (hv : Rng (√x)) :
    Rel (ExecFloat.Binary.sqrt a m) (√x) (k + 2 * ud) := by
  have h0 : 0 ≤ val a := by
    have h1 := (abs_le.1 ha.2).1
    rw [abs_of_nonneg hx] at h1
    have h2 := mul_le_mul_of_nonneg_right hk hx
    linarith only [h1, h2, hx]
  rcases hv with z | ⟨lo, -⟩
  · have x0 : x = 0 := le_antisymm (Real.sqrt_eq_zero'.1 z) hx
    rw [x0] at ha
    obtain ⟨f, e⟩ := F64.sqrtM_zero m ha.1 (exact_zero ha)
    rw [z]; exact rel_zero f e _
  have t : |√(val a) - √x| ≤ k * |√x| := by
    have hs : 0 < √x := by
      have : (0 : ℝ) < |√x| := lt_of_lt_of_le (by positivity) lo
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
    have e : (√(val a) - √x) * (√(val a) + √x) = val a - x := by
      linear_combination Real.sq_sqrt h0 - Real.sq_sqrt hx
    have h1 : |√(val a) - √x| * √x ≤ |val a - x| := by
      rw [← e, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hs.le)]
      linarith only [Real.sqrt_nonneg (val a)]
    have h2 : |val a - x| ≤ k * √x * √x := by
      have := ha.2
      rw [abs_of_nonneg hx] at this
      rwa [mul_assoc, Real.mul_self_sqrt hx]
    rw [abs_of_pos hs]
    exact le_of_mul_le_mul_right (h1.trans h2) hs
  obtain ⟨f, e⟩ := F64.sqrtM_err m ha.1 h0
  exact relM_round f e t hk lo

theorem relM_div (m : Mode) {a b : Binary64} {x y j k : ℝ} (ha : Rel a x j) (hb : Rel b y k)
    (hy : y ≠ 0) (hk1 : k < 1) (hjk : (j + k) / (1 - k) ≤ 1 / 8) (hv : Rng (x / y)) :
    Rel (ExecFloat.Binary.div a b m) (x / y) ((j + k) / (1 - k) + 2 * ud) := by
  obtain ⟨hb0, t⟩ := div_rel hy hk1 ha.2 hb.2
  rcases hv with z | ⟨lo, hi⟩
  · have x0 : x = 0 := (div_eq_zero_iff.1 z).resolve_right hy
    rw [x0] at ha
    obtain ⟨f, e⟩ := F64.divM_zero m ha.1 hb.1 (exact_zero ha) hb0
    rw [z]; exact rel_zero f e _
  have hb' : |val a / val b| ≤ 2 ^ (1023 : ℤ) :=
    fin_range t (mul_le_mul_of_nonneg_right hjk (abs_nonneg _)) hi
  obtain ⟨f, e⟩ := F64.divM_err m ha.1 hb.1 hb0 hb'
  exact relM_round f e t hjk lo

end Mathri.Complex
