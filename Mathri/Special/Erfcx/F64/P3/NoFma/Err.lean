/-
Error bounds that the paths of `mathri_erfcx_p3_any` share.
-/
module

public import Mathri.Special.Erfcx.F64.P3.NoFma.Fn
import Mathri.F64.Mode
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.NoFma

open Mathri.IR Mathri.F64 Mathri.Special.Erfcx FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Ndtr (sqDDM sqDDIR sqDDM_spec)
open Mathri.Exp (expE expEIR expEIR_evalM expE_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Erf (e64KerIR e64KerIR_evalM e64KerM)
open Mathri.Erfc (c64CellM c64CellIR c64CellIR_evalM c64Cell_spec xB c64Tiny c64Small PairC
  c64Tiny_spec c64Small_spec wC1H)

set_option exponentiation.threshold 2000

/-! ## The error -/

theorem rel_mul {x X y Y a b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (h1 : |x - X| ≤ a * X) (h2 : |y - Y| ≤ b * Y) : |x * y - X * Y| ≤ (a + b + a * b) * (X * Y) := by
  have hy : |y| ≤ (1 + b) * Y := by
    have := abs_sub_abs_le_abs_sub y Y
    rw [abs_of_nonneg hY] at this; linarith only [this, h2]
  have t1 : |(x - X) * y| ≤ a * X * ((1 + b) * Y) := by
    rw [abs_mul]; exact mul_le_mul h1 hy (abs_nonneg _) (by positivity)
  have t2 : |X * (y - Y)| ≤ X * (b * Y) := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left h2 hX
  have h := abs_add_le ((x - X) * y) (X * (y - Y))
  rw [show (x - X) * y + X * (y - Y) = x * y - X * Y by ring] at h
  linarith only [h, t1, t2]

/-- A rounding in any mode after a relative error `c`, far above the subnormal range. -/
theorem rel_rnd {z w W c : ℝ} (hW : 1 / 2 ^ 100 ≤ W) (h1 : |w - W| ≤ c * W)
    (h2 : |z - w| ≤ 2 * u * |w| + 2 * η) :
    |z - W| ≤ (c + 1 / 2 ^ 52 * (1 + c) + 1 / 2 ^ 900) * W := by
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hw := abs_sub_abs_le_abs_sub w W
  rw [abs_of_pos hW0] at hw
  have h := abs_sub_le z w W
  have hη : 2 * η ≤ 1 / 2 ^ 900 * W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity))
    norm_num [η]
  rw [show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at h2
  linarith only [h, h1, h2, hw, hη]

/-- `e^w` for `w` next to `s`. -/
theorem exp_near {w s d : ℝ} (h : |w - s| ≤ d) (hd : d ≤ 1) :
    |Real.exp w - Real.exp s| ≤ d * (1 + d) * Real.exp s := by
  have e : Real.exp w - Real.exp s = (Real.exp (w - s) - 1 - (w - s) + (w - s)) * Real.exp s := by
    rw [show Real.exp (w - s) - 1 - (w - s) + (w - s) = Real.exp (w - s) - 1 by ring, sub_mul,
      one_mul, ← Real.exp_add, sub_add_cancel]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := w - s) (h.trans hd)
  have h2 := abs_add_le (Real.exp (w - s) - 1 - (w - s)) (w - s)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h3
  have e2 : d * (1 + d) = d + d ^ 2 := by ring
  linarith only [h1, h2, h3, h, e2]

theorem finish {y V : ℝ} (hV : 0 < V) (h : |y - V| ≤ 79 / 10 / 2 ^ 53 * V) :
    |y - V| ≤ 2 ^ (3 : ℤ) * ulp V := by
  have hg := ulp_ge V
  rw [abs_of_pos hV, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
  norm_num at h hg ⊢
  linarith only [h, hg, hV]

/-- `H + L` rounded, against `erfc x`. -/
theorem pair_sum (m : Mode) {V : ℝ} (hV : 1 / 2 ^ 10 ≤ V) (hV2 : V ≤ 2)
    {p : Binary64 × Binary64} (h : PairC V p) :
    Fin64 (add64M m p.1 p.2) ∧ |val (add64M m p.1 p.2) - V| ≤ 26 / 10 / 2 ^ 53 * V := by
  obtain ⟨f1, f2, e, -, -, -⟩ := h
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  rw [abs_of_pos hV0] at e
  have hB : (Mathri.Erf.e64B : ℝ) ≤ 1 / 2 ^ 54 := by unfold Mathri.Erf.e64B; push_cast; norm_num
  have e' : |val p.1 + val p.2 - V| ≤ 1 / 2 ^ 54 * V :=
    e.trans (mul_le_mul_of_nonneg_right hB hV0.le)
  have hs : |val p.1 + val p.2| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val p.1 + val p.2) V
    rw [abs_of_pos hV0] at this
    have big : (5 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, e', hV2, big]
  obtain ⟨f, ee⟩ := addM_err m f1 f2 hs
  have r := rel_rnd (le_trans (by norm_num) hV) e' ee
  exact ⟨f, r.trans (mul_le_mul_of_nonneg_right (by norm_num) hV0.le)⟩

/-- `erfc` on the range of the kernel. -/
theorem erfc_range {t : ℝ} (ht : t < 7 / 16) : 1 / 2 ≤ erfc t ∧ erfc t ≤ 2 := by
  have h1 : erf t ≤ 4648 / 10000 :=
    (strictMono_erf.monotone ht.le).trans Mathri.Erfc.erf_716_small
  have h2 := erfc_pos (-t)
  unfold erfc at h2 ⊢
  rw [erf_neg] at h2
  constructor
  · linarith only [h1]
  · linarith only [h2]

/-- The product `E·z`. -/
theorem prod (m : Mode) {E z : Binary64} {S Z a b : ℝ} (fE : Fin64 E) (fz : Fin64 z)
    (hS : 1 ≤ S) (hS2 : S ≤ 2 ^ (1000 : ℤ)) (hZ : 1 / 4 ≤ Z) (hZ2 : Z ≤ 3)
    (ha : 0 ≤ a) (ha1 : a ≤ 1 / 100) (hb1 : b ≤ 1 / 100)
    (h1 : |val E - S| ≤ a * S) (h2 : |val z - Z| ≤ b * Z)
    (hab : a + b + a * b + 1 / 2 ^ 52 * (1 + (a + b + a * b)) + 1 / 2 ^ 900 ≤ 79 / 10 / 2 ^ 53) :
    Fin64 (mul64M m E z) ∧ |val (mul64M m E z) - S * Z| ≤ 79 / 10 / 2 ^ 53 * (S * Z) := by
  have hS0 : 0 < S := by linarith only [hS]
  have hZ0 : 0 < Z := by linarith only [hZ]
  have hb0 : 0 ≤ b := by
    have := (abs_nonneg _).trans h2
    exact nonneg_of_mul_nonneg_left this hZ0
  have r := rel_mul hS0.le hZ0.le ha h1 h2
  have c : |val E * val z| ≤ 2 ^ (1023 : ℤ) := by
    have e1 : |val E| ≤ 2 * 2 ^ (1000 : ℤ) := by
      have := abs_sub_abs_le_abs_sub (val E) S
      rw [abs_of_pos hS0] at this
      have := mul_le_mul_of_nonneg_right ha1 hS0.le
      linarith only [this, ‹|val E| - S ≤ |val E - S|›, h1, hS2, hS0]
    have z1 : |val z| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val z) Z
      rw [abs_of_pos hZ0] at this
      have := mul_le_mul_of_nonneg_right hb1 hZ0.le
      linarith only [this, ‹|val z| - Z ≤ |val z - Z|›, h2, hZ2]
    rw [abs_mul]
    refine (mul_le_mul e1 z1 (abs_nonneg _) (by positivity)).trans ?_
    norm_num
  obtain ⟨f, e⟩ := mulM_err m fE fz c
  have hW : 1 / 2 ^ 100 ≤ S * Z := by
    have := mul_le_mul hS hZ (by norm_num) hS0.le
    exact le_trans (by norm_num) this
  have r2 := rel_rnd hW r e
  exact ⟨f, r2.trans (mul_le_mul_of_nonneg_right hab (mul_pos hS0 hZ0).le)⟩

theorem exp_big {s : ℝ} (h : s ≤ 677) : Real.exp s ≤ 2 ^ (1000 : ℤ) := by
  have e : (2 : ℝ) ^ (1000 : ℤ) = Real.exp (((1000 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_two_gt_d9
  push_cast
  linarith only [this, h]


end Mathri.Special.Erfcx.F64.P3.NoFma
