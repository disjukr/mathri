/-
Small facts for the rounding of the binary32 `jv` and `yv`: products of numbers with relative errors (`Re`), twice a place in a cell
(`dbl_ok`), the size of a cell's polynomial (`cx_le`), and the words of constants (`wq_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.Lip
public import Mathri.Special.BesselV.F32.CellAt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-- `v` is `V`, up to `e` relatively. -/
def Re (v V e : ℝ) : Prop := |v - V| ≤ e * |V|

theorem Re.mono {v V e f : ℝ} (h : Re v V e) (hf : e ≤ f) : Re v V f := h.trans (mul_le_mul_of_nonneg_right hf (abs_nonneg _))

theorem Re.abs_le {v V e : ℝ} (h : Re v V e) : |v| ≤ (1 + e) * |V| := by
  have := abs_sub_abs_le_abs_sub v V
  rw [Re] at h; linarith only [this, h]

theorem Re.trans {v W V e f : ℝ} (h : Re v W e) (k : Re W V f) (e0 : 0 ≤ e) : Re v V (e + f + e * f) := by
  have a := mul_le_mul_of_nonneg_left k.abs_le e0
  have b := abs_sub_le v W V
  rw [Re] at h k ⊢; linarith only [a, b, h, k]

theorem Re.mul {a A b B e f : ℝ} (h : Re a A e) (k : Re b B f) (e0 : 0 ≤ e) : Re (a * b) (A * B) (e + f + e * f) := by
  have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg b)
  have h2 := mul_le_mul_of_nonneg_left k.abs_le (mul_nonneg e0 (abs_nonneg A))
  have h3 := mul_le_mul_of_nonneg_left k (abs_nonneg A)
  rw [← abs_mul] at h1 h3
  rw [Re, abs_mul, show a * b - A * B = (a - A) * b + A * (b - B) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, h3]

/-- The product of binary64 numbers, of a size at least `2^-140`. -/
theorem mul_re {a b : Binary64} {A B e f : ℝ} (fa : Fin64 a) (fb : Fin64 b) (h : Re (val a) A e) (k : Re (val b) B f) (e0 : 0 ≤ e)
    (hs : e + f + e * f ≤ 1 / 2 ^ 20) (l : 1 / 2 ^ 140 ≤ |A * B|) (u : |A * B| ≤ 2 ^ 63) :
    Fin64 (a * b) ∧ Re (val (a * b)) (A * B) (e + f + e * f + 5 / 2 ^ 54) := by
  have m := h.mul k e0
  have s := m.abs_le
  have s1 : (1 + (e + f + e * f)) * |A * B| ≤ (1 + 1 / 2 ^ 20) * |A * B| := mul_le_mul_of_nonneg_right (by linarith only [hs]) (abs_nonneg _)
  obtain ⟨g, v⟩ := mul_ok fa fb (by norm_num [-abs_mul] at u s1 ⊢; linarith only [s, s1, u, abs_nonneg (A * B)])
  refine ⟨g, ?_⟩
  have r := rn_err (val a * val b)
  have t := abs_sub_le (Model.roundAt fmt (val a * val b)) (val a * val b) (A * B)
  rw [Re] at m ⊢
  rw [v]
  norm_num [-abs_mul] at r l s s1 ⊢
  linarith only [r, t, m, s, s1, l]

theorem wq_ok {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (f64w w) ∧ val (f64w w) = q := of_decodes h

/-- Twice a number of `[-1/2, 1/2]`. -/
theorem dbl_ok {f : Binary64} (ff : Fin64 f) (h : |val f| ≤ 1 / 2) : Fin64 (f + f) ∧ |val (f + f)| ≤ 1 ∧ |val (f + f) - 2 * val f| ≤ 1 / 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨g, v⟩ := add_ok ff ff (by rw [abs_le]; constructor <;> norm_num <;> linarith only [h1, h2])
  refine ⟨g, ?_, ?_⟩
  · rw [v, abs_le]
    exact ⟨rn_ge (by have := onGrid_int (-1) (by norm_num); simpa using this) (by linarith only [h1]), rn_le onGrid_one (by linarith only [h2])⟩
  · have r := rn_err (val f + val f)
    have a : |val f + val f| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    rw [v, two_mul]
    refine r.trans ((add_le_add_left (div_le_div_of_nonneg_right a (by positivity)) _).trans (by norm_num))

private theorem ls_eq : ∀ M : List (List ℤ), ls M = l1M M
  | [] => rfl
  | r :: M => by rw [ls, ls_eq M, l1M]

/-- The size of a cell's polynomial. -/
theorem cx_le {sp sq : List (ℕ × ℕ)} {ku o o' b : ℕ} {T : List (BitVec 64)} (h : cxOK sp sq ku T o o' b = true) {t u : ℝ} (ht : |t| ≤ 1)
    (hu : |u| ≤ 1) : |ev2 t u (cwN sp T o ++ cwN sq T o') / 2 ^ 120| ≤ (b : ℝ) := by
  simp only [cxOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)]
  refine ((ev2_le ht hu _).trans ?_)
  rw [ls_eq]; exact_mod_cast h.2

end Mathri.Special.BesselJV.F32
