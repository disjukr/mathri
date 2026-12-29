/-
Steps shared by the proofs of the two kernels of `sinmx` up to `|x| = 2`: the constants, one operation with its
error, and the sizes of `x²` and `|x|³` against the absolute part of a rounding error.
-/
module

public import Mathri.F64.Exact
public import Mathri.F64.Err
public import Mathri.Special.Sinmx.Data
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

theorem err (v : ℝ) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 53 * |v| + η := by
  have h := roundAt_err v
  rwa [show u = 1 / 2 ^ 53 by norm_num [u]] at h

theorem o_fma {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 64) : Fin64 (ExecFloat.Binary.fma a b c) ∧
      val (ExecFloat.Binary.fma a b c) = Model.roundAt fmt (val a * val b + val c) := by
  have f := fma_fin fa fb fc (big64 h); exact ⟨f, fma_val f⟩

/-- A rounded value of a bounded one, roughly. -/
theorem rn_bd {v B : ℝ} (h : |v| ≤ B) : |Model.roundAt fmt v| ≤ 2 * B + 1 := by
  have a := abs_le_of_sub (err v)
  have b : η ≤ 1 / 2 ^ 200 := η_le
  have c := abs_nonneg v
  norm_num at a b ⊢; linarith only [a, b, c, h]

theorem c0h_spec : Fin64 (d64 wC0h) ∧ -(17 / 100) ≤ val (d64 wC0h) ∧ val (d64 wC0h) ≤ -(16 / 100) := by
  obtain ⟨f, v⟩ := of_decodes qC0h_ok
  refine ⟨f, ?_, ?_⟩ <;> rw [v] <;> unfold qC0h <;> norm_num

theorem c0l_spec : Fin64 (d64 wC0l) ∧ |val (d64 wC0l)| ≤ 1 / 2 ^ 56 := by
  obtain ⟨f, v⟩ := of_decodes qC0l_ok
  refine ⟨f, ?_⟩
  rw [v]; unfold qC0l; norm_num [abs_le]

theorem c1_spec : Fin64 (d64 wC1) ∧ 0 ≤ val (d64 wC1) ∧ val (d64 wC1) ≤ 84 / 10000 := by
  obtain ⟨f, v⟩ := of_decodes qC1_ok
  refine ⟨f, ?_, ?_⟩ <;> rw [v] <;> unfold qC1 <;> norm_num

/-- `2^e` against `2^f`, `e ≤ f`. -/
theorem zp {e f : ℤ} (h : e ≤ f) : (2 : ℝ) ^ e ≤ 2 ^ f := zpow_le_zpow_right₀ (by norm_num) h

/-- The sizes for `2^-330 ≤ |x| ≤ 2`. -/
theorem sizes {X : ℝ} (h1 : (2 : ℝ) ^ (-330 : ℤ) ≤ |X|) (h2 : |X| ≤ 2) :
    (2 : ℝ) ^ (-660 : ℤ) ≤ X * X ∧ X * X ≤ 4 ∧ η ≤ 1 / 2 ^ 150 ∧ η ≤ 1 / 2 ^ 70 * (X * X) ∧
      η ≤ 1 / 2 ^ 70 * (|X| * (X * X)) := by
  have e0 : X * X = |X| * |X| := (abs_mul_abs_self X).symm
  have p := two_zpow_pos (-330)
  have a : (2 : ℝ) ^ (-660 : ℤ) ≤ X * X := by
    rw [e0, show (-660 : ℤ) = -330 + -330 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul h1 h1 p.le (abs_nonneg _)
  have b : (2 : ℝ) ^ (-990 : ℤ) ≤ |X| * (X * X) := by
    rw [show (-990 : ℤ) = -330 + -660 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul h1 a (two_zpow_pos _).le (abs_nonneg _)
  have k : ∀ {e : ℤ} {v : ℝ}, -1005 ≤ e → (2 : ℝ) ^ e ≤ v → η ≤ 1 / 2 ^ 70 * v := fun {e v} he hv => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zp (by omega)
  refine ⟨a, ?_, ?_, k (by norm_num) a, k (by norm_num) b⟩
  · rw [e0]; exact (mul_le_mul h2 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) by norm_num]; exact zp (by norm_num)

end Mathri.Special.Sinmx.F64
