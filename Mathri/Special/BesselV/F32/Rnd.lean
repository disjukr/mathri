/-
`a·b + c` with FMA or without, relatively to a bound of the terms that may be tiny (`mar_ok`).
-/
module

public import Mathri.Special.BesselK.F32.Small
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem eta_le {V : ℝ} (h : 1 / 2 ^ 870 ≤ V) : η ≤ 1 / 2 ^ 100 * V := by
  have : η = 1 / 2 ^ 205 * (1 / 2 ^ 870) := by unfold η; rw [div_mul_div_comm, ← pow_add, one_mul, one_div, ← zpow_natCast, ← zpow_neg]; rfl
  rw [this]; exact mul_le_mul (by norm_num) h (by positivity) (by positivity)

theorem mar_ok (fma : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {M : ℝ}
    (h : |val a * val b| + |val c| ≤ M) (h1 : 1 / 2 ^ 870 ≤ M) (hM : M ≤ 2 ^ 900) : Fin64 (maM .nearest fma a b c) ∧
      |val (maM .nearest fma a b c) - (val a * val b + val c)| ≤ 1 / 2 ^ 51 * M := by
  have hb : (4 : ℝ) * 2 ^ 900 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e0 := eta_le h1
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) h1
  have c0 := abs_nonneg (val c)
  have p0 := abs_nonneg (val a * val b)
  cases fma with
  | true =>
    have hz := abs_add_le (val a * val b) (val c)
    have f := fma_fin fa fb fc (by linarith only [hz, h, hM, hb, M0])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val f]
    refine (roundAt_err _).trans ?_
    rw [u_eq]; linarith only [hz, h, e0, M0]
  | false =>
    have f1 := mul_fin fa fb (by linarith only [h, hM, hb, M0, c0])
    have e1 := roundAt_err (val a * val b)
    rw [← mul_val f1, u_eq] at e1
    have k1 := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
    have k2 := abs_add_le (val (a * b)) (val c)
    have f2 := add_fin f1 fc (by linarith only [k1, k2, e1, e0, h, hM, hb, c0, p0, M0])
    refine ⟨f2, ?_⟩
    change |val (a * b + c) - _| ≤ _
    have e2 := roundAt_err (val (a * b) + val c)
    rw [← add_val f2, u_eq] at e2
    have t := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at t
    linarith only [t, e1, e2, k1, k2, h, e0, c0, p0, M0]

end Mathri.Special.BesselV.F32
