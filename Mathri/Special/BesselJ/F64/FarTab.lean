/-
The table of `sin(iπ/128)` and `cos(iπ/128)` for `farKer`: its entries as `TabOK` needs them (`tab_ok`), and the least sine (`sin_low`).
-/
module

public import Mathri.Special.BesselJ.F64.FarKer
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.Sin Mathri.F64 FloatLib.Floats

/-- The word `c` of the row `i`. -/
def scF (i c : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (Mathri.Sin.F64.TableData.T.ws.getD (4 * i + c) 0).toNat

theorem tab_ok {i : ℕ} (hi : i < 256) :
    TabOK (scF i 0) (scF i 1) (scF i 2) (scF i 3) (Real.sin (i * Real.pi / 128)) (Real.cos (i * Real.pi / 128)) := by
  obtain ⟨⟨f0, f1, f2, f3⟩, s, c⟩ := d1Tab_spec Mathri.Sin.F64.TableData.T_ok hi
  obtain ⟨-, v0⟩ := Mathri.Sin.F64.TableData.T.decodes_all Mathri.Sin.F64.TableData.T_ok (n := 4 * i + 0) (by omega)
  obtain ⟨-, v1⟩ := Mathri.Sin.F64.TableData.T.decodes_all Mathri.Sin.F64.TableData.T_ok (n := 4 * i + 1) (by omega)
  obtain ⟨-, v2⟩ := Mathri.Sin.F64.TableData.T.decodes_all Mathri.Sin.F64.TableData.T_ok (n := 4 * i + 2) (by omega)
  obtain ⟨-, v3⟩ := Mathri.Sin.F64.TableData.T.decodes_all Mathri.Sin.F64.TableData.T_ok (n := 4 * i + 3) (by omega)
  obtain ⟨e1, e2⟩ := D1Tab.entriesCR Mathri.Sin.F64.TableData.T_ok d1TabCR_ok hi
  refine ⟨f0, f1, f2, f3, s, c, ?_, ?_⟩
  · unfold scF; rw [v0, v1]; exact e1
  · unfold scF; rw [v2, v3]; exact e2

/-- Away from the multiples of `π` the sine is at least `1/41`. -/
theorem sin_low {k : ℤ} (hk : k % 128 ≠ 0) : 1 / 41 ≤ |Real.sin (k * Real.pi / 128)| := by
  have p0 := Real.pi_pos
  have p1 := Real.pi_gt_d20
  have base : ∀ m : ℕ, 1 ≤ m → m ≤ 127 → 1 / 41 ≤ Real.sin (m * Real.pi / 128) := by
    have low : ∀ t : ℝ, Real.pi / 128 ≤ t → t ≤ Real.pi / 2 → 1 / 41 ≤ Real.sin t := by
      intro t h1 h2
      have a := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.pi / 128) (y := t) (by linarith only [p0]) h2 h1
      have p2 := Real.pi_lt_d2
      have b := Real.sin_gt_sub_cube (x := Real.pi / 128) (by positivity)
      have c : (Real.pi / 128) ^ 3 ≤ (1 / 40) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [p2]) 3
      norm_num at a b c ⊢; linarith only [a, b, c, p1]
    intro m m1 m2
    have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have m2' : (m : ℝ) ≤ 127 := by exact_mod_cast m2
    have q1 := mul_le_mul_of_nonneg_right m1' p0.le
    have q2 := mul_le_mul_of_nonneg_right m2' p0.le
    rcases le_total ((m : ℝ) * Real.pi / 128) (Real.pi / 2) with h | h
    · exact low _ (by linarith only [q1]) h
    · rw [← Real.sin_pi_sub]; exact low _ (by linarith only [q2]) (by linarith only [h])
  have hm : 1 ≤ (k % 128).toNat ∧ (k % 128).toNat ≤ 127 := by omega
  have e : (k : ℝ) * Real.pi / 128 = ((k % 128).toNat : ℕ) * Real.pi / 128 + (k / 128 : ℤ) * Real.pi := by
    have : (k : ℝ) = ((k % 128).toNat : ℕ) + 128 * (k / 128 : ℤ) := by
      have h : k = ((k % 128).toNat : ℤ) + 128 * (k / 128) := by omega
      exact_mod_cast h
    rw [this]
    have h' : ((((k % 128).toNat : ℕ) : ℝ) + 128 * (k / 128 : ℤ)) = k := this.symm
    rw [h']; nth_rewrite 1 [this]; ring
  rw [e, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact (base _ hm.1 hm.2).trans (le_abs_self _)

end Mathri.Special.BesselJ.F64
