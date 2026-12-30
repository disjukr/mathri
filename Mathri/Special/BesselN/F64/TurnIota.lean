/-
`ι = 2^(1/3)/(κ'·√π)`, the scale of the rows near `x = n`, and `isp/2^90`, by which the rows were made (`iota_near`).
-/
module

public import Mathri.Special.BesselN.F64.TurnTab
public import Mathri.Special.BesselN.F64.FitAir
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Real (piLo270 piHi270 piLo270_lt lt_piHi270)

noncomputable def iota : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) / (κ' * √Real.pi)

private theorem κ'_pos : 0 < κ' := lt_of_lt_of_le (by norm_num) κ'_ge

theorem iota_pos : 0 < iota := by
  have := κ'_pos; have := Real.pi_pos
  unfold iota; positivity

theorem iota_cube : (iota * κ') ^ 3 * √Real.pi ^ 3 = 2 := by
  have h := κ'_pos.ne'
  have s := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [iota, ← mul_pow, show (2 : ℝ) ^ ((1 : ℝ) / 3) / (κ' * √Real.pi) * κ' * √Real.pi = (2 : ℝ) ^ ((1 : ℝ) / 3) by field_simp,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem num : (1 - 1 / 2 ^ 88 : ℚ) ^ 6 * 4 ≤ (isp / 2 ^ 90 : ℚ) ^ 6 * (kap / 2 ^ 100) ^ 6 * piLo270 ^ 3 ∧
    (isp / 2 ^ 90 : ℚ) ^ 6 * (kap / 2 ^ 100) ^ 6 * piHi270 ^ 3 ≤ (1 + 1 / 2 ^ 88 : ℚ) ^ 6 * 4 := by decide +kernel

theorem iota_near : |isp / 2 ^ 90 - iota| ≤ iota / 2 ^ 87 := by
  have i0 := iota_pos
  have k := κ'_pos
  have p0 := Real.pi_pos
  have e : iota ^ 6 * κ' ^ 6 * Real.pi ^ 3 = 4 := by
    have h := iota_cube
    have s := Real.sq_sqrt p0.le
    calc _ = ((iota * κ') ^ 3) ^ 2 * (√Real.pi ^ 2) ^ 3 := by rw [s]; ring
      _ = ((iota * κ') ^ 3 * √Real.pi ^ 3) ^ 2 := by ring
      _ = 4 := by rw [h]; norm_num
  have q0 : (0 : ℝ) < isp / 2 ^ 90 := by rw [isp]; norm_num
  have h1 := (Rat.cast_le (K := ℝ)).2 num.1
  have h2 := (Rat.cast_le (K := ℝ)).2 num.2
  push_cast at h1 h2
  rw [show (kap : ℝ) / 2 ^ 100 = κ' from rfl] at h1 h2
  have l0 : (0 : ℝ) < piLo270 := by exact_mod_cast (by decide +kernel : (0 : ℚ) < piLo270)
  have a1 := pow_le_pow_left₀ l0.le piLo270_lt.le 3
  have a2 := pow_le_pow_left₀ p0.le lt_piHi270.le 3
  have c : 0 < (isp / 2 ^ 90 : ℝ) ^ 6 * κ' ^ 6 := by positivity
  have h1 := h1.trans (mul_le_mul_of_nonneg_left a1 c.le)
  have h2 := (mul_le_mul_of_nonneg_left a2 c.le).trans h2
  have d : 0 < κ' ^ 6 * Real.pi ^ 3 := by positivity
  have l : iota * (1 - 1 / 2 ^ 88) ≤ isp / 2 ^ 90 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) q0.le (le_of_mul_le_mul_right ?_ d)
    calc _ = (1 - 1 / 2 ^ 88) ^ 6 * (iota ^ 6 * κ' ^ 6 * Real.pi ^ 3) := by ring
      _ ≤ _ := by rw [e]; linarith only [h1]
  have u : isp / 2 ^ 90 ≤ iota * (1 + 1 / 2 ^ 88) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) (le_of_mul_le_mul_right ?_ d)
    calc _ ≤ (1 + 1 / 2 ^ 88) ^ 6 * (iota ^ 6 * κ' ^ 6 * Real.pi ^ 3) := by rw [e]; linarith only [h2]
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith only [l, u, i0]

end Mathri.Special.BesselN.F64
