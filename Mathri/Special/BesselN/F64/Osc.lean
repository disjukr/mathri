/-
`J_n(x)` and `Y_n(x)` in the oscillating region of binary64 (`r = √(x² - n²) ≥ 22.9`, `n²/r³ ≤ .024`), every `n ≥ 2`: the form with the polynomials `pO`, `qO` of `u = 1/r` and `g = n²u³` is
within `2^-64` of the amplitude `√(2u/π)` (`osc_j`, `osc_y`), from the certified residual (`Cert.Osc.res`). The derivative likewise (`osc_dj`, `osc_dy`).
-/
module

public import Mathri.Special.BesselN.OscErr
public import Mathri.Special.BesselN.OscD
public import Mathri.Special.BesselN.F64.Cert.Osc

@[expose] public section

namespace Mathri.Special.BesselN.F64.Osc

open Mathri.Special.BesselJ Mathri.Special.BesselN.F64.Cert.Osc

/-- `u = 1/r` and `g = n²/r³` where the program takes the oscillating form, with room for its rounded test. -/
def Reg (n : ℕ) (x : ℝ) : Prop := uN (n ^ 2) x ≤ 437 / 10000 ∧ gN (n ^ 2) x ≤ 241 / 10000

variable {n : ℕ} {x : ℝ}

private theorem small (hN : (n : ℝ) ^ 2 < x ^ 2) (h : Reg n x) {A : ℝ} (hA : 0 ≤ A) {c : ℝ} (hc : c ≤ 4) :
    c * (1 / 2 ^ 62) * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * A ≤ 1 / 2 ^ 64 * A := by
  refine mul_le_mul_of_nonneg_right ?_ hA
  have a := h.1
  have b := h.2
  have a0 := (uN_pos hN).le
  have b0 := gN_nonneg hN
  have s : uN (n ^ 2) x + gN (n ^ 2) x / 3 ≤ 1 / 16 := by linarith only [a, b]
  have m := mul_le_mul hc s (by positivity) (by norm_num)
  linarith only [m]

private theorem u₀ (h : Reg n x) : uN (n ^ 2) x ≤ 463 * 24 / 250000 := h.1.trans (by norm_num)
private theorem g₀ (h : Reg n x) : gN (n ^ 2) x ≤ 254 * 24 / 250000 := h.2.trans (by norm_num)

/-- **`J_n` in the oscillating region.** -/
theorem osc_j (hn : 2 ≤ n) (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (h : Reg n x) :
    |√(2 / Real.pi) * yO n (-(Real.pi / 4)) pO qO x - sN (jR 0) (jR 1) n x| ≤ 1 / 2 ^ 64 * √(2 / Real.pi * uN (n ^ 2) x) :=
  (BesselN.osc_j hn p₀ q₀ (by norm_num) res (by norm_num) hx hN (u₀ h) (g₀ h)).trans (small hN h (Real.sqrt_nonneg _) (by norm_num))

/-- **`Y_n` in the oscillating region.** -/
theorem osc_y (hn : 2 ≤ n) (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (h : Reg n x) :
    |√(2 / Real.pi) * yO n (-(Real.pi / 4) - Real.pi / 2) pO qO x - sN (yR 0) (yR 1) n x| ≤ 1 / 2 ^ 64 * √(2 / Real.pi * uN (n ^ 2) x) :=
  (BesselN.osc_y hn p₀ q₀ (by norm_num) res (by norm_num) hx hN (u₀ h) (g₀ h)).trans (small hN h (Real.sqrt_nonneg _) (by norm_num))

/-- `x·J_n'`, for the term of the promise. -/
theorem osc_dj (hn : 2 ≤ n) (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (h : Reg n x) :
    |√(2 / Real.pi) * dO n (-(Real.pi / 4)) pO qO x - dN (jR 0) (jR 1) n x| * √(uN (n ^ 2) x) ≤ 1 / 2 ^ 64 * √(2 / Real.pi) :=
  (BesselN.osc_dj hn p₀ q₀ (by norm_num) res (by norm_num) (by norm_num) hx hN (u₀ h) (g₀ h)).trans (small hN h (Real.sqrt_nonneg _) (by norm_num))

/-- `x·Y_n'`. -/
theorem osc_dy (hn : 2 ≤ n) (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (h : Reg n x) :
    |√(2 / Real.pi) * dO n (-(Real.pi / 4) - Real.pi / 2) pO qO x - dN (yR 0) (yR 1) n x| * √(uN (n ^ 2) x) ≤ 1 / 2 ^ 64 * √(2 / Real.pi) :=
  (BesselN.osc_dy hn p₀ q₀ (by norm_num) res (by norm_num) (by norm_num) hx hN (u₀ h) (g₀ h)).trans (small hN h (Real.sqrt_nonneg _) (by norm_num))

end Mathri.Special.BesselN.F64.Osc
