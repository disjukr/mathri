/-
**The density** `D = x^a·(1-x)^b/B(a, b)` by one exponential (`dn_fac`). Each of the three `Γ` is taken by Stirling's formula from `8` on, by
`Γ(1+z)/z` below. The large parts of the exponents of Stirling's formula go into the logarithms: `a·log(x·r/a)` for `a ≥ 8`.
-/
module

public import Mathri.Special.BetaincReg.Cmp
public import Mathri.Special.GammaInc.GStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Special.GammaInc (lnG)

/-- `1/Γ(z) = nz c z·√(rz c z)·exp(z - z·log z)` (`c`, for a large `z`) or `nz c z`. -/
noncomputable def nz (c : Bool) (z : ℝ) : ℝ := if c then Real.exp (-lnG z) else z / Real.Gamma (1 + z)
noncomputable def rz (c : Bool) (z : ℝ) : ℝ := if c then z / (2 * Real.pi) else 1
/-- `z` or `1`. -/
noncomputable def oz (c : Bool) (z : ℝ) : ℝ := if c then z else 1
/-- The argument of the logarithm and the rest of the exponent. -/
noncomputable def hzz (c d : Bool) (a r x : ℝ) : ℝ := x * oz d r / oz c a
noncomputable def ez (c d e : Bool) (a b : ℝ) : ℝ := if e then (if c then 0 else -a) + (if d then 0 else -b) else 0

section
variable {a b x z : ℝ}

theorem oz_pos {c : Bool} (h : 0 < z) : 0 < oz c z := by unfold oz; split <;> [exact h; exact one_pos]
theorem rz_pos {c : Bool} (h : 0 < z) : 0 < rz c z := by unfold rz; split <;> positivity
theorem nz_pos {c : Bool} (h : 0 < z) : 0 < nz c z := by
  unfold nz; split
  · exact Real.exp_pos _
  · exact div_pos h (Real.Gamma_pos_of_pos (by linarith only [h]))

theorem inv_gam (c : Bool) (h : 0 < z) : (Real.Gamma z)⁻¹ = nz c z * √(rz c z) * Real.exp (if c then z - z * Real.log z else 0) := by
  have g := Real.Gamma_pos_of_pos h
  unfold nz rz
  split
  · have p := Real.pi_pos
    have s : √(z / (2 * Real.pi)) = Real.exp (Real.log (z / (2 * Real.pi)) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    rw [s, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log (inv_pos.2 g), Real.log_inv, Real.log_div h.ne' (by positivity)]
    congr 1
    unfold lnG Mathri.Real.stirMain
    ring
  · rw [Real.exp_zero, Real.sqrt_one, add_comm 1 z, Real.Gamma_add_one h.ne']; field_simp

/-- **The density.** -/
theorem dn_fac {c d e : Bool} (hc : c = true → e = true) (hd : d = true → e = true) (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : dn a b x =
    nz c a * nz d b / nz e (a + b) * √(rz c a * rz d b / rz e (a + b)) *
      Real.exp (a * Real.log (hzz c e a (a + b) x) + b * Real.log (hzz d e b (a + b) (1 - x)) + ez c d e a b) := by
  have r0 : 0 < a + b := by positivity
  have y0 : 0 < 1 - x := by linarith only [h1]
  have ga := inv_gam c ha
  have gb := inv_gam d hb
  have gr := inv_gam e r0
  have dE : dn a b x = x ^ a * (1 - x) ^ b * ((Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹ / (Real.Gamma (a + b))⁻¹) := by
    have := Real.Gamma_pos_of_pos ha
    have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos r0
    unfold dn ProbabilityTheory.beta; field_simp
  have nr := nz_pos (c := e) r0
  have sr := Real.sqrt_pos.2 (rz_pos (c := e) r0)
  rw [dE, ga, gb, gr, Real.sqrt_div (mul_pos (rz_pos (c := c) ha) (rz_pos (c := d) hb)).le, Real.sqrt_mul (rz_pos (c := c) ha).le, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos y0]
  have l1 : Real.log (hzz c e a (a + b) x) = Real.log x + Real.log (oz e (a + b)) - Real.log (oz c a) := by
    rw [hzz, Real.log_div (mul_pos h0 (oz_pos (c := e) r0)).ne' (oz_pos (c := c) ha).ne', Real.log_mul h0.ne' (oz_pos (c := e) r0).ne']
  have l2 : Real.log (hzz d e b (a + b) (1 - x)) = Real.log (1 - x) + Real.log (oz e (a + b)) - Real.log (oz d b) := by
    rw [hzz, Real.log_div (mul_pos y0 (oz_pos (c := e) r0)).ne' (oz_pos (c := d) hb).ne', Real.log_mul y0.ne' (oz_pos (c := e) r0).ne']
  have E : a * Real.log (hzz c e a (a + b) x) + b * Real.log (hzz d e b (a + b) (1 - x)) + ez c d e a b =
      Real.log x * a + Real.log (1 - x) * b + (if c then a - a * Real.log a else 0) + (if d then b - b * Real.log b else 0) -
        (if e then a + b - (a + b) * Real.log (a + b) else 0) := by
    rw [l1, l2]
    unfold oz ez
    cases c <;> cases d <;> cases e <;> simp at hc hd ⊢ <;> ring
  rw [E, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add]
  field_simp
end

end Mathri.Special.BetaincReg
