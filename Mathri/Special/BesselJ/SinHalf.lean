/-
A polynomial `S` with `ρ·S(ρ²)` near `sin(2ρ)` for `|ρ| ≤ 4/5` (`snOK`, `snOK_spec`): half the angle keeps the powers of the
scheme below 1. The kernel compares `S` with the Taylor polynomial to degree 17.
-/
module

public import Mathri.Special.Real.PolyIv
import Mathri.Sin.OddPolyApprox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.BesselJ

open Mathri.Poly Finset

/-- `17!·sin(2ρ)/ρ` in `ρ²`, to degree 16 in `ρ`. -/
def tsin : List ℤ := [711374856192000, -474249904128000, 94849980825600, -9033331507200, 501851750400, -18249154560, 467927040,
  -8912896, 131072]

/-- `P/2^K` near `sin(2ρ)/ρ`. -/
def snOK (K : ℕ) (P : List ℤ) (E : ℕ) : Bool :=
  supIv 7 41 41 (add (smul 355687428096000 P) (smul (-(2 ^ K : ℕ)) tsin)) E

theorem sin_tsin (ρ : ℝ) (h : |ρ| ≤ 4 / 5) : |Real.sin (2 * ρ) - ρ * (ev tsin (ρ ^ 2) / 355687428096000)| ≤ |ρ| * (1 / 2 ^ 43) := by
  have hT := Mathri.Real.abs_sin_sub_taylor_le (2 * ρ) (2 * 8 + 2)
  rw [sum_range_succ, Mathri.Kernel.sin_taylor_odd] at hT
  have h0 : iteratedDeriv (2 * 8 + 2) Real.sin 0 = 0 := by
    rw [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    unfold FloatLib.Numerics.Enclosure.sinCoefficient; rw [ite_eq_left (by omega)]; simp
  rw [h0, zero_mul, zero_div, add_zero] at hT
  have e : ∑ j ∈ range (8 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * (2 * ρ) ^ (2 * j + 1) =
      ρ * (ev tsin (ρ ^ 2) / 355687428096000) := by
    simp only [sum_range_succ, sum_range_zero, tsin, ev, Nat.factorial]
    push_cast; ring
  rw [e] at hT
  refine hT.trans ?_
  rw [show 2 * 8 + 2 + 1 = 18 + 1 from rfl, pow_succ, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h1 : (2 * |ρ|) ^ 18 ≤ (8 / 5) ^ 18 := pow_le_pow_left₀ (by positivity) (by linarith only [h]) 18
  have h2 : (0 : ℝ) < ((18 + 1).factorial : ℕ) := by positivity
  rw [div_le_iff₀ h2]
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * |ρ|)
  refine h3.trans ?_
  have h4 : (8 / 5 : ℝ) ^ 18 * 2 ≤ 1 / 2 ^ 43 * ((18 + 1).factorial : ℕ) := by norm_num [Nat.factorial]
  have := mul_le_mul_of_nonneg_right h4 (abs_nonneg ρ)
  linarith only [this]

theorem snOK_spec {K : ℕ} {P : List ℤ} {E : ℕ} (hk : snOK K P E = true) {ρ : ℝ} (h : |ρ| ≤ 4 / 5) :
    |ρ * (ev P (ρ ^ 2) / 2 ^ K) - Real.sin (2 * ρ)| ≤ |ρ| * (E / (355687428096000 * 2 ^ K) + 1 / 2 ^ 43) := by
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have h2 : ρ ^ 2 ≤ 16 / 25 := by
    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg ρ) h 2; norm_num at this ⊢; exact this
  have k := supIv_spec hk (t := ρ ^ 2) (by push_cast; norm_num; positivity) (by push_cast; norm_num; linarith only [h2])
  rw [ev_add, ev_smul, ev_smul] at k
  have s := sin_tsin ρ h
  have e1 : |ρ * (ev P (ρ ^ 2) / 2 ^ K) - ρ * (ev tsin (ρ ^ 2) / 355687428096000)| ≤ |ρ| * (E / (355687428096000 * 2 ^ K)) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 355687428096000 * 2 ^ K), ← abs_mul]
    refine le_trans (le_of_eq ?_) k
    congr 1; push_cast; field_simp; ring
  have t := abs_sub_le (ρ * (ev P (ρ ^ 2) / 2 ^ K)) (ρ * (ev tsin (ρ ^ 2) / 355687428096000)) (Real.sin (2 * ρ))
  rw [abs_sub_comm (ρ * (ev tsin (ρ ^ 2) / 355687428096000))] at t
  linarith only [t, e1, s]

end Mathri.Special.BesselJ
