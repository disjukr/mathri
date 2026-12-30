/-
The check of the polynomial of the arctangent of the oscillating region (`Mathri.Special.BesselN.F64.OscAtan`) against the series, by cells of `z` (`atOK`).
-/
module

public import Mathri.Special.BesselN.F64.SmallCell
public import Mathri.Special.BesselN.F64.ProgData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta FloatLib.Floats

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

/-- The polynomial of the program. -/
noncomputable def pA (z : ℝ) : ℝ := rv 0 ProgData.at_ z

/-- `s·(-1)^i/(2(k+i)+1)` in units of `2^-100`, `m` of them. -/
def aL : ℤ → ℕ → ℕ → List ℤ
  | _, _, 0 => []
  | s, k, m + 1 => s * (2 ^ 100 / (2 * (k : ℤ) + 1)) :: aL (-s) (k + 1) m

/-- `2^220` times the difference. -/
def atL : List ℤ := add (smul (2 ^ 100) (mrg 0 (ProgData.at_.map (wz 120)))) (smul (-2 ^ 120) (aL (-1) 3 41))

/-- The difference is at most `3·2^-58` for `z` within `100/4799` of `p/4799`. -/
def atOK (p : ℤ) : Bool := force atL fun f => forceZ (3 * 2 ^ 62 * 4799 ^ 41 * 2 ^ 100) fun B => cmpF 4799 p 6400 f fun g => tilesT 12 6 64 g B (-1) 1 [1]

private theorem at_len : atL.length = 41 := by decide +kernel
private theorem at_words : wordsOK 120 ProgData.at_ (ProgData.at_.map (wz 120)) = true := by decide +kernel

theorem atOK_spec {p : ℤ} (h : atOK p = true) {z : ℝ} (h0 : p - 100 ≤ 4799 * z) (h1 : 4799 * z ≤ p + 100) :
    |pA z - ev (aL (-1) 3 41) z / 2 ^ 100| ≤ 3 / 2 ^ 58 := by
  simp only [atOK, force_eq, forceZ_eq, cmpF_eq] at h
  have t := tilesT_spec h (by norm_num) (x := (4799 * z - p) / 6400) (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1])
  rw [cmp_ev (by norm_num), at_len, atL, ev_add, ev_smul, ev_smul, mrg_ev 0 at_words] at t
  rw [show ((p : ℝ) + (6400 : ℤ) * ((4799 * z - p) / 6400)) / (4799 : ℤ) = z by push_cast; field_simp; ring] at t
  change |_ * ((2 ^ 100 : ℤ) * (2 ^ 120 * pA z) + _)| ≤ _ at t
  push_cast at t
  have c : (0 : ℝ) < 4799 ^ 41 := by positivity
  rw [abs_mul, abs_of_pos c] at t
  have t := le_of_mul_le_mul_left (t.trans_eq (by ring : _ = (4799 : ℝ) ^ 41 * (3 * 2 ^ 62 * 2 ^ 100))) c
  have e : pA z - ev (aL (-1) 3 41) z / 2 ^ 100 = (2 ^ 100 * (2 ^ 120 * pA z) + -2 ^ 120 * ev (aL (-1) 3 41) z) * (1 / 2 ^ 220) := by field_simp; ring
  have t : |(2 ^ 100 * (2 ^ 120 * pA z) + -2 ^ 120 * ev (aL (-1) 3 41) z : ℝ)| ≤ 3 * 2 ^ 62 * 2 ^ 100 :=
    (le_of_eq (congrArg _ (by norm_num))).trans t
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 220)]
  exact (mul_le_mul_of_nonneg_right t (by positivity)).trans (by norm_num)

end Mathri.Special.BesselN.F64
