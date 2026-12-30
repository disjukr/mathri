/-
The small form with its table: `1 - I` and `I` within `26/5·2^-53` (`smW_ln`, `smI_ln`).
-/
module

public import Mathri.Special.BetaincReg.F64.LnF
public import Mathri.Special.BetaincReg.F64.Small
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics
open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.BetaincReg FloatLib.Floats

variable {A y : ℝ} {B n : Binary64} {lS h : Pair}

theorem smX_ln (b : Bool) (hs : Sm A (val B) y) (fB : Fin64 B) (hB : 1 / 2 ^ 780 ≤ val B) (fn : Fin64 n) (n0 : 0 ≤ val n)
    (hn : |val n - 1 / (A + (val B - 1) / 2) ^ 2| ≤ 1 / 2 ^ 56)
    (h1 : Da (1 / 2 ^ 70) lS (Real.logb 2 ((A + (val B - 1) / 2) * y))) (l1 : |Real.logb 2 ((A + (val B - 1) / 2) * y)| ≤ 2 ^ 11) :
    SmX A (val B) y (171 / 100 / 2 ^ 53) (smX b lS (lnF b B n) B) := by
  obtain ⟨l2, l3⟩ := lnF_spec b hs.a8 fB hs.b0 hs.b1 fn n0 hn
  obtain ⟨o, k, g⟩ := smX_spec b hs fB hB h1 l2 l1 (l3.trans (by norm_num)) (by norm_num)
  exact ⟨o, k.trans (mul_le_mul_of_nonneg_left (by norm_num) hs.b0.le), g⟩

/-- `1 - I`. -/
theorem smW_ln (b : Bool) (hs : Sm A (val B) y) (hB : 1 / 2 ^ 780 ≤ val B) {x : Pair} (hx : SmX A (val B) y (171 / 100 / 2 ^ 53) x)
    (hh : Da (69 / 100 / 2 ^ 53 * val B) h (val B * smH A (val B) y 16)) :
    Da (26 / 5 / 2 ^ 53 * (1 - betainc (val B) A y)) (smW b x h) (1 - betainc (val B) A y) :=
  (smW_spec b hs hB hx (by norm_num) hh).1.mono (mul_le_mul_of_nonneg_right (by norm_num) (by
    have T0 := sm_T hs
    have : 0 ≤ val B * tT (val B) A y := by
      have := ProbabilityTheory.beta_pos hs.b0 (by linarith only [hs.a8] : 0 < A)
      exact mul_nonneg hs.b0.le (div_nonneg (Real.rpow_nonneg hs.y0.le _) (mul_nonneg hs.b0.le this.le))
    linarith only [T0, this]))

/-- `1 - I`, against `I`. -/
theorem smW_co (b : Bool) (hs : Sm A (val B) y) (hB : 1 / 2 ^ 780 ≤ val B) {x : Pair} (hx : SmX A (val B) y (171 / 100 / 2 ^ 53) x)
    (hh : Da (69 / 100 / 2 ^ 53 * val B) h (val B * smH A (val B) y 16)) (hX : -29 ≤ val x.1 + val x.2) (y1 : y ≤ 1) :
    |val (smW b x h).1 + val (smW b x h).2 - (1 - betainc (val B) A y)| ≤ 26 / 5 / 2 ^ 53 * betainc (val B) A y :=
  ((smW_spec b hs hB hx (by norm_num) hh).2 hX).trans (mul_le_mul_of_nonneg_right (by norm_num) (betainc_nonneg hs.b0 (by linarith only [hs.a8]) hs.y0.le y1))

/-- `I`, `2^K` apart. -/
theorem smI_ln (b : Bool) (hs : Sm A (val B) y) {x : Pair} (hx : SmX A (val B) y (171 / 100 / 2 ^ 53) x) (hX : -1900 ≤ val x.1 + val x.2)
    (hh : Da (69 / 100 / 2 ^ 53 * val B) h (val B * smH A (val B) y 16)) :
    ∃ K : ℤ, ((smI b x h).2.2.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1 ∧
      1 / 8 ≤ betainc (val B) A y / 2 ^ K ∧ betainc (val B) A y / 2 ^ K ≤ 5 ∧
      Da (26 / 5 / 2 ^ 53 * (betainc (val B) A y / 2 ^ K)) ((smI b x h).1, (smI b x h).2.1) (betainc (val B) A y / 2 ^ K) := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := smI_spec b hs hx hX (by norm_num) hh
  exact ⟨K, k1, k2, k3, k4, k5, k6.mono (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [k4]))⟩

end Mathri.Special.BetaincReg.F64
