/-
`U = D/a` from the scaled numbers `d·s` and `a·s` of the program (`lowU`), as `eph_spec` wants it: relatively, or within a `δ` that is nothing
against `1/|D|` where the quotient is near the underflow.
-/
module

public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {ds : Pair} {as : Binary64} {D D1 a s : ℝ}

theorem lowU (b : Bool) (hds : Dw 0 ds D1) (fa : Fin64 as) (va : val as = a * s) (s0 : 1 / 2 ^ 400 ≤ s) (a0 : 8 ≤ a) (a1 : a * s ≤ 2 ^ 624)
    (e1 : |D1 - D * s| ≤ (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s + 1 / 2 ^ 1000) (hD : |D| ≤ 2 ^ 601) (s1 : s ≤ 1) :
    ∃ U0 δ, Dw 0 (pDivN b ds (as, d64 0)) U0 ∧ 0 ≤ δ ∧ δ ≤ 1 / 2 ^ 400 ∧ |D| * δ ≤ 1 / 2 ^ 230 ∧
      |U0 - D / a| ≤ 1 / 2 ^ 91 * |D / a| + 3 / 2 ^ 109 / a + δ := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have ap : 0 < a := by linarith only [a0]
  have yp : 0 < a * s := mul_pos ap sp
  have y0 : 1 / 2 ^ 397 ≤ a * s := by
    have := mul_le_mul a0 s0 (by positivity) ap.le
    exact le_trans (by norm_num) this
  have hq := (Dw.single fa d64_zero.1 d64_zero.2).1
  rw [va] at hq
  have ay : |a * s| = a * s := abs_of_pos yp
  have D0 := abs_nonneg D
  -- `D1/(a s)` against `D/a`
  have q1 : |D1 / (a * s) - D / a| ≤ 1 / 2 ^ 100 * |D / a| + 1 / 2 ^ 108 / a + 1 / 2 ^ 1000 / (a * s) := by
    rw [show D1 / (a * s) - D / a = (D1 - D * s) / (a * s) by field_simp, abs_div, ay, div_le_iff₀ yp, abs_div, abs_of_pos ap]
    refine e1.trans (le_of_eq ?_)
    field_simp
  have uD : |D1| ≤ 2 ^ 602 := by
    have t := abs_add_le (D1 - D * s) (D * s)
    rw [sub_add_cancel, abs_mul, abs_of_pos sp] at t
    have t1 := mul_le_mul hD s1 sp.le (by positivity)
    have t2 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 1 / 2 ^ 100 * |D| + 1 / 2 ^ 108 by positivity)
    norm_num at t e1 t1 t2 hD ⊢; linarith only [t, e1, t1, t2, hD]
  have X1 : |D1| ≤ 2 ^ 890 := uD.trans (by norm_num)
  have rY : Rg (a * s) := ⟨by rw [ay]; exact le_trans (by norm_num) y0, by rw [ay]; exact a1.trans (by norm_num)⟩
  have i0 : 0 ≤ 1 / 2 ^ 108 / a := by positivity
  have x0 := abs_nonneg (D / a)
  obtain ⟨U1, hU1⟩ : ∃ U1, U1 = D1 / (a * s) := ⟨_, rfl⟩
  have aU : |U1| = |D1| / (a * s) := by rw [hU1, abs_div, ay]
  rw [← hU1] at q1
  have uU : |D / a| ≤ 2 ^ 598 := by
    rw [abs_div, abs_of_pos ap, div_le_iff₀ ap]
    have := mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 2 ^ 598)
    norm_num at this hD ⊢; linarith only [this, hD]
  have i1 : 1 / 2 ^ 108 / a ≤ 1 := (div_le_self (by positivity) (by linarith only [a0])).trans (by norm_num)
  have i2 : 1 / 2 ^ 1000 / (a * s) ≤ 1 / 2 ^ 603 := by
    rw [div_le_iff₀ yp]
    have := mul_le_mul_of_nonneg_left y0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 603)
    have e : (1 : ℝ) / 2 ^ 603 * (1 / 2 ^ 397) = 1 / 2 ^ 1000 := by norm_num
    linarith only [this, e]
  have t := abs_add_le (U1 - D / a) (D / a)
  rw [sub_add_cancel] at t
  have r : |U1| ≤ 2 ^ 600 := by
    norm_num at t q1 i1 i2 uU ⊢; linarith only [t, q1, i1, i2, uU]
  -- the quotient `Z` of the program near `U1`, and the rest
  have fin : ∀ {G Z : ℝ}, |Z - U1| ≤ 6 / 2 ^ 100 * |U1| + G → |Z - D / a| ≤ 1 / 2 ^ 92 * |D / a| + 5 / 4 / 2 ^ 108 / a + (G + 2 * (1 / 2 ^ 1000 / (a * s))) :=
    fun {G Z} h => by
      have := (abs_sub_le Z U1 (D / a)).trans (add_le_add h q1)
      rw [show 5 / 4 / 2 ^ 108 / a = 5 / 4 * (1 / 2 ^ 108 / a) by ring]
      have n : 0 ≤ 1 / 2 ^ 1000 / (a * s) := by positivity
      norm_num at this t q1 i0 n ⊢; linarith only [this, t, q1, i0, x0, n]
  by_cases c : 1 / 2 ^ 890 ≤ |D1| ∧ 1 / 2 ^ 890 ≤ |U1|
  · -- all relative
    have h := (Dw.div b hds hq (by norm_num) (by norm_num) le_rfl le_rfl ⟨c.1, X1⟩ rY (by rw [← hU1]; exact ⟨c.2, r.trans (by norm_num)⟩)).1
    rw [← hU1] at h
    refine ⟨_, 0, h.self, le_rfl, by positivity, by rw [mul_zero]; positivity, ?_⟩
    have k := fin (G := 0) (h.err.trans (by norm_num))
    refine k.trans ?_
    have w : 1 / 2 ^ 1000 / (a * s) ≤ 1 / 2 ^ 110 * |U1| := by
      rw [aU, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ yp.le
      have := mul_le_mul_of_nonneg_left c.1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 110)
      have e : (1 : ℝ) / 2 ^ 110 * (1 / 2 ^ 890) = 1 / 2 ^ 1000 := by norm_num
      linarith only [this, e]
    rw [show 5 / 4 / 2 ^ 108 / a = 5 / 4 * (1 / 2 ^ 108 / a) by ring, show 3 / 2 ^ 109 / a = 3 / 2 * (1 / 2 ^ 108 / a) by ring]
    norm_num at w t q1 i0 ⊢; linarith only [w, t, q1, i0, x0]
  · -- near the underflow
    obtain ⟨M, hM⟩ : ∃ M, M = max 1 (a * s) := ⟨_, rfl⟩
    have M1 : 1 ≤ M := hM ▸ le_max_left _ _
    have M2 : a * s ≤ M := hM ▸ le_max_right _ _
    have M3 : M ≤ 2 ^ 624 := by rw [hM]; exact max_le (by norm_num) a1
    have small : |U1| ≤ 1 := by
      rw [not_and_or, not_le, not_le] at c
      rcases c with c | c
      · rw [aU, div_le_one yp]; exact c.le.trans (le_trans (by norm_num) y0)
      · exact c.le.trans (by norm_num)
    have h := pDivN_any b hds hq M1 (M3.trans (by norm_num)) rY.lo (by rw [ay]; exact M2) (by rw [← hU1]; exact small.trans M1) X1
    rw [← hU1, ay] at h
    have g0 : 0 ≤ M / 2 ^ 870 / (a * s) := by positivity
    have n0 : 0 ≤ 1 / 2 ^ 1000 / (a * s) := by positivity
    have k := fin h.err
    -- `δ`
    have d1 : M / 2 ^ 870 / (a * s) ≤ 1 / 2 ^ 473 := by
      rw [div_le_iff₀ yp, hM]
      rcases le_total 1 (a * s) with m | m
      · rw [max_eq_right m]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 473 by norm_num) yp.le
        linarith only [this]
      · rw [max_eq_left m]
        have := mul_le_mul_of_nonneg_left y0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 473)
        exact le_trans (by norm_num) this
    refine ⟨_, M / 2 ^ 870 / (a * s) + 2 * (1 / 2 ^ 1000 / (a * s)), h.self, by positivity, ?_, ?_, ?_⟩
    · have : (1 : ℝ) / 2 ^ 473 + 2 * (1 / 2 ^ 603) ≤ 1 / 2 ^ 400 := by norm_num
      linarith only [this, d1, i2]
    · by_cases c1 : 1 / 2 ^ 890 ≤ |D1|
      · -- a large divisor
        have c2 : |U1| < 1 / 2 ^ 890 := by by_contra! h; exact c ⟨c1, h⟩
        have m : 1 ≤ a * s := by
          rw [aU, div_lt_iff₀ yp] at c2
          by_contra! h
          have := mul_le_mul_of_nonneg_left h.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 890)
          linarith only [this, c2, c1]
        rw [hM, max_eq_right m, show a * s / 2 ^ 870 / (a * s) = 1 / 2 ^ 870 by field_simp]
        have e : 1 / 2 ^ 1000 / (a * s) ≤ 1 / 2 ^ 1000 := div_le_self (by positivity) m
        refine (mul_le_mul hD (add_le_add_right (mul_le_mul_of_nonneg_left e zero_le_two) _) (by positivity) (by positivity)).trans (by norm_num)
      · -- a small `D`
        have : |D| ≤ 1 := by
          have t := abs_sub_abs_le_abs_sub (D * s) D1
          rw [abs_sub_comm, abs_mul, abs_of_pos sp] at t
          have q : |D| * s ≤ 1 * s := by
            have e2 : (1 : ℝ) / 2 ^ 890 + 1 / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 400) := by norm_num
            have Ds : 0 ≤ |D| * s := by positivity
            have t3 := t.trans e1
            rw [show (1 / 2 ^ 100 * |D| + 1 / 2 ^ 108) * s = 1 / 2 ^ 100 * (|D| * s) + 1 / 2 ^ 108 * s by ring] at t3
            generalize |D| * s = y at *
            generalize (1 : ℝ) / 2 ^ 890 = w1 at *
            generalize (1 : ℝ) / 2 ^ 1000 = w2 at *
            generalize (1 : ℝ) / 2 ^ 400 = w3 at *
            norm_num at t3 ⊢; linarith only [t3, c1, e2, s0, Ds, sp, not_le.1 c1]
          exact le_of_mul_le_mul_right q sp
        have k2 := mul_le_mul this (add_le_add d1 (mul_le_mul_of_nonneg_left i2 zero_le_two)) (by positivity) zero_le_one
        exact k2.trans (by norm_num)
    · refine k.trans ?_
      rw [show 5 / 4 / 2 ^ 108 / a = 5 / 4 * (1 / 2 ^ 108 / a) by ring, show 3 / 2 ^ 109 / a = 3 / 2 * (1 / 2 ^ 108 / a) by ring]
      norm_num at i0 ⊢; linarith only [i0, x0]

end Mathri.Special.BetaincReg.F64
