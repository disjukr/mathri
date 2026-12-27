/-
`mathri_sqrt1pm1_p2` outside round-to-nearest (`Mathri.AltMode64`):
`Mathri.Special.Exprel.F64.AnyMode.sqF`, in the caller's mode on every finite input, within 4 ulp,
without FMA and without an axiom.
-/
module

public import Mathri.Special.Exprel.F64.AnyMode.NoFmaFn
public import Mathri.Special.Exprel.F64.Inst
public import Mathri.Special.Exprel.F64.Promise
public import Mathri.Promise.Alt64
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Root
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Ends
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.Special.F64.UlpRel
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.ModeOut
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic
  Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem four : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num

/-- **The main arm.** -/
theorem main_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (hx1 : -1 < val x) (hx2 : val x < 2 ^ 104) (hx3 : 1 / 2 ^ 18 ≤ |val x|) :
    Fin64 (sqMain m x) ∧ |val (sqMain m x) - sqrt1pm1 (val x)| ≤ ulp (sqrt1pm1 (val x)) := by
  obtain ⟨t, ht⟩ : ∃ v, v = ExecFloat.Binary.add (f64w wOne) x m := ⟨_, rfl⟩
  obtain ⟨et, het⟩ : ∃ v, v = (if decide (x < f64w wOne) then
      ExecFloat.Binary.sub x (ExecFloat.Binary.sub t (f64w wOne) m) m
      else ExecFloat.Binary.sub (f64w wOne) (ExecFloat.Binary.sub t x m) m) := ⟨_, rfl⟩
  have S := sum1 m fx hx1 hx2
  dsimp only at S
  rw [← ht, ← het] at S
  obtain ⟨ft, fet, e1, e2, e3, low⟩ := S
  have p0 : 0 < 1 + val x := lt_of_lt_of_le (by positivity) low
  have up : 1 + val x ≤ 2 ^ 105 := by
    have : (2 : ℝ) ^ 104 + 1 ≤ 2 ^ 105 := by norm_num
    linarith only [hx2, this]
  have R := root m ft fet low up e1 e2 e3
  dsimp only at R
  obtain ⟨s, hs⟩ : ∃ v, v = ExecFloat.Binary.sqrt t m := ⟨_, rfl⟩
  obtain ⟨es, hes⟩ : ∃ v, v = ExecFloat.Binary.div (ExecFloat.Binary.add (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub (ExecFloat.Binary.sub t (ExecFloat.Binary.mul (hi s 27) (hi s 27) m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.add (hi s 27) (hi s 27) m)
        (ExecFloat.Binary.sub s (hi s 27) m) m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub s (hi s 27) m)
        (ExecFloat.Binary.sub s (hi s 27) m) m) m) et m) (ExecFloat.Binary.add s s m) m := ⟨_, rfl⟩
  rw [← hs, ← hes] at R
  obtain ⟨fs, fes, sw, slo, shi, esb, main⟩ := R
  obtain ⟨h0, hh0⟩ : ∃ v, v = ExecFloat.Binary.sub s (f64w wOne) m := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ v, v = ExecFloat.Binary.sub es
      (ExecFloat.Binary.sub (ExecFloat.Binary.add h0 (f64w wOne) m) s m) m := ⟨_, rfl⟩
  have eq : sqMain m x = fixDD m h0 l := by
    rw [hl, hh0, hes, het, hs, ht]; rfl
  rw [eq]
  -- the true value
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 + val x) := ⟨_, rfl⟩
  have ev : sqrt1pm1 (val x) = w - 1 := by rw [hw]; rfl
  rw [ev]
  rw [← hw] at sw esb main
  have w0 : 0 < w := hw ▸ Real.sqrt_pos.2 p0
  have ww : w * w = 1 + val x := hw ▸ Real.mul_self_sqrt p0.le
  have vw : (w - 1) * (w + 1) = val x := by
    have : (w - 1) * (w + 1) = w * w - 1 := by ring
    rw [this, ww]; ring
  have vabs : |w - 1| * (w + 1) = |val x| := by
    rw [← vw, abs_mul, abs_of_pos (by linarith only [w0] : 0 < w + 1)]
  -- `|v|` against `w`
  have vlo : w / 2 ^ 20 ≤ |w - 1| ∧ 1 / 2 ^ 20 ≤ |w - 1| := by
    have q : 1 / 2 ^ 20 * (3 : ℝ) ≤ 1 / 2 ^ 18 := by norm_num
    by_cases c : w ≤ 3 / 2
    · have h1 : 1 / 2 ^ 18 ≤ |w - 1| * (5 / 2) := by
        refine hx3.trans (vabs ▸ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        linarith only [c]
      have q2 : 3 / 2 / 2 ^ 20 * (5 / 2 : ℝ) ≤ 1 / 2 ^ 18 := by norm_num
      have h2 : 3 / 2 / 2 ^ 20 ≤ |w - 1| :=
        le_of_mul_le_mul_right (q2.trans h1) (by norm_num)
      have h3 : w / 2 ^ 20 ≤ 3 / 2 / 2 ^ 20 := div_le_div_of_nonneg_right c (by positivity)
      have h4 : (1 : ℝ) / 2 ^ 20 ≤ 3 / 2 / 2 ^ 20 := by norm_num
      exact ⟨h3.trans h2, h4.trans h2⟩
    · have c' := not_le.1 c
      have h1 : 1 / 2 ≤ |w - 1| := by
        rw [abs_of_pos (by linarith only [c'])]; linarith only [c']
      have h2 : w / 2 ^ 20 ≤ |w - 1| := by
        rw [abs_of_pos (by linarith only [c'])]
        have : w / 2 ^ 20 ≤ w / 8 := div_le_div_of_nonneg_left w0.le (by norm_num) (by norm_num)
        linarith only [this, c']
      exact ⟨h2, le_trans (by norm_num) h1⟩
  have s0 : 0 < val s := lt_of_lt_of_le (by positivity) slo
  obtain ⟨one, eo⟩ : ∃ v : Binary64, v = f64w wOne := ⟨_, rfl⟩
  have f1 : Fin64 one := eo ▸ cOne.1
  have v1 : val one = 1 := eo ▸ cOne.2
  rw [← eo] at hh0 hl
  have c200 : (2 : ℝ) ^ 53 * 4 ≤ 2 ^ 200 := by norm_num
  have esb1 : |val es| ≤ w / 2 ^ 47 := esb
  have small : ∀ k : ℕ, w / 2 ^ k ≤ w := fun k => div_le_self w0.le (one_le_pow₀ (by norm_num))
  have wb : w ≤ val s * 2 := by
    have := (abs_le.1 (sw.trans (div_le_div_of_nonneg_left w0.le (by norm_num)
      (by norm_num : (2 : ℝ) ≤ 2 ^ 50)))).1
    linarith only [this]
  have wb2 : w ≤ 2 ^ 54 := by
    have : (2 : ℝ) ^ 53 * 2 = 2 ^ 54 := by norm_num
    linarith only [wb, shi, this]
  have c54 : (2 : ℝ) ^ 54 * 4 ≤ 2 ^ 200 := by norm_num
  -- `h0`
  obtain ⟨fh0, vh0⟩ := subM_spec m fs f1 (by
    rw [v1]
    refine big_le ((abs_sub _ _).trans ?_)
    rw [abs_of_pos s0, abs_one]
    have : (1 : ℝ) ≤ 2 ^ 53 := by norm_num
    linarith only [shi, this, c200])
  rw [← hh0] at fh0 vh0
  rw [v1] at vh0
  have grid : 1 / 2 ≤ val s → OnGrid (val s - 1) := by
    intro c
    by_cases c1 : 1 ≤ val s
    · exact onGrid_sub_one (onGrid_val fs) c1 shi
    · rw [← sterbenz (onGrid_val fs) onGrid_one (by linarith only [not_le.1 c1]) (by linarith only [c])]
      exact onGrid_roundAt _
  -- `l`, and `h0 + l`
  have K : Fin64 l ∧ |val h0 + val l - (w - 1)| ≤ w / 2 ^ 75 +
        (if val s < 1 / 2 then 1 / 2 ^ 96 else 0) ∧ |val l| ≤ w / 2 ^ 46 + 1 / 2 ^ 50 ∧
      |val h0 - (val s - 1)| ≤ 1 / 2 ^ 51 * (if val s < 1 / 2 then 1 else 0) := by
    have esw : |val es| ≤ 2 ^ 54 := esb1.trans ((small _).trans wb2)
    have h1g : OnGrid (1 : ℝ) := onGrid_one
    obtain ⟨c, hc⟩ : ∃ v, v = ExecFloat.Binary.add h0 one m := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ v, v = ExecFloat.Binary.sub c s m := ⟨_, rfl⟩
    have el : l = ExecFloat.Binary.sub es g m := by rw [hl, hg, hc]
    by_cases hs2 : val s < 1 / 2
    · rw [ite_eq_left hs2, ite_eq_left hs2, mul_one]
      have r1 : -1 ≤ val h0 := by
        have := (roundAtM_between m (onGrid_neg h1g) (onGrid_neg (by
          simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num) : OnGrid ((2 : ℝ) ^ (-1 : ℤ))))
          (show -1 ≤ val s - 1 by linarith only [s0])
          (show val s - 1 ≤ -(2 : ℝ) ^ (-1 : ℤ) by
            rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [hs2])).1
        rwa [← vh0] at this
      have r2 : val h0 ≤ -(1 / 2) := by
        have := (roundAtM_between m (onGrid_neg h1g) (onGrid_neg (by
          simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num) : OnGrid ((2 : ℝ) ^ (-1 : ℤ))))
          (show -1 ≤ val s - 1 by linarith only [s0])
          (show val s - 1 ≤ -(2 : ℝ) ^ (-1 : ℤ) by
            rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [hs2])).2
        rwa [← vh0, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
      have d0 : |val h0 - (val s - 1)| ≤ 1 / 2 ^ 52 := by
        rw [vh0]
        refine (abs_round_le_ulp m _).trans ?_
        have := ulp_le_rel_mul (v := val s - 1) (tiny_le (by
          rw [abs_of_neg (by linarith only [hs2])]
          have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 := by
            exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
          linarith only [this, hs2]))
        refine this.trans (mul_le_of_le_one_right (by positivity) ?_)
        rw [abs_of_neg (by linarith only [hs2])]; linarith only [s0]
      have gc : OnGrid (val h0 + val one) := by
        rw [v1, show val h0 + 1 = 1 - -val h0 by ring,
          ← sterbenz h1g (onGrid_neg (onGrid_val fh0)) (by linarith only [r2]) (by linarith only [r1])]
        exact onGrid_roundAt _
      obtain ⟨fc, vc⟩ := addM_exact m fh0 f1 (by
        rw [v1]; refine big_le ?_
        rw [abs_of_nonneg (by linarith only [r1])]
        have : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
        linarith only [r2, this]) gc
      rw [← hc, v1] at vc; rw [← hc] at fc
      have d1 : val c - val s = val h0 - (val s - 1) := by rw [vc]; ring
      have b52 : (1 : ℝ) / 2 ^ 52 ≤ 2 ^ 200 := by
        refine le_trans ?_ (one_le_pow₀ (by norm_num))
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      obtain ⟨fg, vg⟩ := subM_spec m fc fs (by rw [d1]; exact big_le (d0.trans b52))
      rw [← hg] at fg vg
      rw [d1] at vg
      have d2 : |val g - (val h0 - (val s - 1))| ≤ 1 / 2 ^ 103 := by
        rw [vg]
        refine (qm_err m _).trans ?_
        have a := mul_le_mul_of_nonneg_left d0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 103 := by
          have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
          have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 103 := by norm_num
          linarith only [h1, h2]
        linarith only [a, c]
      have gb : |val g| ≤ 1 / 2 ^ 51 := by
        have a := abs_add_le (val h0 - (val s - 1)) (val g - (val h0 - (val s - 1)))
        rw [add_sub_cancel] at a
        have c : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 103 ≤ 1 / 2 ^ 51 := by norm_num
        linarith only [a, d0, d2, c]
      have eg : |val es - val g| ≤ w / 2 ^ 47 + 1 / 2 ^ 51 := (abs_sub _ _).trans (add_le_add esb1 gb)
      have w1 : w ≤ 1 := by
        have := (abs_le.1 (sw.trans (div_le_div_of_nonneg_left w0.le (by norm_num)
          (by norm_num : (4 : ℝ) ≤ 2 ^ 50)))).1
        linarith only [this, hs2]
      have eg1 : |val es - val g| ≤ 1 / 2 ^ 46 := by
        have a : w / 2 ^ 47 ≤ 1 / 2 ^ 47 := div_le_div_of_nonneg_right w1 (by positivity)
        have c : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 46 := by norm_num
        linarith only [eg, a, c]
      obtain ⟨fl, vl⟩ := subM_spec m fes fg (big_le (eg1.trans (by
        refine le_trans ?_ (one_le_pow₀ (by norm_num))
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))))
      rw [← el] at fl vl
      have d3 : |val l - (val es - val g)| ≤ 1 / 2 ^ 97 - 1 / 2 ^ 103 := by
        rw [vl]
        refine (qm_err m _).trans ?_
        have a := mul_le_mul_of_nonneg_left eg1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have h2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 46) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 97 - 1 / 2 ^ 103 := by
          norm_num
        linarith only [a, h1, h2]
      refine ⟨fl, ?_, ?_, d0.trans (by norm_num)⟩
      · have e : val h0 + val l - (w - 1) = (val s + val es - w) + (val l - (val es - val g)) -
            (val g - (val h0 - (val s - 1))) := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        have a := abs_add_le (val s + val es - w) (val l - (val es - val g))
        have c : (1 : ℝ) / 2 ^ 97 - 1 / 2 ^ 103 + 1 / 2 ^ 103 ≤ 1 / 2 ^ 96 := by norm_num
        linarith only [a, main, d2, d3, c]
      · have a := abs_add_le (val es - val g) (val l - (val es - val g))
        rw [add_sub_cancel] at a
        have c : (1 : ℝ) / 2 ^ 51 + (1 / 2 ^ 97 - 1 / 2 ^ 103) ≤ 1 / 2 ^ 50 := by norm_num
        have w3 : (0 : ℝ) ≤ w / 2 ^ 46 := div_nonneg w0.le (by positivity)
        have w4 : w / 2 ^ 47 ≤ w / 2 ^ 46 :=
          div_le_div_of_nonneg_left w0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        linarith only [a, d3, eg, c, w4]
    · rw [ite_eq_right hs2, ite_eq_right hs2, mul_zero, add_zero]
      have hs3 : 1 / 2 ≤ val s := not_lt.1 hs2
      have g1 := grid hs3
      have h0e : val h0 = val s - 1 := by rw [vh0, roundAtM_of_onGrid m g1]
      obtain ⟨fc, vc⟩ := addM_exact m fh0 f1 (by
        rw [h0e, v1, sub_add_cancel, abs_of_pos s0]
        exact big_le (by linarith only [shi, s0, c200]))
        (by rw [h0e, v1, sub_add_cancel]; exact onGrid_val fs)
      rw [← hc, v1] at vc; rw [← hc] at fc
      have d1 : val c - val s = 0 := by rw [vc, h0e]; ring
      obtain ⟨fg, vg⟩ := subM_exact m fc fs (by
        rw [d1, abs_zero]; exact (two_zpow_pos _).le) (by rw [d1]; exact onGrid_zero)
      rw [← hg] at fg vg
      rw [d1] at vg
      obtain ⟨fl, vl⟩ := subM_exact m fes fg (by
        rw [vg, sub_zero]; exact big_le (esw.trans (by linarith only [c54,
          (by positivity : (0 : ℝ) ≤ 2 ^ 54)])))
        (by rw [vg, sub_zero]; exact onGrid_val fes)
      rw [← el] at fl vl
      rw [vg, sub_zero] at vl
      refine ⟨fl, ?_, ?_, by rw [h0e, sub_self, abs_zero]⟩
      · rw [h0e, vl, show val s - 1 + val es - (w - 1) = val s + val es - w by ring]; exact main
      · rw [vl]
        have w2 : w / 2 ^ 47 ≤ w / 2 ^ 46 :=
          div_le_div_of_nonneg_left w0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have : (0 : ℝ) ≤ 1 / 2 ^ 50 := by positivity
        linarith only [esb1, w2, this]
  obtain ⟨fl, k1, k2, k3⟩ := K
  -- `|h0|` against `|v|`
  have sv : |(val s - 1) - (w - 1)| ≤ |w - 1| / 2 ^ 30 := by
    rw [show (val s - 1) - (w - 1) = val s - w by ring]
    refine sw.trans ?_
    have a := div_le_div_of_nonneg_right vlo.1 (by positivity : (0 : ℝ) ≤ 2 ^ 30)
    rwa [div_div, ← pow_add] at a
  have h0v : |val h0 - (w - 1)| ≤ |w - 1| / 4 := by
    have a := abs_sub_le (val h0) (val s - 1) (w - 1)
    have b : |val h0 - (val s - 1)| ≤ 1 / 2 ^ 51 := by
      refine k3.trans ?_
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; positivity
    have c : (1 : ℝ) / 2 ^ 51 ≤ (1 / 2 ^ 20) / 8 := by norm_num
    have d : |w - 1| / 2 ^ 30 ≤ |w - 1| / 8 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [a, b, c, d, sv, vlo.2]
  have h0lo : |w - 1| / 2 ≤ |val h0| := by
    have a := abs_sub_abs_le_abs_sub (w - 1) (val h0)
    rw [abs_sub_comm (w - 1) (val h0)] at a
    linarith only [a, h0v, abs_nonneg (w - 1)]
  have h0hi : |val h0| ≤ 2 ^ (1000 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val h0) (w - 1)
    have b : |w - 1| ≤ w + 1 := by
      have := abs_sub w 1
      rwa [abs_of_pos w0, abs_one] at this
    have c : (2 : ℝ) ^ 54 * 4 ≤ 2 ^ 200 := c54
    have d : (2 : ℝ) ^ 200 ≤ 2 ^ (1000 : ℤ) :=
      (zpow_natCast (2 : ℝ) 200).symm.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have e : (1 : ℝ) ≤ 2 ^ 54 := one_le_pow₀ (by norm_num)
    linarith only [a, b, c, d, e, h0v, wb2]
  have vt : (2 : ℝ) ^ (-1000 : ℤ) ≤ |w - 1| := by
    refine tiny_le (le_trans ?_ vlo.2)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have half : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h0| := by
    refine tiny_le (le_trans ?_ h0lo)
    refine le_trans ?_ (div_le_div_of_nonneg_right vlo.2 (by norm_num))
    rw [div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine fixDD_faithful hm fh0 fl half h0hi ?_ vt ?_
  · refine k2.trans ?_
    have a : w / 2 ^ 46 ≤ |w - 1| / 2 ^ 26 := by
      have := div_le_div_of_nonneg_right vlo.1 (by positivity : (0 : ℝ) ≤ 2 ^ 26)
      rwa [div_div, ← pow_add] at this
    have b : (1 : ℝ) / 2 ^ 50 ≤ (1 / 2 ^ 20) / 16 := by norm_num
    have c : |w - 1| / 2 ^ 26 ≤ |w - 1| / 16 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [a, b, c, vlo.2, h0lo]
  · refine k1.trans ?_
    have a : w / 2 ^ 75 ≤ |w - 1| / 2 ^ 55 := by
      have := div_le_div_of_nonneg_right vlo.1 (by positivity : (0 : ℝ) ≤ 2 ^ 55)
      rwa [div_div, ← pow_add] at this
    have av := abs_nonneg (w - 1)
    have b : (if val s < 1 / 2 then (1 : ℝ) / 2 ^ 96 else 0) ≤ |w - 1| / 2 ^ 60 := by
      split_ifs
      · refine le_trans ?_ (div_le_div_of_nonneg_right vlo.2 (by positivity))
        rw [div_div, ← pow_add]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      · positivity
    have c : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60 := by norm_num
    have := mul_le_mul_of_nonneg_right c av
    linarith only [a, b, this]

/-- **The model**, within 4 ulp on every finite `x ≥ -1`. -/
theorem sqF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (hd : -1 ≤ val x) :
    Fin64 (sqF m x) ∧ |val (sqF m x) - sqrt1pm1 (val x)| ≤ 4 * ulp (sqrt1pm1 (val x)) := by
  have u0 : ∀ z, 0 ≤ ulp z := fun z => (two_zpow_pos (-1074)).le.trans (ulp64_ge_min z)
  have u4 := u0 (sqrt1pm1 (val x))
  unfold sqF
  rw [shD_fin fx]
  unfold sqFin
  obtain ⟨f1, v1⟩ := cW wM1 (-1) (by decide +kernel)
  obtain ⟨f2, v2⟩ := cW wBig (2 ^ 104) (by decide +kernel)
  obtain ⟨f3, v3⟩ := cW wM1u (-(9007199254740991 / 9007199254740992)) (by decide +kernel)
  push_cast at v1 v2 v3
  have c1 : (f64w wM1 < x) ↔ -1 < val x := by rw [lt_iff f1 fx, v1]
  have c2 : (x < f64w wBig) ↔ val x < 2 ^ 104 := by rw [lt_iff fx f2, v2]
  by_cases h1 : -1 < val x
  · rw [ite_eq_left (decide_eq_true (c1.2 h1))]
    by_cases h2 : val x < 2 ^ 104
    · rw [ite_eq_left (decide_eq_true (c2.2 h2))]
      have S := lt_word fx (c := wSmall.toNat) (by decide) (-18) (by decide) (by decide)
      by_cases h3 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall.toNat
      · rw [ite_eq_left (decide_eq_true h3)]
        obtain ⟨f, e⟩ := small_arm hm fx (S.1 h3)
        exact ⟨f, e.trans (by linarith only [u4])⟩
      · rw [ite_eq_right (by simpa using h3)]
        obtain ⟨f, e⟩ := main_arm hm fx h1 h2 (by
          rw [show (1 : ℝ) / 2 ^ 18 = 2 ^ (-18 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
          exact S.2 h3)
        exact ⟨f, e.trans (by linarith only [u4])⟩
    · rw [ite_eq_right (by simpa using mt c2.1 h2)]
      exact big_arm m fx (not_lt.1 h2)
  · have e : val x = -1 := le_antisymm (not_lt.1 h1) hd
    rw [ite_eq_right (by simpa using mt c1.1 h1)]
    have c3 : x < f64w wM1u := by
      rw [lt_iff fx f3, v3, e]; norm_num
    have c4 : ¬ x < f64w wM1 := by
      rw [lt_iff fx f1, v1, e]; exact lt_irrefl _
    rw [ite_eq_left (decide_eq_true c3), ite_eq_right (by simpa using c4)]
    refine ⟨f1, ?_⟩
    have z : sqrt1pm1 (val x) = -1 := by
      unfold sqrt1pm1; rw [e, add_neg_cancel, Real.sqrt_zero, zero_sub]
    rw [z] at u4 ⊢
    rw [v1, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) u4

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- The entry for `Mathri.Registry.altModes64`. -/
def p2 : AltMode64 where
  F := sqrt1pm164
  onRun g := fun | .cr => False | .p n => Spec64 SqDom sqrt1pm1 SqEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofSqrt1pm1 Inst.sqrt1pm1_p2
  alt := sqFn "mathri_sqrt1pm1_p2_any"
  bound := wEvery64
  anyMode m hm := by
    have hf := Inst.sqrt1pm1_p2.sound
    have run : ∀ x : Binary64, m ≠ .nearest → ∀ g : Fn1D,
        g.runAlt64 (sqFn "mathri_sqrt1pm1_p2_any") wEvery64 m x = sqF m x := by
      intro x hn g
      unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, every x⟩, sqFn_runM]
    have other : ∀ x : Binary64, m = .nearest → ∀ g : Fn1D,
        g.runAlt64 (sqFn "mathri_sqrt1pm1_p2_any") wEvery64 m x = g.run x := by
      intro x h g
      unfold Fn1D.runAlt64
      exact ite_eq_right (fun c => c.1 h)
    refine ⟨fun x hx hd => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Fin64 (Fn1D.runAlt64 _ (sqFn _) _ m x) ∧ |val (Fn1D.runAlt64 _ (sqFn _) _ m x) - _| ≤ _
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.1 x hx hd
      · rw [run x hn, show Inst.sqrt1pm1_p2.p = 2 from rfl, four]
        exact sqF_spec (hm.resolve_left hn) hx hd
    · intro x hx
      show ExecFloat.Binary.isNaN (Fn1D.runAlt64 _ (sqFn _) _ m x) = true
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.2.1 x hx
      · rw [run x hn]; exact shD_nan hx
    · intro x hx h
      show ExecFloat.Binary.isNaN (Fn1D.runAlt64 _ (sqFn _) _ m x) = true
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.2.2.1 x hx h
      · rw [run x hn]
        unfold sqF
        rw [shD_fin hx]
        unfold sqFin
        obtain ⟨f1, v1⟩ := cW wM1 (-1) (by decide +kernel)
        obtain ⟨f3, v3⟩ := cW wM1u (-(9007199254740991 / 9007199254740992)) (by decide +kernel)
        push_cast at v1 v3
        have c1 : ¬ f64w wM1 < x := by rw [lt_iff f1 hx, v1]; exact not_lt.2 h.le
        have c2 : x < f64w wM1 := by rw [lt_iff hx f1, v1]; exact h
        have c3 : x < f64w wM1u := by
          rw [lt_iff hx f3, v3]; refine h.trans (by norm_num)
        rw [ite_eq_right (by simpa using c1), ite_eq_left (decide_eq_true c3),
          ite_eq_left (decide_eq_true c2)]
        exact nan64
    · intro x hx h
      show Fn1D.runAlt64 _ (sqFn _) _ m x = x
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.2.2.2.1 x hx h
      · rw [run x hn]
        have w0 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 1 := by
          unfold bits64
          rw [word64_abs_toNat]
          by_contra c
          exact val_ne_zero_of_word hx (by omega) h
        unfold sqF
        rw [shD_fin hx]
        unfold sqFin sqSmall
        obtain ⟨f1, v1⟩ := cW wM1 (-1) (by decide +kernel)
        obtain ⟨f2, v2⟩ := cW wBig (2 ^ 104) (by decide +kernel)
        push_cast at v1 v2
        have c1 : f64w wM1 < x := by rw [lt_iff f1 hx, v1, h]; norm_num
        have c2 : x < f64w wBig := by rw [lt_iff hx f2, v2, h]; positivity
        have c3 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall.toNat :=
          lt_of_lt_of_le w0 (by decide)
        rw [ite_eq_left (decide_eq_true c1), ite_eq_left (decide_eq_true c2),
          ite_eq_left (decide_eq_true c3), ite_eq_left (decide_eq_true w0)]
    · show Fn1D.runAlt64 _ (sqFn _) _ m _ = _
      by_cases hn : m = .nearest
      · rw [other _ hn]; exact hf.2.2.2.2.1
      · rw [run _ hn]; exact shD_inf
    · show ExecFloat.Binary.isNaN (Fn1D.runAlt64 _ (sqFn _) _ m _) = true
      by_cases hn : m = .nearest
      · rw [other _ hn]; exact hf.2.2.2.2.2
      · rw [run _ hn]
        unfold sqF
        rw [shD_ninf]
        exact nan64
  theorem_ := "Mathri.Special.Exprel.F64.AnyMode.p2"

end Mathri.Special.Exprel.F64.AnyMode
