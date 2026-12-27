/-
The square root of `Mathri.Special.Exprel.F64.AnyMode.sqMain` and its correction: `s + es` is
`sqrt(1 + x)` to `2^-75`.
-/
module

public import Mathri.Special.Exprel.F64.AnyMode.NoFmaFn
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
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
public import Mathri.Special.Exprel.F64.AnyMode.NoFma.Residual

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic
  Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `es = (1 + x - s^2)/(2 s)`: `s + es` is `sqrt(1 + x)`. -/
theorem root (m : Mode) {t et : Binary64} (ft : Fin64 t) (fet : Fin64 et) {y : ℝ}
    (y0 : 1 / 2 ^ 53 ≤ y) (y1 : y ≤ 2 ^ 105) (ht : |val t - y| ≤ y / 2 ^ 51)
    (hs : |val t + val et - y| ≤ y / 2 ^ 100) (he : |val et| ≤ y / 2 ^ 50) :
    let s := ExecFloat.Binary.sqrt t m
    let sh := hi s 27
    let sl := ExecFloat.Binary.sub s sh m
    let r := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub t (ExecFloat.Binary.mul sh sh m) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.add sh sh m) sl m) m)
      (ExecFloat.Binary.mul sl sl m) m) et m
    let es := ExecFloat.Binary.div r (ExecFloat.Binary.add s s m) m
    Fin64 s ∧ Fin64 es ∧ |val s - √y| ≤ √y / 2 ^ 50 ∧ 1 / 2 ^ 27 ≤ val s ∧ val s < 2 ^ 53 ∧
      |val es| ≤ √y / 2 ^ 47 ∧ |val s + val es - √y| ≤ √y / 2 ^ 75 := by
  intro s sh sl r es
  have y00 : 0 < y := lt_of_lt_of_le (by positivity) y0
  obtain ⟨w, hw⟩ : ∃ w, w = √y := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ Real.sqrt_pos.2 y00
  have ww : w * w = y := hw ▸ Real.mul_self_sqrt y00.le
  have wlo : 1 / 2 ^ 27 * (1 + 1 / 4) ≤ w := by
    refine (sq_le_sq₀ (by positivity) w0.le).1 ?_
    rw [sq w, ww]
    exact le_trans (by norm_num) y0
  have whi : w ≤ 2 ^ 52 * (3 / 2) := by
    refine (sq_le_sq₀ w0.le (by positivity)).1 ?_
    rw [sq w, ww]
    exact y1.trans (by norm_num)
  have ht' := abs_le.1 (ht.trans (div_le_div_of_nonneg_left y00.le (by norm_num)
    (by norm_num : (2 : ℝ) ≤ 2 ^ 51)))
  have tpos : 0 < val t := by linarith only [ht'.1, y00]
  obtain ⟨fs, vs⟩ := sqrtM_spec m ft tpos.le
  change Fin64 s at fs; change val s = _ at vs
  obtain ⟨q, hq⟩ : ∃ q, q = √(val t) := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ Real.sqrt_pos.2 tpos
  have qq : q * q = val t := hq ▸ Real.mul_self_sqrt tpos.le
  rw [← hq] at vs
  have qw : |q - w| ≤ w / 2 ^ 51 := by
    have e : (q - w) * (q + w) = val t - y := by rw [← qq, ← ww]; ring
    have h1 : |q - w| * w ≤ w / 2 ^ 51 * w := by
      calc |q - w| * w ≤ |q - w| * (q + w) :=
            mul_le_mul_of_nonneg_left (by linarith only [q0]) (abs_nonneg _)
        _ = |val t - y| := by rw [← e, abs_mul, abs_of_pos (by linarith only [q0, w0] : 0 < q + w)]
        _ ≤ y / 2 ^ 51 := ht
        _ = w / 2 ^ 51 * w := by rw [← ww]; ring
    exact le_of_mul_le_mul_right h1 w0
  have qw' := abs_le.1 (qw.trans (div_le_div_of_nonneg_left w0.le (by norm_num)
    (by norm_num : (4 : ℝ) ≤ 2 ^ 51)))
  have sq : |val s - q| ≤ q / 2 ^ 52 := by
    rw [vs]
    refine (qm_rel m (tiny_le ?_)).trans ?_
    · rw [abs_of_pos q0]
      have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 27 * (1 / 2) :=
        le_trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num : 28 ≤ 500))) (by norm_num)
      linarith only [this, qw'.1, wlo, w0]
    · rw [abs_of_pos q0, one_div_mul_eq_div]
  have sw : |val s - w| ≤ w / 2 ^ 50 := by
    have h1 := abs_sub_le (val s) q w
    have h2 : q / 2 ^ 52 + w / 2 ^ 51 ≤ w / 2 ^ 50 := by
      have h3 : q / 2 ^ 52 ≤ (2 * w) / 2 ^ 52 :=
        div_le_div_of_nonneg_right (by linarith only [qw'.2, w0]) (by positivity)
      have : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_right this w0.le
      linarith only [h3, this]
    linarith only [h1, h2, sq, qw]
  have sw' := abs_le.1 (sw.trans (div_le_div_of_nonneg_left w0.le (by norm_num)
    (by norm_num : (2 ^ 10 : ℝ) ≤ 2 ^ 50)))
  have slo : 1 / 2 ^ 27 ≤ val s := by linarith only [sw'.1, wlo]
  have s0 : 0 < val s := lt_of_lt_of_le (by positivity) slo
  have shi : val s < 2 ^ 53 := by
    have : (2 : ℝ) ^ 52 * (3 / 2) * (1 + 1 / 2 ^ 10) < 2 ^ 53 := by norm_num
    linarith only [sw'.2, whi, this]
  have R := residual m ft fet fs w0 ww q0 qq sq sw' s0 slo shi hs he
  dsimp only at R
  change Fin64 r ∧ _ at R
  obtain ⟨fr, rr⟩ := R
  have ss0 := mul_pos s0 s0
  have b200 : (2 : ℝ) ^ 120 ≤ 2 ^ 200 := by norm_num
  -- `es`
  have yw : y - val s * val s = (w - val s) * (w + val s) := by rw [← ww]; ring
  have br : |val r| ≤ val s * val s / 2 ^ 47 := by
    have h1 : |y - val s * val s| ≤ val s * val s / 2 ^ 48 := by
      have a : |w - val s| ≤ w / 2 ^ 50 := by rw [abs_sub_comm]; exact sw
      have ws : w ≤ val s * (1 + 1 / 2 ^ 9) := by
        have c : (1 : ℝ) ≤ (1 - 1 / 2 ^ 10) * (1 + 1 / 2 ^ 9) := by norm_num
        have h1 : w * (1 - 1 / 2 ^ 10) ≤ val s := by linarith only [sw'.1]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 9)
        have h3 := mul_le_mul_of_nonneg_left c w0.le
        linarith only [h2, h3]
      rw [yw, abs_mul, abs_of_pos (by linarith only [w0, s0] : 0 < w + val s)]
      have h2 : w / 2 ^ 50 ≤ val s * (1 + 1 / 2 ^ 9) / 2 ^ 50 :=
        div_le_div_of_nonneg_right ws (by positivity)
      have h3 : w + val s ≤ val s * (2 + 1 / 2 ^ 9) := by linarith only [ws]
      refine (mul_le_mul (a.trans h2) h3 (by linarith only [w0, s0]) (by positivity)).trans ?_
      have c : (1 + 1 / 2 ^ 9 : ℝ) / 2 ^ 50 * (2 + 1 / 2 ^ 9) ≤ 1 / 2 ^ 48 := by norm_num
      have := mul_le_mul_of_nonneg_left c ss0.le
      linarith only [this]
    have a := abs_add_le (y - val s * val s) (val r - (y - val s * val s))
    rw [add_sub_cancel] at a
    have c : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 47 := by norm_num
    have := mul_le_mul_of_nonneg_left c ss0.le
    linarith only [a, h1, rr, this]
  obtain ⟨fs2, vs2⟩ := addM_exact m fs fs (by
    rw [abs_of_pos (by linarith only [s0] : 0 < val s + val s)]
    exact big_le (by linarith only [shi, (by norm_num : (2 : ℝ) ^ 53 * 2 ≤ 2 ^ 200)]))
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fs))
  obtain ⟨s2, hs2⟩ : ∃ v, v = ExecFloat.Binary.add s s m := ⟨_, rfl⟩
  rw [← hs2] at fs2 vs2
  have s20 : 0 < val s2 := by rw [vs2]; linarith only [s0]
  have qb : |val r / val s2| ≤ val s / 2 ^ 48 := by
    rw [abs_div, abs_of_pos s20, div_le_iff₀ s20, vs2]
    refine br.trans (le_of_eq ?_); ring
  have sb : val s / 2 ^ 48 ≤ 2 ^ (1023 : ℤ) :=
    big_le ((div_le_self s0.le (by norm_num)).trans (shi.le.trans (by norm_num)))
  obtain ⟨fes, ves⟩ := divM_spec m fr fs2 s20.ne' (qb.trans sb)
  have ees : es = ExecFloat.Binary.div r s2 m := by rw [hs2]
  rw [← ees] at fes ves
  have e7 : |val es - val r / val s2| ≤ val s / 2 ^ 99 := by
    rw [ves]
    refine (qm_err m _).trans ?_
    have a := mul_le_mul_of_nonneg_left qb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t2 : (1 : ℝ) / 2 ^ 1000 ≤ val s / 2 ^ 200 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right slo (by positivity))
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 48) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 99 := by norm_num
    have := mul_le_mul_of_nonneg_left c s0.le
    linarith only [a, this, t2]
  have sww : val s ≤ w * (1 + 1 / 2 ^ 10) := by linarith only [sw'.2]
  have esb : |val es| ≤ w / 2 ^ 48 * (1 + 1 / 2 ^ 8) := by
    have a := abs_add_le (val r / val s2) (val es - val r / val s2)
    rw [add_sub_cancel] at a
    have c : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 99 ≤ 1 / 2 ^ 48 * (1 + 1 / 2 ^ 20) := by norm_num
    have m1 := mul_le_mul_of_nonneg_left c s0.le
    have m2 := mul_le_mul_of_nonneg_right sww
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48 * (1 + 1 / 2 ^ 20))
    have c2 : (1 + 1 / 2 ^ 10 : ℝ) * (1 / 2 ^ 48 * (1 + 1 / 2 ^ 20)) ≤ 1 / 2 ^ 48 * (1 + 1 / 2 ^ 8) := by
      norm_num
    have m3 := mul_le_mul_of_nonneg_left c2 w0.le
    linarith only [a, qb, e7, m1, m2, m3]
  have main : |val s + val es - w| ≤ w / 2 ^ 75 := by
    have id2 : val s + val r / val s2 - w =
        (val r - (y - val s * val s)) / val s2 + (w - val s) * (w - val s) / val s2 := by
      rw [vs2, ← ww]
      have : val s + val s ≠ 0 := by linarith only [s0]
      field_simp
      ring
    have e : val s + val es - w = (val es - val r / val s2) + (val s + val r / val s2 - w) := by ring
    rw [e, id2]
    have a1 := abs_add_le (val es - val r / val s2)
      ((val r - (y - val s * val s)) / val s2 + (w - val s) * (w - val s) / val s2)
    have a2 := abs_add_le ((val r - (y - val s * val s)) / val s2) ((w - val s) * (w - val s) / val s2)
    have b1 : |(val r - (y - val s * val s)) / val s2| ≤ val s / 2 ^ 76 := by
      rw [abs_div, abs_of_pos s20, div_le_iff₀ s20, vs2]
      refine rr.trans (le_of_eq ?_); ring
    have b2 : |(w - val s) * (w - val s) / val s2| ≤ val s / 2 ^ 99 := by
      rw [abs_div, abs_of_pos s20, div_le_iff₀ s20, vs2, abs_mul]
      have a : |w - val s| ≤ w / 2 ^ 50 := by rw [abs_sub_comm]; exact sw
      have ws : w ≤ val s * (5 / 4) := by
        have c : (1 : ℝ) ≤ (1 - 1 / 2 ^ 10) * (5 / 4) := by norm_num
        have h1 : w * (1 - 1 / 2 ^ 10) ≤ val s := by linarith only [sw'.1]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 5 / 4)
        have h3 := mul_le_mul_of_nonneg_left c w0.le
        linarith only [h2, h3]
      have a' : |w - val s| ≤ val s * (5 / 4) / 2 ^ 50 :=
        a.trans (div_le_div_of_nonneg_right ws (by positivity))
      refine (mul_le_mul a' a' (abs_nonneg _) (by positivity)).trans ?_
      have c : (5 / 4 : ℝ) / 2 ^ 50 * (5 / 4 / 2 ^ 50) ≤ 2 / 2 ^ 99 := by norm_num
      have := mul_le_mul_of_nonneg_left c ss0.le
      linarith only [this]
    have c : (1 : ℝ) / 2 ^ 76 + 1 / 2 ^ 99 + 1 / 2 ^ 99 ≤ 1 / 2 ^ 76 * (1 + 1 / 2 ^ 20) := by norm_num
    have m1 := mul_le_mul_of_nonneg_left c s0.le
    have m2 := mul_le_mul_of_nonneg_right sww
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 76 * (1 + 1 / 2 ^ 20))
    have c2 : (1 + 1 / 2 ^ 10 : ℝ) * (1 / 2 ^ 76 * (1 + 1 / 2 ^ 20)) ≤ 1 / 2 ^ 75 := by norm_num
    have m3 := mul_le_mul_of_nonneg_left c2 w0.le
    linarith only [a1, a2, b1, b2, e7, m1, m2, m3]
  rw [← hw]
  refine ⟨fs, fes, sw, slo, shi, ?_, main⟩
  have c : (1 : ℝ) + 1 / 2 ^ 8 ≤ 2 := by norm_num
  have := mul_le_mul_of_nonneg_left c (div_nonneg w0.le (by positivity : (0 : ℝ) ≤ 2 ^ 48))
  have c2 : w / 2 ^ 48 * 2 = w / 2 ^ 47 := by ring
  linarith only [this, c2, esb]

end Mathri.Special.Exprel.F64.AnyMode
