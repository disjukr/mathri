/-
The end next to overflow of the FMA-free `expm1` of the directed modes (`Mathri.Expm1.emNfSq`), from
`Mathri.Expm1.sqNf_core`: the two scalings (`sqNf_end`) and `expm1`'s (`sqNf_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
import Mathri.Real.Exp2
import Mathri.F64.Mode
import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
public import Mathri.Expm1.F64.AnyMode.NoFma.Core

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Scaling the faithful square by `2^ie` and `2^(ie - j)`: faithful to `V/2^j`. -/
theorem sqNf_end (m : Mode) {y two two' : Binary64} {ie : ℤ} {j : ℕ} {W V : ℝ} (hj : j ≤ 1)
    (hie3 : 495 ≤ ie) (hie4 : ie ≤ 514) (ft : Fin64 two) (vt : val two = 2 ^ ie) (ft' : Fin64 two')
    (vt' : val two' = 2 ^ (ie - j)) (fy : Fin64 y) (hW0 : 97 / 100 ≤ W) (hW5 : W ≤ 5)
    (hWv : V = W * 2 ^ (2 * ie)) (ey : |val y - W| ≤ ulp W) (hyW : |val y - W| ≤ 1 / 2 ^ 49)
    (htop : V / 2 ^ j ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47)) :
    Fin64 (ExecFloat.Binary.mul (ExecFloat.Binary.mul y two m) two' m) ∧
      |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul y two m) two' m) - V / 2 ^ j| ≤
        ulp (V / 2 ^ j) := by
  have hWa : |W| = W := abs_of_nonneg (by linarith only [hW0])
  have hy1 : 9 / 10 ≤ val y := by
    have := (abs_le.1 hyW).1
    linarith only [this, hW0, show (1 : ℝ) / 2 ^ 49 ≤ 1 / 100 by norm_num]
  have hy8 : val y ≤ 8 := by
    have := (abs_le.1 hyW).2
    linarith only [this, hW5, show (1 : ℝ) / 2 ^ 49 ≤ 1 by norm_num]
  have hya : |val y| = val y := abs_of_nonneg (by linarith only [hy1])
  have hk : (2 : ℝ) ^ ie ≤ 2 ^ (514 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hie4
  have hyk : |val y * 2 ^ ie| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_pos (two_zpow_pos ie), hya]
    refine (mul_le_mul hy8 hk (two_zpow_pos _).le (by norm_num)).trans ?_
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f1, v1⟩ := mul_powW m fy ft vt (by omega)
    (by rw [hya]; exact le_trans (by norm_num) hy1) hyk
  set y1 := ExecFloat.Binary.mul y two m with hy1d
  have h2ie : (2 : ℝ) ^ ie * 2 ^ (ie - j) = 2 ^ (2 * ie - j) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hprod : val y1 * val two' = val y * 2 ^ (2 * ie - j) := by rw [v1, vt', mul_assoc, h2ie]
  have hV : ulp (V / 2 ^ j) = ulp W * 2 ^ (2 * ie - j) := by
    rw [show V / 2 ^ j = W * 2 ^ (2 * ie - j) by
      rw [hWv, mul_div_assoc, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]]
    have z : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine ulp_mul_two_zpow _ (by rw [hWa]; exact z.trans (le_trans (by norm_num) hW0)) ?_
    rw [abs_mul, abs_of_pos (two_zpow_pos _), hWa]
    have z1 : (1 : ℝ) ≤ 2 ^ (2 * ie - j) := one_le_zpow₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_left z1 (by linarith only [hW0] : (0 : ℝ) ≤ W)
    rw [mul_one] at this
    exact z.trans (le_trans (le_trans (by norm_num) hW0) this)
  have hVW : V / 2 ^ j = W * 2 ^ (2 * ie - j) := by
    rw [hWv, mul_div_assoc, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
  have hres : |val y * 2 ^ (2 * ie - j) - V / 2 ^ j| ≤ ulp (V / 2 ^ j) := by
    rw [hV, hVW, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
    exact mul_le_mul_of_nonneg_right ey (two_zpow_pos _).le
  have hposm : |val y1 * val two'| ≤ (Model.posMaxFinite F64.fmt).toReal := by
    have h2 : (0 : ℝ) < 2 ^ (2 * ie - j) := two_zpow_pos _
    rw [hprod, abs_mul, abs_of_pos h2, hya]
    have a : val y ≤ W * (1 + 1 / 2 ^ 48) := by
      have := (abs_le.1 hyW).2
      linarith only [this, hW0]
    have b : W * 2 ^ (2 * ie - j) ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by
      rw [← hVW]; exact htop
    refine (mul_le_mul_of_nonneg_right a h2.le).trans ?_
    rw [show W * (1 + 1 / 2 ^ 48) * 2 ^ (2 * ie - j) = W * 2 ^ (2 * ie - j) * (1 + 1 / 2 ^ 48) by ring]
    refine (mul_le_mul_of_nonneg_right b (by norm_num)).trans ?_
    have h24 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) :=
      (congrArg _ (by decide : (1024 : ℤ) = 53 + 971)).trans (zpow_add₀ two_ne_zero _ _)
    rw [posMax_eq, h24]
    have hc : (0 : ℝ) < 2 ^ (971 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (971 : ℤ) = c at hc ⊢
    have k : (2 : ℝ) ^ (53 : ℤ) * ((1 - 1 / 2 ^ 47) * (1 + 1 / 2 ^ 48)) ≤ 9007199254740991 := by
      norm_num
    have := mul_le_mul_of_nonneg_right k hc.le
    refine le_trans (le_of_eq (by ring)) this
  have hfin : Fin64 (ExecFloat.Binary.mul y1 two' m) ∧
      val (ExecFloat.Binary.mul y1 two' m) = val y * 2 ^ (2 * ie - j) := by
    have hspec : Fin64 (ExecFloat.Binary.mul y1 two' m) ∧
        val (ExecFloat.Binary.mul y1 two' m) = Model.roundAt F64.fmt (val y1 * val two') m := by
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_mul]
      exact Model.mul_finite_roundAt F64.fmt_ieee f1 ft' hposm
    refine ⟨hspec.1, hspec.2.trans ?_⟩
    rw [hprod]
    refine roundAtM_of_onGrid m ?_
    obtain ⟨M, E, hy, hM, hE⟩ := onGrid_val fy
    exact ⟨M, E + (2 * ie - j), by rw [hy, zpow_add₀ (by norm_num), mul_assoc], hM, by omega⟩
  exact ⟨hfin.1, hfin.2 ▸ hres⟩

/-- The end next to overflow. -/
theorem sqNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h0 : 708 ≤ val x)
    (h1 : val x + 1 / 2 ^ 46 ≤ 1024 * Real.log 2) {r : Binary64 × Binary64 × BitVec 64}
    (hr : r = acKerNf m (ExecFloat.Binary.mul x (d64 wHalfE) m)) :
    Fin64 (emNfSq m r.1 r.2.1 r.2.2) ∧
      |val (emNfSq m r.1 r.2.1 r.2.2) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have h711 : val x ≤ 711 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 46 := by positivity
    linarith only [h1, l2, this]
  obtain ⟨ie, W, i1, i2, ft, vt, fy, w0, w5, wv, ey, ey'⟩ :=
    sqNf_core hm hx (by linarith only [h0]) h711 (c := -1) (by norm_num) hr
  have htop : (Real.exp (val x) + -1) / 2 ^ 0 ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by
    have a : Real.exp (val x) ≤ Real.exp (1024 * Real.log 2) * Real.exp (-(1 / 2 ^ 46)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [h1])
    have b : Real.exp (1024 * Real.log 2) = 2 ^ (1024 : ℤ) := by
      rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
      congr 1
      have : Real.log 2 ≠ 0 := by linarith only [l1]
      field_simp
      norm_num
    have c : Real.exp (-(1 / 2 ^ 46)) ≤ 1 - 1 / 2 ^ 47 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have := Real.add_one_le_exp (1 / 2 ^ 46 : ℝ)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
      norm_num
    rw [b] at a
    rw [pow_zero, div_one]
    linarith only [a.trans (mul_le_mul_of_nonneg_left c (two_zpow_pos _).le)]
  have H := sqNf_end m (j := 0) (by norm_num) i1 i2 ft vt ft (by rw [vt]; norm_num) fy w0 w5 wv
    ey ey' htop
  rw [pow_zero, div_one, ← sub_eq_add_neg] at H
  exact H

end Mathri.Expm1
