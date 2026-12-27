/-
The squared path of a base without FMA (`Mathri.Expm1.emNfSq` of its kernel on `x/2`): faithful to
`b^x - 1` for `690 ≤ x·λ`, up to overflow (`sqBase_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.BaseTiny
public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
import Mathri.Expm1.F64.AnyMode.NoFma.Big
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
import Mathri.Expm1.F64.AnyMode.NoFma.Square

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 4000 in
/-- The square of a base's kernel on `x/2`: `b^x + c = W·2^(2ie)` with `y` faithful to `W`. -/
theorem sqBase_core {B : BaseW} {ker : BaseKer} {lam T₀ F bnd : ℝ}
    (hB : BaseOK B ker lam T₀ F bnd) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h0 : 690 ≤ val x * lam) (h1 : val x * lam ≤ 711)
    (hbnd : |val x / 2| < bnd) {c : ℝ} (hc : |c| ≤ 2)
    {r : Binary64 × Binary64 × BitVec 64}
    (hr : r = ker m (ExecFloat.Binary.mul x (d64 wHalfE) m)) :
    ∃ (ie : ℤ) (W : ℝ), 495 ≤ ie ∧ ie ≤ 514 ∧ Fin64 (powW (armK r.2.2)) ∧
      val (powW (armK r.2.2)) = 2 ^ ie ∧ Fin64 (sqNfY m r.1 r.2.1) ∧ 97 / 100 ≤ W ∧ W ≤ 5 ∧
      Real.exp (val x * lam) + c = W * 2 ^ (2 * ie) ∧ |val (sqNfY m r.1 r.2.1) - W| ≤ ulp W ∧
      |val (sqNfY m r.1 r.2.1) - W| ≤ 1 / 2 ^ 49 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fH, vH⟩ : Fin64 (d64 wHalfE) ∧ val (d64 wHalfE) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := wHalfE) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  set X := val x with hX
  set t := X * lam with htd
  have hXpos : 0 < X := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hlam0.le
    linarith only [this, h0, htd]
  have hXle : X ≤ 2000 := by
    have := mul_le_mul_of_nonneg_left hB.lam_lo hXpos.le
    rw [← htd] at this
    linarith only [this, h1]
  have hXH : X * val (d64 wHalfE) = X / 2 := by rw [vH]; ring
  have gh : OnGrid (X / 2) := onGrid_half (onGrid_val hx) (le_trans (by
    refine le_trans (b := (1 / 2 : ℝ)) (le_trans (zpow_le_zpow_right₀ (by norm_num)
      (by norm_num : (-1000 : ℤ) ≤ -1)) (by norm_num)) ?_
    rw [abs_of_pos hXpos]
    have h3 : t ≤ X * (231 / 100) := by
      rw [htd]; exact mul_le_mul_of_nonneg_left hB.lam_hi hXpos.le
    linarith only [h3, h0]) le_rfl)
  obtain ⟨fh, vh⟩ := mulM_exact m hx fH (by
    rw [← hX, hXH, abs_of_pos (half_pos hXpos)]
    exact le_trans (by linarith only [hXle, show (1000 : ℝ) ≤ 2 ^ 100 by norm_num]) big)
    (by rw [← hX, hXH]; exact gh)
  rw [← hX, hXH] at vh
  obtain ⟨ie, hie1, hie2, hsc, fth, ffl, t1, t2, hfl, hv⟩ := hB.kerSpec m _ fh (by
    rw [vh]; exact hbnd)
  simp only [← hr, vh] at hsc fth ffl t1 t2 hfl hv
  set th := r.1 with hth
  set fl := r.2.1 with hfld
  set sb := r.2.2 with hsb
  have eT : Real.exp (X / 2 * lam) * 2 ^ (-ie) = (2 : ℝ) ^ (t / 2 / Real.log 2 - ie) := by
    rw [show X / 2 * lam = t / 2 by rw [htd]; ring, Mathri.Real.exp_eq_two_rpow, sub_eq_add_neg,
      Mathri.Real.two_rpow_add, ← Int.cast_neg, Real.rpow_intCast]
  rw [eT] at hv
  set T := (2 : ℝ) ^ (t / 2 / Real.log 2 - ie) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  have hS : |val th + val fl - T| ≤ 1 / 2 ^ 60 := by
    refine hv.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left t2 (by norm_num)) (by norm_num)
  have hfl' : |val fl| ≤ 1 / 2 ^ 11 := by
    refine hfl.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact t2.trans (by norm_num)
  -- the exponent
  have hTlo : 99 / 100 ≤ T := by
    have a := (abs_le.1 hS).2
    have b := (abs_le.1 hfl').1
    linarith only [a, b, t1, show (1 : ℝ) / 2 ^ 11 + 1 / 2 ^ 60 ≤ 1 / 100 by norm_num]
  have hThi : T ≤ 201 / 100 := by
    have a := (abs_le.1 hS).1
    have b := (abs_le.1 hfl').2
    linarith only [a, b, t2, show (1 : ℝ) / 2 ^ 11 + 1 / 2 ^ 60 ≤ 1 / 100 by norm_num,
      show val th + val fl - T = -(T - val th - val fl) by ring]
  have hq0 : 497 < t / 2 / Real.log 2 := by
    rw [lt_div_iff₀ (by linarith only [l1])]; linarith only [h0, l2]
  have hq1 : t / 2 / Real.log 2 ≤ 513 := by
    rw [div_le_iff₀ (by linarith only [l1])]
    linarith only [h1, l1]
  have hie3 : 495 ≤ ie := by
    by_contra h
    have h' : (ie : ℝ) ≤ 494 := by exact_mod_cast (by omega : ie ≤ 494)
    have : (2 : ℝ) ^ (2 : ℝ) ≤ T :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h', hq0])
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
    linarith only [this, hThi]
  have hie4 : ie ≤ 514 := by
    by_contra h
    have h' : (515 : ℝ) ≤ ie := by exact_mod_cast (by omega : 515 ≤ ie)
    have : T ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h', hq1])
    rw [Real.rpow_neg_one] at this
    linarith only [this, hTlo]
  have hexp : Real.exp t = T ^ 2 * 2 ^ (2 * ie) := by
    rw [Mathri.Real.exp_eq_two_rpow, hTd, sq, ← Real.rpow_add (by norm_num),
      ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  obtain ⟨fp, fL, hsq, hla, hp99, hp5⟩ := sqNf_pl m fth ffl t1 t2 hfl'
  set p := ExecFloat.Binary.mul th th m with hpd
  set l := ExecFloat.Binary.add (peM m false th th p)
    (ExecFloat.Binary.mul fl (ExecFloat.Binary.add (ExecFloat.Binary.add th th m) fl m) m) m with hld
  have hta : |val th| ≤ 2 := by rw [abs_of_nonneg (by linarith only [t1])]; exact t2
  have hsq2 : |(val th + val fl) ^ 2 - T ^ 2| ≤ 1 / 2 ^ 57 := by
    have e1 : (val th + val fl) ^ 2 - T ^ 2 =
        (val th + val fl - T) * (val th + val fl + T) := by ring
    have h3 : |val th + val fl + T| ≤ 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hT0]
      have := (abs_add_le (val th) (val fl)).trans (add_le_add hta hfl')
      linarith only [this, hThi, show (1 : ℝ) / 2 ^ 11 ≤ 1 by norm_num]
    rw [e1, abs_mul]
    exact (mul_le_mul hS h3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set δ := c * (2 : ℝ) ^ (-(2 * ie)) with hδ
  have hδ1 : |δ| ≤ 1 / 2 ^ 900 := by
    rw [hδ, abs_mul, abs_of_pos (two_zpow_pos _)]
    have h2 : (2 : ℝ) ^ (-(2 * ie)) ≤ 1 / 2 ^ 901 := by
      rw [show (1 : ℝ) / 2 ^ 901 = 2 ^ (-901 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul hc h2 (two_zpow_pos _).le (by norm_num)).trans (by norm_num)
  set W := T ^ 2 + δ with hW
  have hWv : Real.exp t + c = W * 2 ^ (2 * ie) := by
    rw [hexp, hW, add_mul, hδ, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero,
      mul_one]
  have hT2 : 98 / 100 ≤ T ^ 2 := by
    refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTlo 2)
  have hW0 : 97 / 100 ≤ W := by
    have := (abs_le.1 hδ1).1
    rw [hW]; linarith only [hT2, this, show (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 by norm_num]
  have herr : |val p + val l - W| ≤ 1 / 2 ^ 55 := by
    have e1 : val p + val l - W = (val p + val l - (val th + val fl) ^ 2) +
        ((val th + val fl) ^ 2 - T ^ 2) - δ := by rw [hW]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add hsq hsq2)) hδ1).trans (by norm_num)
  have hpa : |val p| = val p := abs_of_nonneg (by linarith only [hp99])
  have hWa : |W| = W := abs_of_nonneg (by linarith only [hW0])
  have z1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have z1000' : (5 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    refine le_trans (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fy, ey⟩ := fixDD_faithful hm (h := p) (l := l) (v := W) fp fL
    (by rw [hpa]; exact z1000.trans (le_trans (by norm_num) hp99)) (by rw [hpa]; exact hp5.trans z1000')
    (by rw [hpa]; linarith only [hla, hp99, show (1 : ℝ) / 2 ^ 5 ≤ 99 / 100 / 4 by norm_num])
    (by rw [hWa]; exact z1000.trans (le_trans (by norm_num) hW0)) (by
      rw [hWa]
      refine herr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hW0 (by norm_num)))
      norm_num)
  set y := fixDD m p l with hyd
  have huW : ulp W ≤ 1 / 2 ^ 49 := by
    have hW0' : W ≠ 0 := by linarith only [hW0]
    have hW5 : |W| < 2 ^ (3 : ℤ) := by
      rw [hWa, hW]
      have := pow_le_pow_left₀ hT0.le hThi 2
      have h9 := (abs_le.1 hδ1).2
      linarith only [this, h9, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num,
        show (201 / 100 : ℝ) ^ 2 + 1 / 2 ^ 900 < 8 by norm_num]
    have := ulp_le_of_lt hW0' (E := 3) (by norm_num) hW5
    exact this.trans (by norm_num)
  have hyW : |val y - W| ≤ 1 / 2 ^ 49 := ey.trans huW
  have hW5 : W ≤ 5 := by
    have h2 := pow_le_pow_left₀ hT0.le hThi 2
    have h9 := (abs_le.1 hδ1).2
    rw [hW]
    linarith only [h2, h9, show (201 / 100 : ℝ) ^ 2 + 1 / 2 ^ 900 ≤ 5 by norm_num]
  obtain ⟨ft, vt⟩ := powW_spec hsc (k := ie) (by omega) (by omega)
  exact ⟨ie, W, hie3, hie4, ft, vt, fy, hW0, hW5, hWv, ey, hyW⟩

/-- The end next to overflow. -/
theorem sqBase_spec {B : BaseW} {ker : BaseKer} {lam T₀ F bnd : ℝ}
    (hB : BaseOK B ker lam T₀ F bnd) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h0 : 690 ≤ val x * lam)
    (h1 : val x * lam + 1 / 2 ^ 46 ≤ 1024 * Real.log 2) (hbnd : |val x / 2| < bnd)
    {r : Binary64 × Binary64 × BitVec 64}
    (hr : r = ker m (ExecFloat.Binary.mul x (d64 wHalfE) m)) :
    Fin64 (emNfSq m r.1 r.2.1 r.2.2) ∧
      |val (emNfSq m r.1 r.2.1 r.2.2) - (Real.exp (val x * lam) - 1)| ≤ ulp (Real.exp (val x * lam) - 1) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have h711 : val x * lam ≤ 711 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 46 := by positivity
    linarith only [h1, l2, this]
  obtain ⟨ie, W, i1, i2, ft, vt, fy, w0, w5, wv, ey, ey'⟩ :=
    sqBase_core hB hm hx h0 h711 hbnd (c := -1) (by norm_num) hr
  have htop : (Real.exp (val x * lam) + -1) / 2 ^ 0 ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by
    have a : Real.exp (val x * lam) ≤ Real.exp (1024 * Real.log 2) * Real.exp (-(1 / 2 ^ 46)) := by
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
