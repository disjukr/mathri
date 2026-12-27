/-
The tail of `erfinv` and `erfcinv` in the caller's mode: `σ = -log u` in two words from the kernel
of the FMA-free `log`, then the row of the table.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Kern
public import Mathri.Special.Erfinv.F64.AnyMode.Rows
public import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.Log.F64.AnyMode.NoFma.Fns
import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.CR.FastTable
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.Log2.F64.Red
import Mathri.Special.Erfinv.F64.Cert
public import Mathri.Special.Erfinv.F64.AnyMode.TailEnd

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange Mathri.Log
open Mathri.Log.F64.AnyMode.NoFma.Inst (P N hP hcE)

set_option exponentiation.threshold 2000

private theorem hu2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

private theorem hη : 2 * η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num,
    show η = 2 ^ (-1075 : ℤ) from rfl, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big1023 : (100000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num

/-- **A positive normal `u ≤ 1/2`.** -/
theorem tailDM_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x)
    (h2 : val x ≤ 1 / 2) :
    Fin64 (tailDM m F64.Data.T x) ∧ 2 / 5 ≤ erfcInv (val x) ∧
      |val (tailDM m F64.Data.T x) - erfcInv (val x)| ≤ 35 / 10 / 2 ^ 53 * erfcInv (val x) ∧
      Row m (lnaH m true P N x) (lnaL m true P N x) := by
  have hpos : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) hn
  have h1 : val x ≠ 1 := by intro h; rw [h] at h2; norm_num at h2
  obtain ⟨E, hV⟩ := lna_end m Mathri.Log.F64.CR.FastData.poly hcE (lna_front m hP (e := true) (fun _ => rfl) hx hn h1).1
  have hV := hV (by push_cast; norm_num)
  rw [div_one] at hV E
  have hmin : 1 / 2 ^ 1074 ≤ val x := by
    refine le_trans ?_ hn
    rw [show (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have M0 := E.hM0
  have hh := E.hh
  refine endM_spec m hpos h2 hmin E.fh E.fl E.hlh (by
    change _ ≤ |val (lnaHi m (lnaS m P x) (lnaT m true P N x))|
    have e : (1 : ℝ) / 2 ^ 62 ≤ 99 / 100 * (1 / 2 ^ 60) := by norm_num
    linarith only [hh, M0, e]) (hV.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-- **A subnormal `u`.** -/
theorem tailSubM_spec (m : Mode) {x : Binary64} (hs : 1 ≤ ExecFloat.Binary.toNatBits x ∧
    ExecFloat.Binary.toNatBits x < 2 ^ 52) :
    Fin64 (tailSubM m F64.Data.T x) ∧ 2 / 5 ≤ erfcInv (val x) ∧
      |val (tailSubM m F64.Data.T x) - erfcInv (val x)| ≤
        35 / 10 / 2 ^ 53 * erfcInv (val x) ∧
      let xp := mul64M m x (d64 Mathri.Log2.w2p52)
      Row m (sub64M m (lnaH m true P N xp) (c52M m))
        (add64M m (sub64M m (sub64M m (lnaH m true P N xp) (sub64M m (lnaH m true P N xp) (c52M m)))
          (c52M m)) (sub64M m (lnaL m true P N xp) (mul64M m (d64 lnaW52) (d64 P.wCL)))) := by
  obtain ⟨hx, hpos⟩ := lna_pos (x := x) ⟨hs.1, lt_trans hs.2 (by norm_num)⟩
  obtain ⟨fxp, vxp, hxp1, hxp2⟩ := lna_xp m hs
  unfold tailSubM
  dsimp only
  change Fin64 (mul64M m x (d64 Mathri.Log2.w2p52)) at fxp
  change val (mul64M m x (d64 Mathri.Log2.w2p52)) = _ at vxp
  change _ ≤ val (mul64M m x (d64 Mathri.Log2.w2p52)) at hxp1
  change val (mul64M m x (d64 Mathri.Log2.w2p52)) < _ at hxp2
  set xp := mul64M m x (d64 Mathri.Log2.w2p52)
  obtain ⟨⟨_, _, ch, cl, _, _, hI⟩, -⟩ := hP.all
  obtain ⟨hL1, hL2, ⟨n, hn⟩, hch0, hch1, hcl, hll, -⟩ := Mathri.Log.lfBase_spec hI.base hI.hL
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨dch, dcl⟩, -⟩, -⟩ := hd
  obtain ⟨fCH, vCH⟩ := of_decodes dch
  obtain ⟨fCL, vCL⟩ := of_decodes dcl
  obtain ⟨f52, v52⟩ := of_decodes (w := lnaW52) (q := 52) (by decide +kernel)
  push_cast at v52
  have hx1 : val xp ≠ 1 := by
    intro h; rw [h] at hxp2
    have : (2 : ℝ) ^ (-970 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, hxp2]
  obtain ⟨E, hV⟩ := lna_end m Mathri.Log.F64.CR.FastData.poly hcE (lna_front m hP (e := true) (fun _ => rfl) fxp hxp1 hx1).1
  have hV := hV (by push_cast; norm_num)
  rw [div_one] at hV E
  set h := lnaH m true P N xp with hhd
  set l := lnaL m true P N xp with hld
  change LNAEnd h l _ _ _ at E
  change |val h + val l - _| ≤ _ at hV
  set Yp := Real.log (val xp) with hYp
  have g1 := Mathri.Real.log2_gt
  have g2 := Mathri.Real.log2_lt
  have hlog : Real.log (val x) = Yp - 52 * Real.log 2 := by
    rw [hYp, vxp, Real.log_mul hpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hYp1 : Yp ≤ -600 := by
    have := Real.log_le_log (lt_of_lt_of_le (two_zpow_pos _) hxp1) hxp2.le
    rw [Real.log_zpow, ← hYp] at this; push_cast at this; linarith only [this, g1]
  have hYp2 : -720 ≤ Yp := by
    have := Real.log_le_log (two_zpow_pos (-1022)) hxp1
    rw [Real.log_zpow, ← hYp] at this; push_cast at this; linarith only [this, g2]
  have hYpa : |Yp| = -Yp := abs_of_neg (by linarith only [hYp1])
  rw [hYpa] at hV
  have hVs : |val h + val l - Yp| ≤ 1 / 2 ^ 40 := by
    refine hV.trans ((mul_le_mul_of_nonneg_left (show -Yp ≤ 720 by linarith only [hYp2])
      (by norm_num)).trans (by norm_num))
  have bl : |val l| ≤ 1 := E.hl
  have e40 : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
  have hh1 : -725 ≤ val h ∧ val h ≤ -598 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hVs
    obtain ⟨b1, b2⟩ := abs_le.1 bl
    constructor <;> linarith only [a1, a2, b1, b2, hYp1, hYp2, e40]
  -- `C = 52·wCH`, and `H = h - C`, exact
  have big := big1023
  have le1023 : ∀ {y : ℝ}, |y| ≤ 100000 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans big
  have hch1' : (ch : ℝ) ≤ 1 := by exact_mod_cast hch1
  have hch0' : (0 : ℝ) ≤ ch := by exact_mod_cast hch0
  have hC0 : 0 ≤ 52 * (ch : ℝ) := by linarith only [hch0']
  have hC1 : 52 * (ch : ℝ) ≤ 52 := by linarith only [hch1']
  have eC : 52 * (ch : ℝ) = ((52 * n : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
    rw [hn]; push_cast; ring
  have gC : OnGrid (52 * (ch : ℝ)) := by
    rw [eC]
    refine onGrid_of_int_le _ _ ?_ (by norm_num)
    have h1 : (n : ℝ) ≤ 2 ^ 42 := by
      rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch1'; linarith only [hch1']
    have h2 : n ≤ 2 ^ 42 := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ n := by
      rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch0'; linarith only [hch0']
    have h4 : 0 ≤ n := by exact_mod_cast h3
    rw [abs_of_nonneg (by omega)]; omega
  obtain ⟨fC, vC⟩ := mulM_exact m f52 fCH (le1023 (by
    rw [v52, vCH, abs_of_nonneg hC0]; linarith only [hC1])) (by rw [v52, vCH]; exact gC)
  rw [v52, vCH] at vC
  change Fin64 (c52M m) at fC
  change val (c52M m) = _ at vC
  set C := c52M m
  have gH : OnGrid (val h - val C) := by
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val E.fh) 9 (by
      rw [abs_of_neg (by linarith only [hh1.2])]; norm_num; linarith only [hh1.2])
    have e : val h - val C = ((k - 104 * n : ℤ) : ℝ) * 2 ^ (-43 : ℤ) := by
      rw [hk, vC, eC, show (9 : ℤ) - 52 = -43 by norm_num,
        show (2 : ℝ) ^ (-42 : ℤ) = 2 * 2 ^ (-43 : ℤ) by rw [← zpow_one_add₀ (by norm_num)]; norm_num]
      push_cast; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have h1 : |val h - val C| < 1024 := by
      rw [vC, abs_lt]; constructor <;> linarith only [hh1.1, hh1.2, hC0, hC1]
    rw [e, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at h1
    have h2 : |((k - 104 * n : ℤ) : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := by
      have e3 : (1024 : ℝ) = ((2 ^ 53 : ℤ) : ℝ) * 2 ^ (-43 : ℤ) := by norm_num
      rw [e3] at h1
      exact lt_of_mul_lt_mul_right h1 (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
    rw [← Int.cast_abs] at h2
    exact Int.cast_lt.1 h2
  have hhC : |val h - val C| ≤ 1000 := by
    rw [vC, abs_le]; constructor <;> linarith only [hh1.1, hh1.2, hC0, hC1]
  obtain ⟨fH, vH⟩ := subM_exact m E.fh fC (le1023 (hhC.trans (by norm_num))) gH
  change Fin64 (sub64M m h C) at fH
  change val (sub64M m h C) = _ at vH
  set H := sub64M m h C
  have eD : val h - val H = val C := by rw [vH]; ring
  have bC : |val C| ≤ 52 := by rw [vC, abs_of_nonneg hC0]; exact hC1
  obtain ⟨fD, vD⟩ := subM_exact m E.fh fH (le1023 (by rw [eD]; exact bC.trans (by norm_num)))
    (by rw [eD]; exact onGrid_val fC)
  change Fin64 (sub64M m h H) at fD
  change val (sub64M m h H) = _ at vD
  set D := sub64M m h H
  have eD0 : val D - val C = 0 := by rw [vD, eD]; ring
  obtain ⟨f1, v1⟩ := subM_exact m fD fC (le1023 (by rw [eD0]; norm_num))
    (by rw [eD0]; exact onGrid_zero)
  change Fin64 (sub64M m D C) at f1
  change val (sub64M m D C) = _ at v1
  set q1 := sub64M m D C
  rw [eD0] at v1
  -- `q2 ~ 52·wCL`
  have hcl52 : |52 * (cl : ℝ)| ≤ 1 / 2 ^ 36 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52)]
    exact (mul_le_mul_of_nonneg_left hcl (by norm_num)).trans (by norm_num)
  obtain ⟨f2, e2⟩ := mulM_err m f52 fCL (le1023 (by
    rw [v52, vCL]; exact hcl52.trans (by norm_num)))
  change Fin64 (mul64M m (d64 lnaW52) (d64 P.wCL)) at f2
  change |val (mul64M m (d64 lnaW52) (d64 P.wCL)) - _| ≤ _ at e2
  set q2 := mul64M m (d64 lnaW52) (d64 P.wCL)
  rw [v52, vCL, hu2] at e2
  have d2 := e2.trans (add_le_add (mul_le_mul_of_nonneg_left hcl52 (by positivity)) hη)
  have d2' : |val q2 - 52 * cl| ≤ 1 / 2 ^ 80 := d2.trans (by norm_num)
  have b2 : |val q2| ≤ 1 / 2 ^ 35 := by
    have := abs_sub_abs_le_abs_sub (val q2) (52 * cl)
    have e : (1 : ℝ) / 2 ^ 80 + 1 / 2 ^ 36 ≤ 1 / 2 ^ 35 := by norm_num
    linarith only [this, d2', hcl52, e]
  have hl2 : |val l - val q2| ≤ 2 := by
    have := abs_sub (val l) (val q2)
    have e : (1 : ℝ) / 2 ^ 35 ≤ 1 := by norm_num
    linarith only [this, bl, b2, e]
  obtain ⟨f3, e3⟩ := subM_err m E.fl f2 (le1023 (hl2.trans (by norm_num)))
  change Fin64 (sub64M m l q2) at f3
  change |val (sub64M m l q2) - _| ≤ _ at e3
  set q3 := sub64M m l q2
  rw [hu2] at e3
  have d3 := e3.trans (add_le_add (mul_le_mul_of_nonneg_left hl2 (by positivity)) hη)
  have d3' : |val q3 - (val l - val q2)| ≤ 1 / 2 ^ 50 := d3.trans (by norm_num)
  have h13 : val q1 + val q3 = val q3 := by rw [v1]; ring
  have b3 : |val q3| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val q3) (val l - val q2)
    have e : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [this, d3', hl2, e]
  have g3 : OnGrid (val q1 + val q3) := by rw [h13]; exact onGrid_val f3
  obtain ⟨f4, v4⟩ := addM_spec m f1 f3 (le1023 (by rw [h13]; exact b3.trans (by norm_num)))
  change Fin64 (add64M m q1 q3) at f4
  change val (add64M m q1 q3) = _ at v4
  set l' := add64M m q1 q3
  rw [roundAtM_of_onGrid m g3, h13] at v4
  -- the sum
  have hll' : |52 * (ch : ℝ) + 52 * cl - 52 * Real.log 2| ≤ 1 / 2 ^ 80 := by
    have h1 : |((ch : ℝ) + cl) * 1 - Real.log 2| ≤ 1 / 2 ^ 93 := hll
    rw [mul_one] at h1
    rw [show 52 * (ch : ℝ) + 52 * cl - 52 * Real.log 2 = 52 * ((ch + cl) - Real.log 2) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52)]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
  have hY : Real.log (val x) ≤ -708 := by
    have h1 := (word_cmp hx (c := 2 ^ 52) (by norm_num)).1 (by
      rw [Nat.mod_eq_of_lt (lt_trans hs.2 (by norm_num))]; exact hs.2)
    have e : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [e, abs_of_pos hpos] at h1
    have := Real.log_le_log hpos h1.le
    rw [Real.log_zpow] at this; push_cast at this; linarith only [this, g1]
  have hYa : |Real.log (val x)| = -Real.log (val x) := abs_of_neg (by linarith only [hY])
  have hres : |val H + val l' - Real.log (val x)| ≤
      (1 / 2 ^ 54 - 1 / 2 ^ 61) * |Real.log (val x)| := by
    have e : val H + val l' - Real.log (val x) = (val h + val l - Yp) +
        (val q3 - (val l - val q2)) - (val q2 - 52 * cl) -
        (52 * (ch : ℝ) + 52 * cl - 52 * Real.log 2) := by
      rw [v4, vH, hlog, vC]; ring
    rw [e, hYa]
    have a1 := abs_sub ((val h + val l - Yp) + (val q3 - (val l - val q2)) - (val q2 - 52 * cl))
      (52 * (ch : ℝ) + 52 * cl - 52 * Real.log 2)
    have a2 := abs_sub ((val h + val l - Yp) + (val q3 - (val l - val q2))) (val q2 - 52 * cl)
    have a3 := abs_add_le (val h + val l - Yp) (val q3 - (val l - val q2))
    have h5 : -Yp ≤ -Real.log (val x) - 36 := by rw [hlog]; linarith only [g1]
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60 by norm_num)
    have h7 : (1 : ℝ) / 2 ^ 80 + 1 / 2 ^ 80 + 1 / 2 ^ 50 ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * 36 := by
      norm_num
    have h8 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 ≤ 1 / 2 ^ 54 - 1 / 2 ^ 61 by norm_num)
      (show (0 : ℝ) ≤ -Real.log (val x) by linarith only [hY])
    rw [mul_sub] at h6
    linarith only [a1, a2, a3, hV, d2', d3', hll', h6, h7, h8]
  have bl' : |val l'| ≤ 3 := by rw [v4]; exact b3
  have bH : 500 ≤ |val H| := by
    rw [vH, vC, abs_of_neg (by linarith only [hh1.2, hC0])]; linarith only [hh1.2, hC0]
  have hmin : 1 / 2 ^ 1074 ≤ val x := by
    rw [show (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) by norm_num]; exact Mathri.Log2.f64_pos_ge hx hpos
  have h2 : val x ≤ 1 / 2 := by
    by_contra h
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (not_le.1 h).le
    rw [one_div, Real.log_inv] at this
    linarith only [this, hY, g2]
  exact endM_spec m hpos h2 hmin fH f4 (bl'.trans (by linarith only [bH]))
    (le_trans (by norm_num) bH) hres

end Mathri.Special.Erfinv.F64.AnyMode
