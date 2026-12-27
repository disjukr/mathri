/-
`Mathri.Expm1.bxTinyNf` with a normal result (`scaledNf_spec`): the double-double of `x·λ`, scaled
by `2^540` and back.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Expm1.F64.AnyMode.BaseTiny
import Mathri.Expm1.F64.AnyMode.NoFma.BaseDD
import Mathri.F64.ModeZiv
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Expm1.F64.Poly

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^540` and `2^-540`. -/
private theorem big_wordsNf : (Fin64 (d64 wUp540) ∧ val (d64 wUp540) = 2 ^ (540 : ℤ)) ∧
    Fin64 (d64 wDn540) ∧ val (d64 wDn540) = 2 ^ (-540 : ℤ) := by
  constructor
  · obtain ⟨f, v⟩ := of_decodes (w := wUp540) (q := 2 ^ (540 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := wDn540) (q := 2 ^ (-540 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩

/-- **Below `2^-56`**, with a normal result: the double-double, scaled. -/
theorem scaledNf_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h0 : (B.aSub.toNat : ℝ) * 2 ^ (-1074 : ℤ) ≤ |val x|)
    (h1 : |val x| ≤ 1 / 2 ^ 56) :
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    let out := ExecFloat.Binary.mul (fixDD m (bxH B m X) (bxLNf B m X)) (d64 wDn540) m
    Fin64 out ∧ |val out - (Real.exp (val x * lam) - 1)| ≤ ulp (Real.exp (val x * lam) - 1) := by
  intro X out
  obtain ⟨⟨fU, vU⟩, fD, vD⟩ := big_wordsNf
  set t := val x * lam with htd
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := two_zpow_pos _
  have hX51 : (2 : ℝ) ^ (-1023 : ℤ) ≤ |val x| := by
    refine le_trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hB.sub_lo : (2 : ℝ) ^ 51 ≤ B.aSub.toNat) hp.le)) h0
    rw [show (2 : ℝ) ^ 51 = 2 ^ (51 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have xpos : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) hX51
  have P0 : (0 : ℝ) < 2 ^ (540 : ℤ) := two_zpow_pos _
  -- `X = x·2^600`
  have g : OnGrid (val x * 2 ^ (540 : ℤ)) := by
    obtain ⟨M, e, hv, hM, he⟩ := onGrid_val hx
    refine ⟨M, e + 540, ?_, hM, by omega⟩
    rw [hv, zpow_add₀ (by norm_num), mul_assoc]
  have aX : |val x * 2 ^ (540 : ℤ)| = |val x| * 2 ^ (540 : ℤ) := by
    rw [abs_mul, abs_of_pos P0]
  have xs : |val x| * 2 ^ (540 : ℤ) ≤ 2 ^ (500 : ℕ) := by
    have := mul_le_mul_of_nonneg_right h1 P0.le
    refine this.trans ?_
    rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
      ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ (500 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (500 : ℕ) = 2 ^ (500 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fX, vX⟩ := mulM_exact m hx fU (by rw [vU, aX]; exact xs.trans big) (by rw [vU]; exact g)
  rw [vU] at vX
  have X500 : 1 / 2 ^ 484 ≤ |val X| := by
    change 1 / 2 ^ 484 ≤ |val (ExecFloat.Binary.mul x (d64 wUp540) m)|
    rw [vX, aX]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hX51 P0.le)
    rw [← zpow_add₀ (by norm_num), show (1 : ℝ) / 2 ^ 484 = 2 ^ (-484 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have X600 : |val X| ≤ 2 ^ 500 := by
    change |val (ExecFloat.Binary.mul x (d64 wUp540) m)| ≤ 2 ^ 500
    rw [vX, aX]; exact xs
  obtain ⟨fh, fL, e1, -, el⟩ := ddNf_spec hB m fX X500 X600
  have vX' : val X = val x * 2 ^ (540 : ℤ) := vX
  set yh := bxH B m X with hyh
  set yl := bxLNf B m X with hyl
  set V := (Real.exp t - 1) * 2 ^ (540 : ℤ) with hVd
  set a := |t| * 2 ^ (540 : ℤ) with had
  have atx : |t| = |val x| * lam := by rw [htd, abs_mul, abs_of_pos hlam0]
  have tpos : 0 < |t| := by rw [atx]; exact mul_pos xpos hlam0
  have apos : 0 < a := mul_pos tpos P0
  have t56 : |t| ≤ 231 / 100 / 2 ^ 56 := by
    rw [atx]
    have := mul_le_mul h1 hB.lam_hi hlam0.le (by positivity)
    refine this.trans_eq ?_
    ring
  have tle : |t| ≤ 1 / 2 ^ 54 := t56.trans (by norm_num)
  have t1 : |t| ≤ 1 := tle.trans (by norm_num)
  have d2 := Real.abs_exp_sub_one_sub_id_le t1
  rw [← sq_abs] at d2
  have d3 : |Real.exp t - 1 - t| ≤ |t| * (231 / 100 / 2 ^ 56) := by
    refine d2.trans ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left t56 (abs_nonneg _)
  have aXl : |val X| * lam = a := by
    rw [vX', aX, had, atx]; ring
  have Xa : |val X| ≤ a * (145 / 100) := by
    have := mul_le_mul_of_nonneg_left hB.lam_lo (abs_nonneg (val X))
    rw [aXl] at this
    linarith only [this, apos]
  have e3 : |V - val X * lam| ≤ a * (231 / 100 / 2 ^ 56) := by
    have e : V - val X * lam = (Real.exp t - 1 - t) * 2 ^ (540 : ℤ) := by
      rw [hVd, vX', htd]; ring
    rw [e, abs_mul, abs_of_pos P0, had]
    refine (mul_le_mul_of_nonneg_right d3 P0.le).trans_eq ?_
    ring
  have aX0 : |val X * lam| = a := by rw [abs_mul, abs_of_pos hlam0, aXl]
  have Vlo : a * (1 - 1 / 2 ^ 54) ≤ |V| := by
    have h := abs_sub_abs_le_abs_sub (val X * lam) V
    rw [abs_sub_comm (val X * lam), aX0] at h
    have : (231 : ℝ) / 100 / 2 ^ 56 ≤ 1 / 2 ^ 54 := by norm_num
    have := mul_le_mul_of_nonneg_left this apos.le
    linarith only [h, e3, this]
  have err : |val yh + val yl - V| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V| := by
    have h := abs_sub_le (val yh + val yl) (val X * lam) V
    rw [abs_sub_comm (val X * lam)] at h
    have h2 : |val X| / 2 ^ 101 ≤ a * (145 / 100) / 2 ^ 101 :=
      div_le_div_of_nonneg_right Xa (by positivity)
    have h3 := mul_le_mul_of_nonneg_left Vlo
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
    linarith only [h, e1, h2, e3, h3, apos]
  have alow : (2 : ℝ) ^ (-484 : ℤ) ≤ a := by
    have h69 : (2 : ℝ) ^ (-1024 : ℤ) ≤ |t| := by
      rw [atx]
      have := mul_le_mul_of_nonneg_left hB.lam_lo (abs_nonneg (val x))
      refine le_trans ?_ this
      have e : (2 : ℝ) ^ (-1024 : ℤ) = 2 ^ (-1023 : ℤ) * (1 / 2) := by
        rw [show (-1024 : ℤ) = -1023 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [e]
      exact mul_le_mul hX51 (by norm_num) (by norm_num) (abs_nonneg _)
    rw [show (-484 : ℤ) = -1024 + 540 by norm_num, zpow_add₀ (by norm_num), had]
    exact mul_le_mul_of_nonneg_right h69 P0.le
  have q1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-484 : ℤ) / 2 := by
    rw [show (2 : ℝ) ^ (-484 : ℤ) / 2 = 2 ^ (-485 : ℤ) by
      rw [show (-485 : ℤ) = -484 + -1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have Vlow : (2 : ℝ) ^ (-484 : ℤ) / 2 ≤ |V| := by
    have h54 : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 54 := by norm_num
    have := mul_le_mul alow h54 (by norm_num) apos.le
    linarith only [this, Vlo]
  have yhlo : (2 : ℝ) ^ (-484 : ℤ) / 2 ≤ |val yh| := by
    have h := abs_sub_abs_le_abs_sub V (val yh + val yl)
    rw [abs_sub_comm V] at h
    have h2 : |val yl| ≤ a * (1 / 2 ^ 40) := by
      refine el.trans ?_
      have := mul_le_mul_of_nonneg_right Xa (by positivity : (0 : ℝ) ≤ 8 / 2 ^ 52)
      linarith only [this, apos]
    have h3 := abs_add_le (val yh) (val yl)
    have h5 : |V| ≤ a * (1 + 1 / 2 ^ 50) := by
      have h := abs_sub_abs_le_abs_sub V (val X * lam)
      rw [aX0] at h
      have : (231 : ℝ) / 100 / 2 ^ 56 ≤ 1 / 2 ^ 50 := by norm_num
      have := mul_le_mul_of_nonneg_left this apos.le
      linarith only [h, e3, this]
    have h6 := mul_le_mul_of_nonneg_left h5
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
    generalize (2 : ℝ) ^ (-484 : ℤ) = Q at alow ⊢
    linarith only [h, err, h2, h3, h6, Vlo, alow, apos]
  have yhhi : |val yh| ≤ 2 ^ (1000 : ℤ) := by
    obtain ⟨-, -, -, e2, -⟩ := ddNf_spec hB m fX X500 X600
    have h := abs_sub_abs_le_abs_sub (val yh) (val X * lam)
    rw [aX0] at h
    rw [← hyh] at e2
    have a1 : a ≤ 2 ^ 543 := by
      rw [← aXl]
      have := mul_le_mul (X600.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 500 ≤ 540))) hB.lam_hi hlam0.le (by positivity)
      refine this.trans ?_
      rw [show (2 : ℝ) ^ 543 = 2 ^ 540 * 8 by
        rw [show (543 : ℕ) = 540 + 3 from rfl, pow_add]; norm_num]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have a2 : |val X| * (7 / 2 ^ 52) ≤ a := by
      have := mul_le_mul_of_nonneg_right Xa (by positivity : (0 : ℝ) ≤ 7 / 2 ^ 52)
      linarith only [this, apos]
    have a3 : (2 : ℝ) ^ 544 ≤ 2 ^ (1000 : ℤ) := by
      rw [show (2 : ℝ) ^ 544 = 2 ^ (544 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a4 : (2 : ℝ) ^ 543 + 2 ^ 543 = 2 ^ 544 := by
      rw [show (544 : ℕ) = 543 + 1 from rfl, pow_succ]; ring
    linarith only [h, e2, a1, a2, a3, a4]
  have yll : |val yl| ≤ |val yh| / 4 := by
    have h2 : |val yl| ≤ a * (1 / 2 ^ 40) := by
      refine el.trans ?_
      have := mul_le_mul_of_nonneg_right Xa (by positivity : (0 : ℝ) ≤ 8 / 2 ^ 52)
      linarith only [this, apos]
    obtain ⟨-, -, -, e2, -⟩ := ddNf_spec hB m fX X500 X600
    rw [← hyh] at e2
    have h := abs_sub_abs_le_abs_sub (val X * lam) (val yh)
    rw [abs_sub_comm (val X * lam), aX0] at h
    have a2 : |val X| * (7 / 2 ^ 52) ≤ a * (1 / 2 ^ 40) := by
      have := mul_le_mul_of_nonneg_right Xa (by positivity : (0 : ℝ) ≤ 7 / 2 ^ 52)
      linarith only [this, apos]
    linarith only [h, h2, e2, a2, apos]
  obtain ⟨fz, ez⟩ := fixDD_faithful hm fh fL (q1.trans yhlo) yhhi yll (q1.trans Vlow) err
  set z := fixDD m yh yl with hz
  have hV0 : V ≠ 0 := by
    intro h
    rw [h, abs_zero] at Vlow
    exact absurd Vlow (not_le.2 (div_pos (two_zpow_pos _) (by norm_num)))
  have uV : ulp V ≤ |V| * (1 / 2 ^ 50) := by
    obtain ⟨E, b1, b2⟩ := exists_binade hV0
    have hE : -1021 ≤ E + 1 := by
      have : (2 : ℝ) ^ (-485 : ℤ) < 2 ^ (E + 1) := by
        refine lt_of_le_of_lt (le_trans (le_of_eq ?_) Vlow) b2
        rw [show (-485 : ℤ) = -484 + -1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    refine (ulp_le_of_lt hV0 hE b2).trans ?_
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right b1 (two_zpow_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have zlo : |V| * (1 - 1 / 2 ^ 50) ≤ |val z| := by
    have h := abs_sub_abs_le_abs_sub V (val z)
    rw [abs_sub_comm] at h
    linarith only [h, ez, uV]
  -- the result is normal
  have res : (2 : ℝ) ^ (-1022 : ℤ) * (1 + 1 / 2 ^ 42) ≤ |Real.exp t - 1| := by
    have h1' : (2 : ℝ) ^ (-1022 : ℤ) * (1 + 1 / 2 ^ 40) ≤ |t| := by
      rw [atx]
      have h2 := mul_le_mul_of_nonneg_right h0 hlam0.le
      refine le_trans ?_ h2
      have h3 := mul_le_mul_of_nonneg_right hB.sub_lam hp.le
      rw [show (B.aSub.toNat : ℝ) * 2 ^ (-1074 : ℤ) * lam =
        (B.aSub.toNat : ℝ) * lam * 2 ^ (-1074 : ℤ) by ring]
      refine le_trans (le_of_eq ?_) h3
      rw [show (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) by
        rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num]
      ring
    have h := abs_sub_abs_le_abs_sub t (Real.exp t - 1)
    rw [abs_sub_comm t] at h
    have d4 : |Real.exp t - 1 - t| ≤ |t| * (1 / 2 ^ 54) :=
      d3.trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
    have h5 : (2 : ℝ) ^ (-1022 : ℤ) * (1 + 1 / 2 ^ 42) ≤
        2 ^ (-1022 : ℤ) * (1 + 1 / 2 ^ 40) * (1 - 1 / 2 ^ 54) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
    have h6 := mul_le_mul_of_nonneg_right h1' (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 54)
    linarith only [h, d4, h5, h6]
  have aV : |V * 2 ^ (-540 : ℤ)| = |Real.exp t - 1| := by
    rw [hVd, mul_assoc, ← zpow_add₀ (by norm_num), show (540 : ℤ) + -540 = 0 by norm_num,
      zpow_zero, mul_one]
  have zs : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ (-540 : ℤ)| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    have h1' := mul_le_mul_of_nonneg_right zlo (two_zpow_pos (-540)).le
    refine le_trans ?_ h1'
    have h2 : |V| * 2 ^ (-540 : ℤ) = |Real.exp t - 1| := by
      have h := aV
      rwa [abs_mul, abs_of_pos (two_zpow_pos (-540))] at h
    rw [show |V| * (1 - 1 / 2 ^ 50) * 2 ^ (-540 : ℤ) =
      |V| * 2 ^ (-540 : ℤ) * (1 - 1 / 2 ^ 50) by ring, h2]
    have h3 := mul_le_mul_of_nonneg_right res (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50)
    refine le_trans ?_ h3
    rw [mul_assoc]
    exact le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)
  have za : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
    refine le_trans ?_ (le_trans (by
      have h50 : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 50 := by norm_num
      exact mul_le_mul Vlow h50 (by norm_num) (abs_nonneg _)) zlo)
    rw [show (2 : ℝ) ^ (-484 : ℤ) / 2 * (1 / 2) = 2 ^ (-486 : ℤ) by
      rw [show (-486 : ℤ) = -484 + -2 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr := roundAtM_mul_two_zpow m (-540) (v := val z) za zs
  rw [roundAtM_of_onGrid m (onGrid_val fz)] at hr
  have zb : |val z * 2 ^ (-540 : ℤ)| ≤ 2 ^ (1023 : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (val z) V
    have v1 : |V| * 2 ^ (-540 : ℤ) ≤ 1 := by
      have h := aV
      rw [abs_mul, abs_of_pos (two_zpow_pos (-540))] at h
      rw [h]
      have := abs_le_of_sub d3
      have : |t| * (231 / 100 / 2 ^ 56) ≤ |t| :=
        mul_le_of_le_one_right (abs_nonneg _) (by norm_num)
      linarith only [‹|Real.exp t - 1| ≤ _›, this, tle,
        show (1 : ℝ) / 2 ^ 54 ≤ 1 / 4 by norm_num]
    have zV : |val z| ≤ |V| * 2 := by linarith only [h, ez, uV, abs_nonneg V]
    rw [abs_mul, abs_of_pos (two_zpow_pos (-540))]
    have := mul_le_mul_of_nonneg_right zV (two_zpow_pos (-540)).le
    refine this.trans (le_trans (by linarith only [v1]) (le_trans
      (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  obtain ⟨fo, vo⟩ := mulM_spec m fz fD (by rw [vD]; exact zb)
  rw [vD, hr] at vo
  refine ⟨fo, ?_⟩
  have t1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| := by
    refine le_trans ?_ Vlow
    rw [show (2 : ℝ) ^ (-484 : ℤ) / 2 = 2 ^ (-485 : ℤ) by
      rw [show (-485 : ℤ) = -484 + -1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t1022' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ (-540 : ℤ)| := by
    rw [aV]
    exact le_trans (le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)) res
  have su := ulp_mul_two_zpow (v := V) (-540) t1022 t1022'
  have ev : V * 2 ^ (-540 : ℤ) = Real.exp t - 1 := by
    rw [hVd, mul_assoc, ← zpow_add₀ (by norm_num), show (540 : ℤ) + -540 = 0 by norm_num,
      zpow_zero, mul_one]
  rw [ev] at su
  change |val (ExecFloat.Binary.mul z (d64 wDn540) m) - (Real.exp t - 1)| ≤ ulp (Real.exp t - 1)
  rw [vo, su, ← ev, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos (-540))]
  exact mul_le_mul_of_nonneg_right ez (two_zpow_pos _).le

end Mathri.Expm1
