/-
`2^70 ≤ x < 2^880`: the double-double of the body is within `2^-63` of `lgamma x`, relatively
(`ker_large`).
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.KerOK
import Mathri.Lgamma.F64.AnyMode.NoFma.LogDD
import Mathri.Real.Stirling
import Mathri.F64.TwoProdM
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Tgamma
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM f2sM_spec)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `lgamma x` within `log x` of `x (log x - 1)`, from `2^70` on. -/
private theorem lgam_large {x : ℝ} (h : (2 : ℝ) ^ 70 ≤ x) (hL : 48 ≤ Real.log x) :
    |Mathri.Lgamma.lgam x - x * (Real.log x - 1)| ≤ Real.log x := by
  have x1 : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) h
  have x0 : 0 < x := lt_of_lt_of_le one_pos x1
  have gp := Real.Gamma_pos_of_pos x0
  have E := Mathri.Real.abs_stirE_le x0
  have D : Mathri.Real.stirD ≤ 1 := by
    unfold Mathri.Real.stirD
    rw [div_le_one (by positivity)]
    have : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.pi_gt_three]) 8
    exact le_trans (by norm_num) this
  have E1 : |Mathri.Real.stirE x| ≤ 1 / 4 := by
    refine E.trans ?_
    have x7 : (7 : ℝ) ≤ x ^ 7 :=
      le_trans (by norm_num) (le_trans h (le_self_pow₀ x1 (by norm_num)))
    rw [div_le_iff₀ (by positivity)]
    linarith only [D, x7]
  have inv : ∀ n : ℕ, n ≠ 0 → ∀ c : ℝ, 1 ≤ c → 0 ≤ 1 / (c * x ^ n) ∧ 1 / (c * x ^ n) ≤ 1 / 4 := by
    intro n hn c hc
    have xn : (4 : ℝ) ≤ x ^ n :=
      le_trans (by norm_num) (le_trans h (le_self_pow₀ x1 hn))
    have : (4 : ℝ) ≤ c * x ^ n := xn.trans (le_mul_of_one_le_left (by positivity) hc)
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) this⟩
  have c1 := inv 1 one_ne_zero 12 (by norm_num)
  have c3 := inv 3 (by norm_num) 360 (by norm_num)
  have c5 := inv 5 (by norm_num) 1260 (by norm_num)
  have c7 := inv 7 (by norm_num) 1680 (by norm_num)
  rw [pow_one] at c1
  have p0 : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have p1 : Real.log (2 * Real.pi) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have e1 := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have m := mul_le_mul e1.le e1.le (by norm_num) (Real.exp_pos 1).le
    linarith only [m, Real.pi_lt_d2,
      (show (6.3 : ℝ) ≤ 2.7182818283 * 2.7182818283 by norm_num)]
  have el : Mathri.Lgamma.lgam x - x * (Real.log x - 1) = -(Real.log x / 2) +
      Real.log (2 * Real.pi) / 2 + Mathri.Real.stirCorr x + Mathri.Real.stirE x := by
    unfold Mathri.Lgamma.lgam Mathri.Real.stirE Mathri.Real.stirMain
    rw [abs_of_pos gp]; ring
  rw [el]
  obtain ⟨e1, e2⟩ := abs_le.1 E1
  unfold Mathri.Real.stirCorr
  rw [abs_le]
  constructor <;> linarith only [e1, e2, c1.1, c1.2, c3.1, c3.2, c5.1, c5.2, c7.1, c7.2, p0, p1, hL]

private theorem onGrid_shift {v : ℝ} {k : ℤ} (hk : 0 ≤ k) (h : OnGrid v) : OnGrid (v * 2 ^ k) := by
  obtain ⟨n, e, hv, hn, he⟩ := h
  refine ⟨n, e + k, ?_, hn, by omega⟩
  rw [hv, zpow_add₀ (by norm_num), mul_assoc]

/-- `s h - s + s l` against `s (L - 1)`, `h + l` the logarithm `L`. -/
private theorem large_dd (m : Mode) {sm h0 l0 : Binary64} {L : ℝ} (fM : Fin64 sm) (fH : Fin64 h0)
    (fl : Fin64 l0) (s1 : 1 ≤ val sm) (s2 : val sm < 2) (bl : |val l0| ≤ 3 / 2 ^ 11)
    (dd : |val h0 + val l0 - L| ≤ 1 / 2 ^ 63 + L / 2 ^ 65) (hs : |val h0 - L| ≤ 1 / 2 ^ 7)
    (L1 : 48 ≤ L) (L2 : L ≤ 611) :
    let p := ExecFloat.Binary.mul sm h0 m
    let qr := f2sM m p (ExecFloat.Binary.sub zero64 sm m)
    let t := ExecFloat.Binary.add qr.2 (ExecFloat.Binary.add (dkPM m sm h0 p)
      (ExecFloat.Binary.mul sm l0 m) m) m
    let r := f2sM m qr.1 t
    Fin64 r.1 ∧ Fin64 r.2 ∧
      |val r.1 + val r.2 - val sm * (L - 1)| ≤ 1 / 2 ^ 63 * (val sm * (L - 1)) * (98 / 100) ∧
      |val r.2| ≤ 1 / 2 ^ 40 ∧ |val r.1| ≤ 2000 ∧ 47 ≤ val sm * (L - 1) ∧
      val sm * (L - 1) ≤ 1220 := by
  intro p0 qr0 t0 r0
  have L0 : (0 : ℝ) ≤ L := le_trans (by norm_num) L1
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hbits : (1 : ℝ) / 2 ^ 7 ≤ 1 := by norm_num
  have H47 : 47 ≤ val h0 := by linarith only [h1, hbits, L1]
  have H612 : val h0 ≤ 612 := by linarith only [h2, hbits, L2]
  have aH : |val h0| = val h0 := abs_of_nonneg (le_trans (by norm_num) H47)
  have s0 : 0 ≤ val sm := le_trans zero_le_one s1
  have as : |val sm| = val sm := abs_of_nonneg s0
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 11 → |z| ≤ 2 ^ (1023 : ℤ) := fun h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 11 ≤ 2 ^ (11 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have z0 : Fin64 zero64 ∧ val zero64 = 0 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨f, by unfold zero64; rw [v]; norm_num⟩
  -- the product `s h`, exact as `p + pe`
  have sh : val sm * val h0 ≤ 1224 :=
    (mul_le_mul s2.le H612 (le_trans (by norm_num) H47) (by norm_num)).trans (by norm_num)
  have sh47 : 47 * val sm ≤ val sm * val h0 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left H47 s0
  have ash : |val sm * val h0| = val sm * val h0 :=
    abs_of_nonneg (mul_nonneg s0 (le_trans (by norm_num) H47))
  have small : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 := by
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have large : (612 : ℝ) ≤ 2 ^ (500 : ℤ) :=
    le_trans (by norm_num : (612 : ℝ) ≤ 2 ^ (10 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fp, fpe, vpe⟩ := dkPM_spec m fM fH (.inr (by rw [as]; exact small.trans s1))
    (by rw [as]; exact s2.le.trans (le_trans (by norm_num) large))
    (.inr (by rw [aH]; exact small.trans (le_trans (by norm_num) H47)))
    (by rw [aH]; exact H612.trans large)
  obtain ⟨-, vp⟩ := mulM_err m fM fH (big (by rw [ash]; exact sh.trans (by norm_num)))
  rw [ash, u0] at vp
  set p := ExecFloat.Binary.mul sm h0 m with hp
  set pe := dkPM m sm h0 p with hpe
  have vp' : |val p - val sm * val h0| ≤ 1 / 2 ^ 41 := by
    have a := mul_le_mul_of_nonneg_left sh (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * 1224 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [vp, a, n, e0]
  have pea : |val pe| ≤ 1 / 2 ^ 41 := by rw [vpe, abs_sub_comm]; exact vp'
  obtain ⟨q1, q2⟩ := abs_le.1 vp'
  have p41 : (1 : ℝ) / 2 ^ 41 ≤ 1 := by norm_num
  have p46 : 45 * val sm ≤ val p := by linarith only [q1, sh47, p41, s1]
  have p1225 : val p ≤ 1225 := by linarith only [q2, sh, p41]
  have ap : |val p| = val p := abs_of_nonneg (le_trans (mul_nonneg (by norm_num) s0) p46)
  -- `q + r = p - s`
  obtain ⟨fns, vns⟩ : Fin64 (ExecFloat.Binary.sub zero64 sm m) ∧
      val (ExecFloat.Binary.sub zero64 sm m) = -val sm := by
    obtain ⟨f, v⟩ := subM_exact m z0.1 fM (by
        rw [z0.2, zero_sub, abs_neg, as]
        exact s2.le.trans (le_trans (by norm_num) (large.trans
          (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))))
      (by rw [z0.2, zero_sub]; exact onGrid_neg (onGrid_val fM))
    exact ⟨f, by rw [v, z0.2, zero_sub]⟩
  have p63 : |val p| ≤ 2 ^ 63 := by rw [ap]; exact p1225.trans (by norm_num)
  obtain ⟨fq, fr, b1, br, bsum⟩ := f2sM_spec m fp fns p63
    (by rw [vns, abs_neg, as, ap]; linarith only [p46, s0])
    (by rw [ap]; exact le_trans (by norm_num) (le_trans
      (show (45 : ℝ) ≤ 45 * val sm by linarith only [s1]) p46))
  set qr := f2sM m p (ExecFloat.Binary.sub zero64 sm m) with hqr
  rw [vns, ← sub_eq_add_neg] at b1 br bsum
  have ps : |val p - val sm| = val p - val sm := abs_of_nonneg (by linarith only [p46, s0])
  rw [ps] at b1 br bsum
  have ps1 : val p - val sm ≤ 1225 := by linarith only [p1225, s0]
  have br' : |val qr.2| ≤ 1 / 2 ^ 40 := by
    refine br.trans ?_
    have a := mul_le_mul_of_nonneg_left ps1 (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have n : (1 : ℝ) / 2 ^ 51 * 1225 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [a, n]
  have bsum' : |val qr.1 + val qr.2 - (val p - val sm)| ≤ 1 / 2 ^ 92 := by
    refine bsum.trans ?_
    have a := mul_le_mul_of_nonneg_left ps1 (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)
    have n : (1 : ℝ) / 2 ^ 103 * 1225 + 1 / 2 ^ 999 ≤ 1 / 2 ^ 92 := by norm_num
    linarith only [a, n]
  -- `t`
  have sl : |val sm * val l0| ≤ 3 / 2 ^ 10 := by
    rw [abs_mul, as]
    exact (mul_le_mul s2.le bl (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fa1, ea1⟩ := mulM_err m fM fl (big (sl.trans (by norm_num)))
  rw [u0] at ea1
  set a1 := ExecFloat.Binary.mul sm l0 m with ha1
  have ea1' : |val a1 - val sm * val l0| ≤ 3 / 2 ^ 62 + 1 / 2 ^ 1000 := by
    have a := mul_le_mul_of_nonneg_left sl (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (3 / 2 ^ 10) = 3 / 2 ^ 62 := by norm_num
    linarith only [ea1, a, n, e0]
  have ba1 : |val a1| ≤ 7 / 2 ^ 11 := by
    have a := abs_le_of_sub ea1'
    have n : (3 : ℝ) / 2 ^ 10 + (3 / 2 ^ 62 + 1 / 2 ^ 1000) ≤ 7 / 2 ^ 11 := by norm_num
    linarith only [a, sl, n]
  have s2b : |val pe + val a1| ≤ 1 / 2 ^ 8 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 41 + 7 / 2 ^ 11 ≤ 1 / 2 ^ 8 := by norm_num
    linarith only [pea, ba1, n]
  obtain ⟨fa2, ea2⟩ := addM_err m fpe fa1 (big (s2b.trans (by norm_num)))
  rw [u0] at ea2
  set a2 := ExecFloat.Binary.add pe a1 m with ha2
  have ea2' : |val a2 - (val pe + val a1)| ≤ 1 / 2 ^ 60 + 1 / 2 ^ 1000 := by
    have a := mul_le_mul_of_nonneg_left s2b (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 8) = 1 / 2 ^ 60 := by norm_num
    linarith only [ea2, a, n, e0]
  have ba2 : |val a2| ≤ 9 / 2 ^ 11 := by
    have a := abs_le_of_sub ea2'
    have n : (1 : ℝ) / 2 ^ 8 + (1 / 2 ^ 60 + 1 / 2 ^ 1000) ≤ 9 / 2 ^ 11 := by norm_num
    linarith only [a, s2b, n]
  have s3b : |val qr.2 + val a2| ≤ 5 / 2 ^ 10 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 40 + 9 / 2 ^ 11 ≤ 5 / 2 ^ 10 := by norm_num
    linarith only [br', ba2, n]
  obtain ⟨ft, et⟩ := addM_err m fr fa2 (big (s3b.trans (by norm_num)))
  rw [u0] at et
  set t := ExecFloat.Binary.add qr.2 a2 m with ht
  have et' : |val t - (val qr.2 + val a2)| ≤ 5 / 2 ^ 62 + 1 / 2 ^ 1000 := by
    have a := mul_le_mul_of_nonneg_left s3b (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (5 / 2 ^ 10) = 5 / 2 ^ 62 := by norm_num
    linarith only [et, a, n, e0]
  have bt : |val t| ≤ 1 := by
    have a := abs_le_of_sub et'
    have n : (5 : ℝ) / 2 ^ 10 + (5 / 2 ^ 62 + 1 / 2 ^ 1000) ≤ 1 := by norm_num
    linarith only [a, s3b, n]
  -- `q + t` against `s (log x - 1)`
  set T := val sm * (L - 1) with hT
  have T47 : 47 ≤ T := by
    have : 1 * 47 ≤ val sm * (L - 1) :=
      mul_le_mul s1 (by linarith only [L1]) (by norm_num) s0
    linarith only [this]
  have T2 : T ≤ 1220 := by
    have : val sm * (L - 1) ≤ 2 * 610 :=
      mul_le_mul s2.le (by linarith only [L2]) (by linarith only [L1]) (by norm_num)
    linarith only [this]
  have qt : |val qr.1 + val t - T| ≤ 13 / 2 ^ 62 + val sm * (1 / 2 ^ 63 + L / 2 ^ 65) := by
    have e : val qr.1 + val t - T = (val t - (val qr.2 + val a2)) + (val a2 - (val pe + val a1)) +
        (val a1 - val sm * val l0) + (val qr.1 + val qr.2 - (val p - val sm)) +
        val sm * (val h0 + val l0 - L) := by rw [vpe]; ring
    rw [e]
    have m1 : |val sm * (val h0 + val l0 - L)| ≤ val sm * (1 / 2 ^ 63 + L / 2 ^ 65) := by
      rw [abs_mul, as]; exact mul_le_mul_of_nonneg_left dd s0
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add et' ea2')) ea1'))
      bsum') (by norm_num))) m1)
  have qtb : |val qr.1 + val t - T| ≤ 1 / 2 ^ 52 := by
    refine qt.trans ?_
    have a : L / 2 ^ 65 ≤ 611 / 2 ^ 65 := div_le_div_of_nonneg_right L2 (by positivity)
    have b := mul_le_mul s2.le (add_le_add (le_refl ((1 : ℝ) / 2 ^ 63)) a)
      (add_nonneg (by positivity) (div_nonneg L0 (by positivity))) (by norm_num)
    have n : (13 : ℝ) / 2 ^ 62 + 2 * (1 / 2 ^ 63 + 611 / 2 ^ 65) ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [b, n]
  have bq : 40 ≤ |val qr.1| ∧ |val qr.1| ≤ 1300 := by
    have a := abs_le_of_sub qtb
    have c : val t ≤ 1 ∧ -1 ≤ val t := ⟨(abs_le.1 bt).2, (abs_le.1 bt).1⟩
    obtain ⟨d1, d2⟩ := abs_le.1 qtb
    have n : (1 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
    have e1 : 40 ≤ val qr.1 := by linarith only [d1, n, T47, c.1]
    have e2 : val qr.1 ≤ 1300 := by linarith only [d2, n, T2, c.2]
    rw [abs_of_nonneg (le_trans (by norm_num) e1)]
    exact ⟨e1, e2⟩
  have q63 : |val qr.1| ≤ 2 ^ 63 := bq.2.trans (by norm_num)
  obtain ⟨f1, f2, -, b2, b3⟩ := f2sM_spec m fq ft q63 (bt.trans (le_trans (by norm_num) bq.1))
    (le_trans (by norm_num) bq.1)
  set r := f2sM m qr.1 t with hr
  have qts : |val qr.1 + val t| ≤ 1301 := (abs_add_le _ _).trans (by linarith only [bq.2, bt])
  have rsum : |val r.1 + val r.2 - T| ≤ 1 / 2 ^ 63 * T * (98 / 100) := by
    have e : val r.1 + val r.2 - T = (val r.1 + val r.2 - (val qr.1 + val t)) +
        (val qr.1 + val t - T) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := mul_le_mul_of_nonneg_left qts (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)
    have b3' : |val r.1 + val r.2 - (val qr.1 + val t)| ≤ 1 / 2 ^ 92 := by
      refine b3.trans ?_
      have n : (1 : ℝ) / 2 ^ 103 * 1301 + 1 / 2 ^ 999 ≤ 1 / 2 ^ 92 := by norm_num
      linarith only [a, n]
    -- `s (L - 1)` carries the error of the logarithm
    have sL : val sm * L ≤ T * (48 / 47) := by
      have : 0 ≤ val sm * (L - 48) := mul_nonneg s0 (by linarith only [L1])
      rw [hT]; linear_combination (1 / 47) * this
    have sm47 : val sm * 47 ≤ T := by
      rw [hT]; exact mul_le_mul_of_nonneg_left (by linarith only [L1]) s0
    have e2 : val sm * (1 / 2 ^ 63 + L / 2 ^ 65) = val sm * (1 / 2 ^ 63) + val sm * L / 2 ^ 65 := by
      ring
    rw [e2] at qt
    have m1 := mul_le_mul_of_nonneg_right
      (show val sm ≤ T / 47 by
        rw [le_div_iff₀ (by norm_num)]; exact sm47) (show (0 : ℝ) ≤ 1 / 2 ^ 63 by positivity)
    have m2 := div_le_div_of_nonneg_right sL (show (0 : ℝ) ≤ 2 ^ 65 by positivity)
    have n : (1 : ℝ) / 2 ^ 92 + 13 / 2 ^ 62 ≤
        (1 / 2 ^ 63 * (98 / 100) - 1 / 47 / 2 ^ 63 - 48 / 47 / 2 ^ 65) * 47 := by norm_num
    have m3 := mul_le_mul_of_nonneg_left T47
      (show (0 : ℝ) ≤ 1 / 2 ^ 63 * (98 / 100) - 1 / 47 / 2 ^ 63 - 48 / 47 / 2 ^ 65 by norm_num)
    linarith only [b3', qt, m1, m2, n, m3]
  have r2 : |val r.2| ≤ 1 / 2 ^ 40 := by
    refine b2.trans ?_
    have a := mul_le_mul_of_nonneg_left qts (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have n : (1 : ℝ) / 2 ^ 51 * 1301 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [a, n]
  have r1b : |val r.1| ≤ 2000 := by
    have a := abs_le_of_sub rsum
    have c : |val r.1| ≤ |val r.1 + val r.2| + |val r.2| := by
      have := abs_sub (val r.1 + val r.2) (val r.2); rwa [add_sub_cancel_right] at this
    have aT : |T| = T := abs_of_nonneg (le_trans (by norm_num) T47)
    have d : (1 : ℝ) / 2 ^ 63 * T * (98 / 100) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left T2 (show (0 : ℝ) ≤ 1 / 2 ^ 63 by positivity)
      have n : (1 : ℝ) / 2 ^ 63 * 1220 * (98 / 100) ≤ 1 := by norm_num
      exact (mul_le_mul_of_nonneg_right this (by norm_num)).trans n
    have n : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
    linarith only [a, c, aT, d, n, r2, T2]
  exact ⟨f1, f2, rsum, r2, r1b, T47, T2⟩

theorem ker_large (m : Mode) {x : Binary64} (h : Large x) : KerOK m x := by
  obtain ⟨fx, x70, fS, fM, k, k1, k2, vS, s1, s2, vx⟩ := large_val h
  have nt : ¬ Tiny x := fun t => by
    have a := (tiny_val t).2.2
    have b : (1 : ℝ) < 2 ^ (70 : ℤ) := by norm_num
    have c : (2 : ℝ) ^ (-70 : ℤ) < 1 := by norm_num
    linarith only [a, b, c, x70, le_abs_self (val x)]
  obtain ⟨fa, va⟩ := absx_spec fx
  have x0 : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) x70
  rw [abs_of_pos x0] at va
  have x880 : val x ≤ 2 ^ (880 : ℤ) := by
    rw [vx]
    have a : val (mant x) * 2 ^ k ≤ 2 ^ (1 : ℤ) * 2 ^ k :=
      mul_le_mul_of_nonneg_right (by rw [zpow_one]; exact s2.le) (two_zpow_pos _).le
    rw [← zpow_add₀ (by norm_num)] at a
    exact a.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have L1 : 48 ≤ Real.log (val x) := by
    have a := Real.log_le_log (two_zpow_pos _) x70
    rw [Real.log_zpow] at a
    have l2 := Real.log_two_gt_d9
    push_cast at a
    linarith only [a, l2]
  have L2 : Real.log (val x) ≤ 611 := by
    have a := Real.log_le_log x0 x880
    rw [Real.log_zpow] at a
    have l2 := Real.log_two_lt_d9
    push_cast at a
    linarith only [a, l2]
  have La : 48 ≤ |Real.log (val (absx x))| := by rw [va]; exact L1.trans (le_abs_self _)
  have lo1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (absx x) := by
    rw [va]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) x70
  obtain ⟨fH, fl, bl, dd, hs⟩ := log_dd m fa lo1022 La
  rw [va] at dd hs
  set h0 := lnaH m true P N (absx x) with hh0
  set l0 := lnaL m true P N (absx x) with hl0
  set L := Real.log (val x) with hL
  have L0 : (0 : ℝ) ≤ L := le_trans (by norm_num) L1
  rw [abs_of_nonneg L0] at dd
  set sm := mant x with hsm
  obtain ⟨f1, f2, rsum, r2, r1b, T47, T2⟩ := large_dd m fM fH fl s1 s2 bl dd hs L1 L2
  set p := ExecFloat.Binary.mul sm h0 m with hp
  set qr := f2sM m p (ExecFloat.Binary.sub zero64 sm m) with hqr
  set t := ExecFloat.Binary.add qr.2 (ExecFloat.Binary.add (dkPM m sm h0 p)
    (ExecFloat.Binary.mul sm l0 m) m) m with ht
  set r := f2sM m qr.1 t with hr
  set T := val sm * (L - 1) with hT
  -- the scaling
  have k0 : (0 : ℤ) ≤ k := by omega
  have scaled : ∀ y : Binary64, Fin64 y → |val y| ≤ 2000 →
      Fin64 (ExecFloat.Binary.mul y (scale x) m) ∧
        val (ExecFloat.Binary.mul y (scale x) m) = val y * 2 ^ k := by
    intro y fy by'
    have b : |val y * val (scale x)| ≤ 2 ^ (1023 : ℤ) := by
      rw [vS, abs_mul, abs_of_pos (two_zpow_pos k)]
      have := mul_le_mul (by'.trans (show (2000 : ℝ) ≤ 2 ^ (11 : ℤ) by norm_num))
        (le_refl ((2 : ℝ) ^ k)) (two_zpow_pos _).le (two_zpow_pos _).le
      rw [← zpow_add₀ (by norm_num)] at this
      exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    obtain ⟨f, v⟩ := mulM_exact m fy fS b (by
      rw [vS]; exact onGrid_shift k0 (onGrid_val fy))
    exact ⟨f, by rw [v, vS]⟩
  obtain ⟨g1f, g1v⟩ := scaled r.1 f1 r1b
  obtain ⟨g2f, g2v⟩ := scaled r.2 f2 (r2.trans (by norm_num))
  -- `lgamma x`
  set Y := Mathri.Lgamma.lgam (val x) with hY
  have LG := lgam_large (le_trans (le_of_eq (by norm_num)) x70) L1
  have xT : val x * (L - 1) = T * 2 ^ k := by rw [vx, hT]; ring
  rw [← hY, ← hL, xT] at LG
  have K := two_zpow_pos k
  have K70 : (2 : ℝ) ^ 70 ≤ 2 ^ k := by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) k1
  have LK : L ≤ T * 2 ^ k * (1 / 2 ^ 69) := by
    have LT : L ≤ 2 * T := by
      have : 1 * (L - 1) ≤ val sm * (L - 1) :=
        mul_le_mul_of_nonneg_right s1 (by linarith only [L1])
      rw [hT]; linarith only [this, L1]
    have a := mul_le_mul_of_nonneg_left K70
      (mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 47) T47) (show (0 : ℝ) ≤ 1 / 2 ^ 69 by positivity))
    have e : T * (1 / 2 ^ 69) * 2 ^ 70 = 2 * T := by ring
    linear_combination LT + a
  have TK0 : 0 ≤ T * 2 ^ k := mul_nonneg (le_trans (by norm_num) T47) K.le
  have Ylo : T * 2 ^ k * (999 / 1000) ≤ Y := by
    have := (abs_le.1 LG).1
    have m1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 69 ≤ 1 / 1000 by norm_num) TK0
    linarith only [this, LK, m1]
  have Yhi : Y ≤ T * 2 ^ k * (1001 / 1000) := by
    have := (abs_le.1 LG).2
    have m1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 69 ≤ 1 / 1000 by norm_num) TK0
    linarith only [this, LK, m1]
  have Y0 : 0 ≤ Y := le_trans (mul_nonneg TK0 (by norm_num)) Ylo
  have aY : |Y| = Y := abs_of_nonneg Y0
  have TK47 : 47 ≤ T * 2 ^ k := by
    have := mul_le_mul T47 (le_trans (one_le_pow₀ (by norm_num)) K70) zero_le_one
      (le_trans (by norm_num) T47)
    linarith only [this]
  have sumY : |val r.1 * 2 ^ k + val r.2 * 2 ^ k - Y| ≤ 1 / 2 ^ 63 * |Y| := by
    have e : val r.1 * 2 ^ k + val r.2 * 2 ^ k - Y =
        (val r.1 + val r.2 - T) * 2 ^ k - (Y - T * 2 ^ k) := by ring
    rw [e, aY]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos K]
    have a := mul_le_mul_of_nonneg_right rsum K.le
    have e2 : 1 / 2 ^ 63 * T * (98 / 100) * 2 ^ k = T * 2 ^ k * (98 / 100 / 2 ^ 63) := by ring
    have m1 := mul_le_mul_of_nonneg_left
      (show (98 : ℝ) / 100 / 2 ^ 63 + 1 / 2 ^ 69 ≤ 1 / 2 ^ 63 * (999 / 1000) by norm_num) TK0
    have m2 := mul_le_mul_of_nonneg_left Ylo (show (0 : ℝ) ≤ 1 / 2 ^ 63 by positivity)
    linarith only [a, e2, LG, LK, m1, m2]
  have r2Y : |val r.2 * 2 ^ k| ≤ 1 / 4000 * |Y| := by
    rw [abs_mul, abs_of_pos K, aY]
    have a := mul_le_mul_of_nonneg_right r2 K.le
    have b := mul_le_mul_of_nonneg_right T47 K.le
    have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 40 ≤ 1 / 8000 * 47 by norm_num) K.le
    linarith only [a, b, c, Ylo, TK0]
  have en : endM m x = (ExecFloat.Binary.mul r.1 (scale x) m, ExecFloat.Binary.mul r.2 (scale x) m) := by
    have pm : pairOf m x h0 l0 = (qr.1, t, scale x) := by
      unfold pairOf
      rw [ite_eq_right nt]
    unfold endM endOf
    rw [← hh0, ← hl0, pm]
  refine ⟨1 / 2 ^ 62, 1 / 2 ^ 63, by norm_num, ?_⟩
  rw [en]
  refine near_of g1f g2f (by rw [g1v, g2v]; exact sumY) (by rw [g2v]; exact r2Y) ?_ ?_
  · rw [aY]
    refine le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) ?_
    linarith only [Ylo, TK47]
  · rw [aY]
    have P : (2 : ℝ) ^ k ≤ 2 ^ (880 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a := mul_le_mul T2 P K.le (by norm_num)
    have b : Y ≤ 1220 * 2 ^ (880 : ℤ) * (1001 / 1000) :=
      Yhi.trans (mul_le_mul_of_nonneg_right a (by norm_num))
    refine b.trans ?_
    rw [show (900 : ℤ) = 880 + 20 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have c : (1220 : ℝ) * (1001 / 1000) ≤ 2 ^ (20 : ℤ) := by norm_num
    have d := mul_le_mul_of_nonneg_left c (two_zpow_pos 880).le
    linear_combination d

end Mathri.Lgamma.F64.AnyMode.NoFma
