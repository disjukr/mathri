/-
The binary64 `logaddexp` keeps its promise (`la_spec`): the fast path, the tiny maxima at the scale `2^400`, the
pairs whose result is the maximum, and the special inputs.
-/
module

public import Mathri.Special.Logaddexp.F64.Fn
public import Mathri.Special.Logaddexp.F64.Promise
public import Mathri.Special.F64.ExpPair
import Mathri.Special.Logaddexp.F64.Cancel
import Mathri.Special.Logaddexp.F64.Fast
import Mathri.Special.Logaddexp.F64.FastReal
import Mathri.Special.Logaddexp.F64.Round
import Mathri.Special.F64.NearU
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.Log1p.Real
import Mathri.Real.Exp
import Mathri.Real.Log2
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Exp2 Mathri.Log2 Mathri.Sinh Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2500

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem ulp_nn (L : ℝ) : 0 ≤ ulp L := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge L)

private theorem ulp53 (L : ℝ) : |L| / 2 ^ 53 ≤ ulp L := by
  have := ulp_ge L
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

/-- A word at or above `2^52` from the value. -/
private theorem word_normal {x : Binary64} (fx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|) :
    2 ^ 52 ≤ (absW x).toNat := by
  rw [sp64_absW]
  by_contra hc
  have := (word_cmp fx (c := 2 ^ 52) le_rfl).1 (not_le.1 hc)
  have e : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by
    unfold wordAbs
    rw [Nat.mod_self, Nat.add_zero, Nat.div_self (by positivity), show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num)]
    norm_num
  rw [e] at this
  linarith only [this, h]

/-- `log(1 + e^d)` for `d ≤ 0`. -/
private theorem G_facts {d : ℝ} (hd : d ≤ 0) : 0 < Real.log (1 + Real.exp d) ∧ Real.log (1 + Real.exp d) ≤ 1 ∧
    Real.log (1 + Real.exp d) ≤ Real.exp d ∧ Real.exp d / 2 ≤ Real.log (1 + Real.exp d) := by
  have p := Real.exp_pos d
  have p1 := Real.exp_le_one_iff.2 hd
  obtain ⟨-, a, b⟩ := G_bounds p p1
  exact ⟨by linarith only [b, p], by linarith only [a, p1], a, b⟩

/-- **The fast path.** -/
theorem fast_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {D : PAccData} (hD : PAccOK D) (hL : AccLinOK D) {m M dh dl : Binary64} (fm : Fin64 m) (fM : Fin64 M)
    (hmM : val m ≤ val M) (hM : |val M| ≤ 2 ^ 64) (fh : Fin64 dh) (fl : Fin64 dl)
    (hs : val dh + val dl = val m - val M) (hr : |val dl| ≤ |val m - val M| / 2 ^ 53 + η) (h0 : -690 < val dh) :
    Fin64 (fast b K W D m M dh dl) ∧
      |val (fast b K W D m M dh dl) - value (val m) (val M)| ≤ ulp (value (val m) (val M)) + |val M| / 2 ^ 183 := by
  have hη : η ≤ 1 / 2 ^ 120 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 120 = 2 ^ (-120 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  set d := val m - val M with hd
  have d0 : d ≤ 0 := by linarith only [hd, hmM]
  rw [abs_of_nonpos d0] at hr
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have d1 : -691 ≤ d := by linarith only [r1, r2, hs, h0, hη, d0]
  have hr' : |val dl| ≤ 1 / 2 ^ 42 := by linarith only [hr, d1, hη]
  have l0 := Mathri.Real.log2_pos
  have l1 := Mathri.Real.log2_gt
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨E1, E2, E3, E4⟩ := exPair_spec hK (n := 0) f1 (by rw [v1, pow_zero]) (by norm_num) fh fl
    (by linarith only [h0, l1]) (by push_cast; linarith only [h0, l1])
    (by obtain ⟨a, -⟩ := abs_le.1 hr'; linarith only [a, hs, d0]) hr'
  rw [hs, pow_zero, mul_one] at E3 E4
  obtain ⟨g1, g2, g3, g4⟩ := gPair_spec b hI fh (d := d) (by
    rw [show d - val dh = val dl by linarith only [hs]]; exact hr') d0 d1 E1 E2 E3 E4
  obtain ⟨G0, G1, G2, G3⟩ := G_facts d0
  obtain ⟨n1, n2⟩ := E_ge d1
  have hη2 : η ≤ Real.log (1 + Real.exp d) / 2 ^ 70 := by linarith only [n1, G3, G0]
  obtain ⟨v, o1, o2, o3, o4, o5⟩ := sumR_spec fM g1 g2 G0 G1 hη2 hM g3 g4
  have hv : value (val m) (val M) = val M + Real.log (1 + Real.exp d) := value_eq _ _
  unfold fast
  simp only
  generalize exPair K (d64 wOne64) dh dl = E at *
  generalize gPair b W dh E.1 E.2 = g at *
  rw [hv]
  set G := Real.log (1 + Real.exp d) with hG
  cases hsm : small (sumR M g.1 g.2) g.1
  · rw [ite_eq_right (by decide)]
    refine ⟨o1, le_trans ?_ (le_add_of_nonneg_right (by positivity))⟩
    rw [o2]
    apply faithful_rel
    have := o4 hsm
    linarith only [this, o3, g3, g4, abs_nonneg (val M + G)]
  · rw [ite_eq_left rfl]
    have hc := o5 hsm
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cancel_real (m := val m) (a := -val M) (G := G)
      (by linarith only [hd, d0]) (by rw [hG, hd, sub_eq_add_neg]) (by
        rw [show G - -val M = val M + G by ring]; exact hc)
    have k := cancel_spec b hD hL (j := 64) (a := -val M) fm (by linarith only [hd, d1, c3]) c6 fM
      (word_normal fM (by
        have z : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-997 : ℤ) / 4 := by
          rw [le_div_iff₀ (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have := neg_le_abs (val M)
        generalize (2 : ℝ) ^ (-1022 : ℤ) = p at *
        generalize (2 : ℝ) ^ (-997 : ℤ) = q at *
        linarith only [this, z, c2, G3, n2, G0])) (by linarith only [c1]) (.inl rfl)
      (by rw [sub_self, zpow_zero, mul_one]) c3 c4 c5 c7
    rw [neg_neg, show Real.log (Real.exp (val m) + Real.exp (val M)) = val M + G from hv,
      show BitVec.ofInt 64 64 = 64#64 by decide] at k
    refine ⟨k.1, k.2.trans ?_⟩
    rw [abs_of_neg (by linarith only [c1] : val M < 0)]

/-! ## The slow path -/

private theorem two_exp (n : ℤ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_intCast]

/-- For a tiny `M` the correction is `e^m`. -/
private theorem tiny_real {m M : ℝ} (hM : |M| ≤ 1 / 2 ^ 200) (hd : m - M ≤ -689) :
    |Real.exp m - Real.log (1 + Real.exp (m - M))| ≤ Real.log (1 + Real.exp (m - M)) / 2 ^ 100 := by
  have d0 : m - M ≤ 0 := by linarith only [hd]
  obtain ⟨G0, -, G2, G3⟩ := G_facts d0
  have p := Real.exp_pos (m - M)
  have pt : Real.exp (m - M) ≤ 1 / 2 ^ 200 := by
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num, two_exp]
    apply Real.exp_le_exp.2
    have := Mathri.Real.log2_lt
    push_cast; linarith only [this, hd]
  have hl := Mathri.Log1p.log1p_lin (x := Real.exp (m - M)) (by rw [abs_of_pos p]; exact pt.trans (by norm_num))
  have h2 : 2 * Real.exp (m - M) ^ 2 ≤ Real.exp (m - M) / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left pt p.le; linarith only [this]
  have e : Real.exp m = Real.exp (m - M) * Real.exp M := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.abs_exp_sub_one_le (x := M) (hM.trans (by norm_num))
  have h4 : |Real.exp m - Real.exp (m - M)| ≤ Real.exp (m - M) / 2 ^ 199 := by
    rw [e, show Real.exp (m - M) * Real.exp M - Real.exp (m - M) = Real.exp (m - M) * (Real.exp M - 1) by ring,
      abs_mul, abs_of_pos p]
    have := mul_le_mul_of_nonneg_left (h3.trans (by linarith only [hM] : 2 * |M| ≤ 1 / 2 ^ 199)) p.le
    linarith only [this]
  have t := abs_sub_le (Real.exp m) (Real.exp (m - M)) (Real.log (1 + Real.exp (m - M)))
  rw [abs_sub_comm (Real.exp (m - M))] at t
  linarith only [t, hl, h2, h4, G3, p]

private theorem c400 : Fin64 (d64 w400) ∧ val (d64 w400) = 2 ^ (400 : ℕ) ∧ Fin64 (d64 wM400) ∧
    val (d64 wM400) = 2 ^ (-400 : ℤ) := by
  have a := of_decodes (w := w400) (q := 2 ^ 400) (by decide +kernel)
  have b := of_decodes (w := wM400) (q := 1 / 2 ^ 400) (by decide +kernel)
  refine ⟨a.1, a.2.trans (by rw [Rat.cast_pow]; norm_cast), b.1, b.2.trans ?_⟩
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, one_div, zpow_neg]; rfl

/-- **A tiny maximum.** -/
theorem tinyM_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : PAccData} (hD : PAccOK D) (hL : AccLinOK D)
    {m M : Binary64} (fm : Fin64 m) (fM : Fin64 M) (hM : |val M| ≤ 2 ^ (-900 : ℤ)) (h0 : -745 < val m)
    (hd : val m - val M ≤ -689) :
    Fin64 (tinyM b K D m M) ∧
      |val (tinyM b K D m M) - value (val m) (val M)| ≤ ulp (value (val m) (val M)) + |val M| / 2 ^ 183 := by
  obtain ⟨p1, p2, p3, p4⟩ := c400
  have e4 : (2 : ℝ) ^ (400 : ℕ) * 2 ^ (-400 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have q0 : (0 : ℝ) < 2 ^ (-400 : ℤ) := two_zpow_pos _
  have M200 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 500 := by
    rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have M201 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have hM1 := abs_le.1 (hM.trans (M200.trans M201))
  have l0 := Mathri.Real.log2_pos
  have l1 := Mathri.Real.log2_gt
  have l2 : 6931471 / 10000000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have s200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100 := by norm_num
  have m1 : val m ≤ -688 := by linarith only [hd, hM1.2, s200]
  obtain ⟨fz, vz⟩ := zero64_spec
  change Fin64 (d64 0) at fz
  change val (d64 0) = 0 at vz
  obtain ⟨E1, E2, E3, E4⟩ := exPair_spec hK (n := 400) p1 p2 le_rfl fm fz (by linarith only [h0, l2])
    (by push_cast; linarith only [h0, l1]) (by linarith only [m1]) (by rw [vz, abs_zero]; positivity)
  rw [vz, add_zero] at E3 E4
  -- the scaled quantities
  have d0 : val m - val M ≤ 0 := by linarith only [hd]
  obtain ⟨G0, -, G2, G3⟩ := G_facts d0
  have hT := tiny_real (hM.trans (M200.trans M201)) hd
  have hv : value (val m) (val M) = val M + Real.log (1 + Real.exp (val m - val M)) := value_eq _ _
  set G := Real.log (1 + Real.exp (val m - val M)) with hG
  have em : Real.exp (val m) ≤ 2 ^ (-990 : ℤ) := by
    rw [two_exp]; apply Real.exp_le_exp.2
    have := Mathri.Real.log2_lt
    push_cast
    have : (990 : ℝ) * Real.log 2 ≤ 688 := by have := Real.log_two_lt_d9; linarith only [this]
    linarith only [this, m1]
  have T1 := abs_le.1 hT
  have k0 : (0 : ℝ) < 2 ^ (400 : ℕ) := by positivity
  have eg : (2 : ℝ) ^ (-990 : ℤ) * 2 ^ (400 : ℕ) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  set Gs := G * 2 ^ (400 : ℕ) with hGs
  have Gs0 : 0 < Gs := by positivity
  have T2 : |Real.exp (val m) * 2 ^ (400 : ℕ) - Gs| ≤ Gs / 2 ^ 100 := by
    rw [hGs, ← sub_mul, abs_mul, abs_of_pos k0]
    have := mul_le_mul_of_nonneg_right hT k0.le; linarith only [this]
  have T3 := abs_le.1 T2
  have T4 := mul_le_mul_of_nonneg_right em k0.le
  have T5 := T4.trans eg
  have Gs1 : Gs ≤ 1 := by linarith only [T3.1, T5, Gs0]
  -- the scaled maximum
  have gM : OnGrid (val M * 2 ^ (400 : ℕ)) := by
    obtain ⟨n, e, h1, h2, h3⟩ := onGrid_val fM
    refine ⟨n, e + 400, ?_, h2, by omega⟩
    rw [h1, zpow_add₀ (by norm_num), ← mul_assoc]; rfl
  have bM : |val M * 2 ^ (400 : ℕ)| ≤ 1 := by
    rw [abs_mul, abs_of_pos k0]
    refine (mul_le_mul_of_nonneg_right hM k0.le).trans ?_
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have fMs : Fin64 (M * d64 w400) := mul_fin fM p1 (by
    rw [p2]; exact bM.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have vMs : val (M * d64 w400) = val M * 2 ^ (400 : ℕ) := by
    rw [← p2] at gM ⊢; exact mul_exact fMs gM
  -- `Gs` is far above the subnormal range
  have em2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ Real.exp (val m) := by
    rw [two_exp]; apply Real.exp_le_exp.2; push_cast; linarith only [h0, l2]
  have Gs2 : (2 : ℝ) ^ (-676 : ℤ) ≤ Gs := by
    have a : (2 : ℝ) ^ (-676 : ℤ) * 2 ≤ Real.exp (val m) * 2 ^ (400 : ℕ) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right em2 k0.le)
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]; norm_num
    have := two_zpow_pos (-676)
    generalize (2 : ℝ) ^ (-676 : ℤ) = q at *
    linarith only [a, T3.2, this]
  have hη2 : η ≤ Gs / 2 ^ 70 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ Gs2
    unfold η
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g3 : |val (exPair K (d64 w400) m (d64 0)).1 + val (exPair K (d64 w400) m (d64 0)).2 - Gs| ≤
      Gs * (1 + 1 / 2 ^ 30) / 2 ^ 61 := by
    have t := abs_sub_le (val (exPair K (d64 w400) m (d64 0)).1 + val (exPair K (d64 w400) m (d64 0)).2)
      (Real.exp (val m) * 2 ^ (400 : ℕ)) Gs
    clear_value Gs
    generalize Real.exp (val m) * 2 ^ (400 : ℕ) = Es at *
    linarith only [t, E3, T2, T3.2, Gs0]
  have g4 : |val (exPair K (d64 w400) m (d64 0)).2| ≤ Gs / 2 ^ 39 := by
    clear_value Gs
    generalize Real.exp (val m) * 2 ^ (400 : ℕ) = Es at *
    linarith only [E4, T3.2, Gs0]
  obtain ⟨v, o1, o2, o3, o4, o5⟩ := sumR_spec fMs E1 E2 Gs0 Gs1 hη2
    (by rw [vMs]; exact bM.trans (by norm_num)) (g3.trans (by linarith only [Gs0])) (g4.trans (by linarith only [Gs0]))
  rw [vMs, show val M * 2 ^ (400 : ℕ) + Gs = (val M + G) * 2 ^ (400 : ℕ) by rw [hGs]; ring] at o3 o4 o5
  rw [abs_mul, abs_of_pos k0] at o4 o5
  unfold tinyM
  simp only
  generalize exPair K (d64 w400) m (d64 0) = E at *
  rw [hv]
  cases hsm : small (sumR (M * d64 w400) E.1 E.2) E.1
  · rw [ite_eq_right (by decide)]
    have h33 := o4 hsm
    have oL : |v * 2 ^ (-400 : ℤ) - (val M + G)| ≤ |val M + G| * (17 / 16) * 33 / 2 ^ 61 + 0 := by
      rw [abs_mul, abs_of_pos k0] at o3
      have a : |v - (val M + G) * 2 ^ (400 : ℕ)| ≤ |val M + G| * 2 ^ (400 : ℕ) * (17 / 16) * 33 / 2 ^ 61 := by
        linarith only [o3, g3, g4, h33, Gs0]
      have c := mul_le_mul_of_nonneg_right a q0.le
      rw [← abs_of_pos q0, ← abs_mul, abs_of_pos q0, sub_mul, mul_assoc (val M + G), e4, mul_one] at c
      refine c.trans (le_of_eq ?_)
      linear_combination |val M + G| * (17 / 16) * 33 / 2 ^ 61 * e4
    have hr := rn_scaled oL (by
      have := ulp53 (val M + G); linarith only [this, abs_nonneg (val M + G)]) le_rfl
    have ev : v * 2 ^ (-400 : ℤ) * 2 ^ (400 : ℤ) = v := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
    rw [ev, ← o2, mul_zero, add_zero] at hr
    have fR : Fin64 (sumR (M * d64 w400) E.1 E.2 * d64 wM400) := mul_fin o1 p3 (by
      rw [p4, abs_mul, abs_of_pos q0]
      refine (mul_le_mul_of_nonneg_right (abs_val_le_max o1) q0.le).trans ?_
      refine (mul_le_mul_of_nonneg_right (max_lt_two_1024.le.trans (by rw [← zpow_natCast]; exact le_rfl : (2 : ℝ) ^ (1024 : ℕ) ≤ 2 ^ (1024 : ℤ))) q0.le).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨fR, ?_⟩
    rw [mul_val fR, p4]
    exact hr.trans (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_left rfl]
    have hc : |val M + G| ≤ G / 31 := by
      have := o5 hsm
      rw [hGs, show G * 2 ^ (400 : ℕ) / 31 = G / 31 * 2 ^ (400 : ℕ) by ring] at this
      exact le_of_mul_le_mul_right this k0
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cancel_real (m := val m) (a := -val M) (G := G)
      (by linarith only [d0]) (by rw [hG, sub_eq_add_neg]) (by
        rw [show G - -val M = val M + G by ring]; exact hc)
    have c2' : (2 : ℝ) ^ (-680 : ℤ) ≤ -val (M * d64 w400) := by
      have a := mul_le_mul_of_nonneg_right c2 k0.le
      rw [vMs, ← neg_mul]
      refine le_trans ?_ a
      rw [show G * (30 / 31) * 2 ^ (400 : ℕ) = Gs * (30 / 31) by rw [hGs]; ring]
      have z : (2 : ℝ) ^ (-680 : ℤ) = 2 ^ (-676 : ℤ) / 16 := by
        rw [eq_div_iff (by norm_num), show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      rw [z]
      have := two_zpow_pos (-676)
      generalize (2 : ℝ) ^ (-676 : ℤ) = q at *
      linarith only [Gs2, this]
    have k := cancel_spec b hD hL (j := -336) (a := -val M) fm (by linarith only [h0]) c6 fMs
      (word_normal fMs (by
        refine le_trans ?_ (c2'.trans (neg_le_abs _))
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      (by have := two_zpow_pos (-680); linarith only [c2', this]) (.inr ⟨rfl, c2'⟩)
      (by rw [vMs, show (-336 : ℤ) - 64 = -400 by norm_num]; linear_combination val M * e4) c3 c4 c5 c7
    rw [neg_neg, show Real.log (Real.exp (val m) + Real.exp (val M)) = val M + G from hv,
      show BitVec.ofInt 64 (-336) = -336#64 by decide] at k
    refine ⟨k.1, k.2.trans ?_⟩
    rw [abs_of_neg (by linarith only [c1] : val M < 0)]

/-- The result `M`. -/
private theorem keep_spec {m M : ℝ} (hmM : m ≤ M) (h : 2 ^ (60 : ℤ) ≤ |M| ∨ m - M ≤ -689 ∧ 2 ^ (-900 : ℤ) ≤ |M| ∨
    m ≤ -745 ∧ |M| ≤ 1 / 2 ^ 200) : |M - value m M| ≤ ulp (value m M) := by
  have d0 : m - M ≤ 0 := by linarith only [hmM]
  obtain ⟨G0, G1, G2, -⟩ := G_facts d0
  have hv : value m M = M + Real.log (1 + Real.exp (m - M)) := value_eq _ _
  rw [hv]
  set G := Real.log (1 + Real.exp (m - M))
  rw [show M - (M + G) = -G by ring, abs_neg, abs_of_pos G0]
  have t := abs_sub_abs_le_abs_sub M (M + G)
  rw [show M - (M + G) = -G by ring, abs_neg, abs_of_pos G0] at t
  have u53 := ulp53 (M + G)
  have l1 : 6931471 / 10000000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have l2 : Real.log 2 < 6931472 / 10000000 := by have := Real.log_two_lt_d9; linarith only [this]
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show (2 : ℝ) ^ (60 : ℤ) = 2 ^ 53 * 128 by norm_num] at h
    refine le_trans ?_ u53
    rw [le_div_iff₀ (by positivity)]
    linarith only [t, h, G1]
  · have e : Real.exp (m - M) ≤ 2 ^ (-990 : ℤ) := by
      rw [two_exp]; apply Real.exp_le_exp.2; push_cast; linarith only [h1, l2]
    have z1 : (2 : ℝ) ^ (-900 : ℤ) = 2 ^ (-990 : ℤ) * 2 ^ 90 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [z1] at h2
    have := two_zpow_pos (-990)
    generalize (2 : ℝ) ^ (-990 : ℤ) = q at *
    refine le_trans ?_ u53
    rw [le_div_iff₀ (by positivity)]
    linarith only [t, h2, e, G2, this]
  · have e : Real.exp (m - M) ≤ 2 ^ (-1074 : ℤ) := by
      rw [two_exp]; apply Real.exp_le_exp.2; push_cast
      have := (abs_le.1 h2).1
      linarith only [h1, l2, this, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100)]
    exact G2.trans (e.trans (ulp64_ge_min _))

private theorem m745_spec : Fin64 (d64 wM745) ∧ val (d64 wM745) = -745 := by
  have := of_decodes (w := wM745) (q := -745) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem m690_spec : Fin64 (d64 wLo) ∧ val (d64 wLo) = -690 := by
  have := of_decodes (w := wLo) (q := -690) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem word_pow {n : ℕ} : wordAbs (n * 2 ^ 52) = 2 ^ ((n : ℤ) - 1023) := by
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by positivity), Nat.add_zero,
    show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

private theorem not_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = false) :
    ¬ (0x7ff0000000000000#64).toNat < (absW x).toNat := by
  rw [sp64_absW]; exact not_lt.2 (word_not_nan h)

/-- **The other pairs.** -/
theorem slow_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : PAccData} (hD : PAccOK D) (hL : AccLinOK D)
    {m M : Binary64} (fm : Fin64 m) (fM : Fin64 M) (hmM : val m ≤ val M)
    (h : 2 ^ (60 : ℤ) ≤ |val M| ∨ val m - val M ≤ -689) :
    Fin64 (slow b K D m M) ∧
      |val (slow b K D m M) - value (val m) (val M)| ≤ ulp (value (val m) (val M)) + |val M| / 2 ^ 183 := by
  have w9 : wordAbs wM900.toNat = 2 ^ (-900 : ℤ) := by
    rw [show wM900.toNat = 123 * 2 ^ 52 by decide, word_pow]; norm_num
  have M200 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 200 := by
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have keep : ∀ {r : Binary64}, r = M → |val M - value (val m) (val M)| ≤ ulp (value (val m) (val M)) →
      Fin64 r ∧ |val r - value (val m) (val M)| ≤ ulp (value (val m) (val M)) + |val M| / 2 ^ 183 :=
    fun hr h => by rw [hr]; exact ⟨fM, h.trans (le_add_of_nonneg_right (by positivity))⟩
  have nm := not_nan (not_nan_of_fin fm)
  have nM := not_nan (not_nan_of_fin fM)
  unfold slow
  rw [ite_eq_right nm]
  by_cases h9 : (absW M).toNat < wM900.toNat
  · rw [ite_eq_left h9]
    have hs := (word_cmp fM (c := wM900.toNat) (by decide)).1 (by rw [← sp64_absW]; exact h9)
    rw [w9] at hs
    obtain ⟨f7, v7⟩ := m745_spec
    have hd : val m - val M ≤ -689 := h.resolve_left fun c => by
      have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact absurd hs (not_lt.2 (this.trans c))
    by_cases h7 : d64 wM745 < m
    · rw [ite_eq_left (decide_eq_true h7)]
      rw [lt_iff f7 fm, v7] at h7
      exact tinyM_spec b hK hD hL fm fM hs.le h7 hd
    · rw [ite_eq_right (fun c => h7 (of_decide_eq_true c))]
      rw [lt_iff f7 fm, v7, not_lt] at h7
      exact keep rfl (keep_spec hmM (.inr (.inr ⟨h7, hs.le.trans M200⟩)))
  · rw [ite_eq_right h9, ite_eq_right nM]
    have hs := word_ge fM (c := wM900.toNat) (by decide) (by rw [← sp64_absW]; exact h9)
    rw [w9] at hs
    exact keep rfl (keep_spec hmM (h.imp id fun h => .inl ⟨h, hs⟩))

/-- **The value for `m ≤ M`.** -/
theorem main_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {D : PAccData} (hD : PAccOK D) (hL : AccLinOK D) {m M : Binary64} (fm : Fin64 m) (fM : Fin64 M)
    (hmM : val m ≤ val M) :
    Fin64 (main b K W D m M) ∧
      |val (main b K W D m M) - value (val m) (val M)| ≤ ulp (value (val m) (val M)) + |val M| / 2 ^ 183 := by
  have w6 : wordAbs w64.toNat = 2 ^ (64 : ℤ) := by
    rw [show w64.toNat = 1087 * 2 ^ 52 by decide, word_pow]; norm_num
  have p6 : (2 : ℝ) ^ (60 : ℤ) ≤ 2 ^ (64 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e64 : (2 : ℝ) ^ (64 : ℤ) = 2 ^ (64 : ℕ) := by norm_cast
  unfold main inRange
  by_cases hM : (absW M).toNat < w64.toNat
  · have bM := (word_cmp fM (c := w64.toNat) (by decide)).1 (by rw [← sp64_absW]; exact hM)
    rw [w6, e64] at bM
    rw [ite_eq_left hM]
    by_cases hm : (absW m).toNat < w64.toNat
    · have bm := (word_cmp fm (c := w64.toNat) (by decide)).1 (by rw [← sp64_absW]; exact hm)
      rw [w6, e64] at bm
      rw [ite_eq_left (decide_eq_true hm)]
      simp only
      have p9 : (2 : ℝ) ^ (64 : ℕ) ≤ 2 ^ (900 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      obtain ⟨f1, f2, v1, s1⟩ := t2s_spec fm (neg_fin fM) (bm.le.trans p9)
        (by rw [val_neg fM, abs_neg]; exact bM.le.trans p9)
      rw [val_neg fM, ← sub_eq_add_neg] at v1 s1
      have e := errH (val m - val M)
      rw [← v1, abs_sub_comm, show val m - val M - val (t2s m (-M)).1 = val (t2s m (-M)).2 by linarith only [s1]] at e
      obtain ⟨f7, v7⟩ := m690_spec
      by_cases h7 : d64 wLo < (t2s m (-M)).1
      · rw [ite_eq_left (decide_eq_true h7)]
        rw [lt_iff f7 f1, v7] at h7
        exact fast_spec b hK hI hD hL fm fM hmM bM.le f1 f2 s1 e h7
      · rw [ite_eq_right (fun c => h7 (of_decide_eq_true c))]
        rw [lt_iff f7 f1, v7, not_lt] at h7
        refine slow_spec b hK hD hL fm fM hmM (.inr ?_)
        have hη : η ≤ 1 / 4 := by
          unfold η
          rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        rw [abs_of_nonpos (by linarith only [hmM] : val m - val M ≤ 0)] at e
        have := (abs_le.1 e).2
        linarith only [this, s1, h7, hη]
    · rw [ite_eq_right (fun c => hm (of_decide_eq_true c))]
      have bm := word_ge fm (c := w64.toNat) (by decide) (by rw [← sp64_absW]; exact hm)
      rw [w6] at bm
      refine slow_spec b hK hD hL fm fM hmM ?_
      by_cases h : (2 : ℝ) ^ (60 : ℤ) ≤ |val M|
      · exact .inl h
      · refine .inr ?_
        have a := abs_lt.1 (not_le.1 h)
        rw [show (2 : ℝ) ^ (60 : ℤ) = 1152921504606846976 by norm_num] at a
        rw [show (2 : ℝ) ^ (64 : ℤ) = 18446744073709551616 by norm_num] at bm
        rcases le_abs.1 bm with c | c
        · linarith only [a.2, c, hmM]
        · linarith only [a.1, c]
  · rw [ite_eq_right hM, ite_eq_right (by decide)]
    have bM := word_ge fM (c := w64.toNat) (by decide) (by rw [← sp64_absW]; exact hM)
    rw [w6] at bM
    exact slow_spec b hK hD hL fm fM hmM (.inl (p6.trans bM))

/-! ## The special inputs -/

/-- Off the finite pairs only the slow path runs. -/
private theorem main_ends (b : Bool) (K : Ker64) (D : PAccData) {m M : Binary64} (h : ¬ Fin64 m ∨ ¬ Fin64 M) :
    main b K W D m M = slow b K D m M := by
  have key : ∀ {x : Binary64}, ¬ Fin64 x → ¬ (absW x).toNat < w64.toNat := fun {x} hx hc => by
    apply hx
    apply fin_of_magword
    rw [sp64_absW, show w64.toNat = 0x43f0000000000000 by decide] at hc
    omega
  unfold main inRange
  rcases h with h | h
  · rw [ite_eq_right]
    rw [decide_eq_false (key h)]; split <;> decide
  · rw [ite_eq_right (key h), ite_eq_right (by decide)]

private theorem nan_word' {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) :
    (0x7ff0000000000000#64).toNat < (absW x).toNat := by
  rw [sp64_absW]; exact lt_of_lt_of_le (by decide) (sp64_nan_word h)

private theorem nan_add' {a b : Binary64} (h : ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN b = true) :
    ExecFloat.Binary.isNaN (a + b) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN h _

private theorem slow_nan (b : Bool) (K : Ker64) (D : PAccData) {m M : Binary64}
    (h : ExecFloat.Binary.isNaN m = true ∨ ExecFloat.Binary.isNaN M = true) :
    ExecFloat.Binary.isNaN (slow b K D m M) = true := by
  unfold slow
  by_cases hm : (0x7ff0000000000000#64).toNat < (absW m).toNat
  · rw [ite_eq_left hm]; exact nan_add' h
  · have hM : ExecFloat.Binary.isNaN M = true := h.resolve_left fun c => hm (nan_word' c)
    have w := nan_word' hM
    rw [ite_eq_right hm, ite_eq_right (fun c => absurd (c.trans (by decide : wM900.toNat < _)) (not_lt.2 w.le)),
      ite_eq_left w]
    exact nan_add' h

/-- An infinite number is one of the two. -/
private theorem three {y : Binary64} (h : ExecFloat.Binary.isNaN y = false) : Fin64 y ∨ y = inf64 ∨ y = ninf64 := by
  cases hf : ExecFloat.Binary.isFinite y
  · right
    have hw := word_inf hf h
    have := toNatBits_lt64 y
    rcases (by omega : ExecFloat.Binary.toNatBits y = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits y = 0xfff0000000000000) with e | e
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits y, e]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits y, e]; rfl
  · exact .inl hf

private theorem fin_inf {x : Binary64} (fx : Fin64 x) : x < inf64 ∧ ¬ inf64 < x ∧ ninf64 < x ∧ ¬ x < ninf64 := by
  have i1 : Model.isInfinite (ExecFloat.Binary.toModel inf64) = true := by decide
  have i2 : Model.isNaN (ExecFloat.Binary.toModel inf64) = false := by decide
  have i3 : Model.signBit (ExecFloat.Binary.toModel inf64) = false := by decide
  have j1 : Model.isInfinite (ExecFloat.Binary.toModel ninf64) = true := by decide
  have j2 : Model.isNaN (ExecFloat.Binary.toModel ninf64) = false := by decide
  have j3 : Model.signBit (ExecFloat.Binary.toModel ninf64) = true := by decide
  have f : Model.isFinite (ExecFloat.Binary.toModel x) = true := fx
  have fn := Model.isNaN_eq_false_of_isFinite_eq_true _ f
  have fi := Model.isInfinite_eq_false_of_isFinite_eq_true _ f
  simp only [ExecFloat.Binary.lt_iff_compare_eq_lt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Model.compare (ExecFloat.Binary.toModel x) _ = some .lt
    rw [Model.compare_eq_some_compareNonNaN _ _ fn i2]; simp [Model.compareNonNaN, i1, fi, i3]
  · change ¬ Model.compare _ (ExecFloat.Binary.toModel x) = some .lt
    rw [Model.compare_eq_some_compareNonNaN _ _ i2 fn]; simp [Model.compareNonNaN, i1, fi, i3]
  · change Model.compare _ (ExecFloat.Binary.toModel x) = some .lt
    rw [Model.compare_eq_some_compareNonNaN _ _ j2 fn]; simp [Model.compareNonNaN, j1, fi, j3]
  · change ¬ Model.compare (ExecFloat.Binary.toModel x) _ = some .lt
    rw [Model.compare_eq_some_compareNonNaN _ _ fn j2]; simp [Model.compareNonNaN, j1, fi, j3]

/-- The maximum of an infinity and a number. -/
private theorem max_inf {y : Binary64} (h : ExecFloat.Binary.isNaN y = false) :
    (if decide (inf64 < y) then y else inf64) = inf64 ∧ (if decide (y < inf64) then inf64 else y) = inf64 ∧
      (if decide (ninf64 < y) then y else ninf64) = y ∧ (if decide (y < ninf64) then ninf64 else y) = y := by
  rcases three h with f | rfl | rfl
  · obtain ⟨a, b, c, d⟩ := fin_inf f
    simp only [a, b, c, d, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, and_self]
  · have a : ¬ inf64 < inf64 := by decide
    have b : ninf64 < inf64 := by decide
    have c : ¬ inf64 < ninf64 := by decide
    simp only [a, b, c, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, and_self]
  · have a : ¬ inf64 < ninf64 := by decide
    have b : ninf64 < inf64 := by decide
    have c : ¬ ninf64 < ninf64 := by decide
    simp only [a, b, c, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, and_self]

/-- The slow path at an infinite minimum or maximum. -/
private theorem slow_inf (b : Bool) (K : Ker64) (D : PAccData) {m M : Binary64} (hm : ExecFloat.Binary.isNaN m = false)
    (hM : ExecFloat.Binary.isNaN M = false) (h : M = inf64 ∨ m = ninf64) : slow b K D m M = M := by
  unfold slow
  rw [ite_eq_right (not_nan hm), ite_eq_right (not_nan hM)]
  rcases h with rfl | rfl
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide : ¬ decide (d64 wM745 < ninf64) = true), ite_self]

theorem la_ends (b : Bool) (K : Ker64) (D : PAccData) : LogaddexpEnds64 (la b K W D) := by
  have i1 : ¬ Fin64 inf64 := by decide
  have i2 : ¬ Fin64 ninf64 := by decide
  have n1 : ExecFloat.Binary.isNaN inf64 = false := by decide
  have n2 : ExecFloat.Binary.isNaN ninf64 = false := by decide
  have pick : ∀ {x y : Binary64} (c : Bool), (ExecFloat.Binary.isNaN x = false) → (ExecFloat.Binary.isNaN y = false) →
      ExecFloat.Binary.isNaN (if c then x else y) = false := fun c hx hy => by
    cases c
    · exact hy
    · exact hx
  refine ⟨fun x y h => ?_, fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · unfold la
    have h' : ExecFloat.Binary.isNaN (if decide (x < y) then x else y) = true ∨
        ExecFloat.Binary.isNaN (if decide (x < y) then y else x) = true := by
      cases decide (x < y)
      · exact h.symm
      · exact h
    rw [main_ends b K D (h'.imp (fun h => nan_not_fin h) (fun h => nan_not_fin h))]
    exact slow_nan b K D h'
  · obtain ⟨a, -, -, -⟩ := max_inf hy
    unfold la
    rw [a, main_ends b K D (.inr i1), slow_inf b K D (pick _ n1 hy) n1 (.inl rfl)]
  · obtain ⟨-, a, -, -⟩ := max_inf hy
    unfold la
    rw [a, main_ends b K D (.inr i1), slow_inf b K D (pick _ hy n1) n1 (.inl rfl)]
  · obtain ⟨-, -, a, -⟩ := max_inf hy
    unfold la
    rw [a]
    have e : (if decide (ninf64 < y) then ninf64 else y) = ninf64 := by
      rcases Bool.eq_false_or_eq_true (decide (ninf64 < y)) with c | c
      · rw [c]; rfl
      · rw [c] at a ⊢; exact a.symm
    rw [e, main_ends b K D (.inl i2), slow_inf b K D n2 hy (.inr rfl)]
  · obtain ⟨-, -, -, a⟩ := max_inf hy
    unfold la
    rw [a]
    have e : (if decide (y < ninf64) then y else ninf64) = ninf64 := by
      rcases Bool.eq_false_or_eq_true (decide (y < ninf64)) with c | c
      · rw [c] at a ⊢; exact a.symm
      · rw [c]; rfl
    rw [e, main_ends b K D (.inl i2), slow_inf b K D n2 hy (.inr rfl)]

/-- **`logaddexp` keeps its promise.** -/
theorem la_spec (b : Bool) {K : Ker64} {KI : Ker64IR} (hE : Ker64IR.Eval KI K) (hK : ChKerGood K)
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : PAccData} (hD : PAccOK D) (hL : AccLinOK D)
    (name : String) : LogaddexpStrong64 (laFn b KI W D name).run 0 := by
  have hr : (laFn b KI W D name).run = la b K W D := by funext x y; exact laFn_run b hE W D name x y
  rw [hr]
  refine ⟨fun x y fx fy => ?_, la_ends b K D⟩
  rw [zpow_zero, one_mul]
  unfold la
  by_cases h : x < y
  · simp only [decide_eq_true h, ite_true]
    rw [lt_iff fx fy] at h
    rw [max_eq_right h.le]
    exact main_spec b hK hI hD hL fx fy h.le
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
    rw [lt_iff fx fy, not_lt] at h
    rw [max_eq_left h, show value (val x) (val y) = value (val y) (val x) by unfold value; rw [add_comm]]
    exact main_spec b hK hI hD hL fy fx h

end Mathri.Special.Logaddexp.F64
