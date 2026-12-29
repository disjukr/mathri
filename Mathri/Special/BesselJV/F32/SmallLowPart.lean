/-
**Orders `a ≤ 1/2` and `x²/4 ≤ 137/5040` of the binary32 `jv` and `yv`** (`sm_low`): errors relative to `J` and `Y`; and all orders `a < 6` (`sm_all`).
-/
module

public import Mathri.Special.BesselJV.F32.SmallPart
import Mathri.Special.BesselJV.F32.SmallCt
import Mathri.Special.BesselJV.F32.SmallE1
import Mathri.Special.BesselJV.F32.SmallMix
import Mathri.Special.BesselJV.F32.SmallPow
import Mathri.Special.BesselJV.F32.SmallTab
import Mathri.Special.BesselJV.RowLow
import Mathri.Special.BesselV.F32.PreSpec
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-- The signs of `c` and `s`. -/
private theorem cs_low {a c s : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (h : Cs a c s) : 0 ≤ c ∧ 0 ≤ s ∨ 0 ≤ c ∧ s ≤ 0 ∧ (c ≤ -s ∧ a ≤ 1 / 4 ∨ 1 / 4 ≤ a) := by
  have pp := Real.pi_pos
  have p0 : 0 ≤ Real.pi * a := by positivity
  have p1 : Real.pi * a ≤ Real.pi / 2 := by linarith only [mul_le_mul_of_nonneg_left a1 pp.le]
  have c0 : 0 ≤ Real.cos (Real.pi * a) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [p0, pp]) p1
  have s0 : 0 ≤ Real.sin (Real.pi * a) := Real.sin_nonneg_of_nonneg_of_le_pi p0 (by linarith only [p1, pp])
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨c0, s0⟩
  · exact .inl ⟨zero_le_one, le_rfl⟩
  · refine .inr ⟨s0, by linarith only [c0], ?_⟩
    rcases le_total (1 / 4) a with h | h
    · exact .inr h
    · left
      have p4 := mul_le_mul_of_nonneg_left h pp.le
      rw [neg_neg]
      have e1 : Real.sin (Real.pi * a) ≤ Real.sin (Real.pi / 4) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [p0, pp]) (by linarith only [pp]) (by linarith only [p4])
      have e2 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * a) := Real.cos_le_cos_of_nonneg_of_le_pi p0 (by linarith only [pp]) (by linarith only [p4])
      rw [Real.sin_pi_div_four] at e1; rw [Real.cos_pi_div_four] at e2; exact ⟨e1.trans e2, h⟩
  · exact .inr ⟨le_rfl, by norm_num, (le_total a (1 / 4)).imp (fun h => ⟨by norm_num, h⟩) id⟩

theorem sm_low (fma : Bool) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 ≤ val a) (a6 : val a < 6) (hg : Gr (val a)) (hw0 : ixW (ktF a) = BitVec.ofNat 32 0)
    (x0 : 1 / 2 ^ 149 ≤ val x)     (fy : Fin64 (syF x)) (vy : val (syF x) = val x ^ 2 / 4) (lo : val x ^ 2 / 4 ≤ 137 / 5040) : PartOK (val a) (val x) (smJ fma a x) (smY fma a x) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have t0 := half_pos xp
  obtain ⟨k, hk, hw, k0, k1, ff, f1, fe⟩ := row_ok6 fa a0 a6 hg
  obtain ⟨-, fm, -, m0, m1', hm⟩ := mu_ok6 fa a0 hg hk hw k0 k1
  have k00 : k = 0 := by
    have := congrArg BitVec.toNat (hw.symm.trans hw0)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  subst k00
  have a1 : val a ≤ 1 / 2 := by push_cast at k1; linarith only [k1]
  have y20 : val x ^ 2 / 4 ≤ 137 / 1440 := by linarith only [lo]
  have x16 : val x ≤ 16 := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (by linarith only [lo])
  obtain ⟨fl, l1, l0, el⟩ := sl_ok fma fx x0 x16
  have L0 : |Real.log (val x / 2)| ≤ 104 := abs_le.2 ⟨l0, by linarith only [l1]⟩
  have t1 : Real.log (val x / 2) ≤ -1 / 2 := by
    have h : Real.log (val x / 2) ≤ val x / 2 - 1 := Real.log_le_sub_one_of_pos t0
    have : val x / 2 ≤ 1 / 2 := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (by linarith only [lo])
    linarith only [h, this]
  obtain ⟨fP, hP⟩ := pw_ok fma fa fl a0 a6.le L0 l1 el
  have aL : -52 ≤ val a * Real.log (val x / 2) := by
    have := mul_le_mul a1 (by linarith only [l0] : -Real.log (val x / 2) ≤ 104) (by linarith only [t1]) (by norm_num)
    linarith only [this]
  replace hP := (hP.resolve_right fun h => by linarith only [h.1, aL]).2
  have hm : val (muF a) = val a ∨ val a = 0 ∧ val (muF a) = 1 / 2 ^ 200 := by norm_num at hm ⊢; exact hm
  have y0 : 0 ≤ val (syF x) := by rw [vy]; positivity
  have y1 : val (syF x) ≤ (((0 : ℕ) + 1) ^ 2 + 13599964 / 100000) / 16 := by rw [vy]; push_cast; linarith only [lo]
  obtain ⟨fH, eH⟩ := smH_ok fma hk hw ff f1 fe fy y0 y1
  obtain ⟨fG, eG⟩ := smG_ok fma fa a0 a6 hk hw k0 k1 fy y0 y1 rfl
  obtain ⟨rG, rH⟩ := RowLow.out (s := 2 * val a) (x := val x) (by linarith only [a0]) (by linarith only [a1]) xp lo
  obtain ⟨s1, s2, s3⟩ := low_size a0 a1 xp lo
  have N := low_neg a0 a1 xp y20
  have j0 := low_pos a0 xp y20
  have jb := (j_bd a0 xp y20).2.1
  have gb := (gam_bd a0 a1).2
  have ll := lam_le (μ := val a) t0 rfl
  rw [vy] at eH eG
  rw [show 2 * val a / 2 = val a by ring] at rG rH
  have cx := cx_le (hOK hk).1 (t := 4 * val a - 1) (u := 32 / 137 * (val x ^ 2 / 4) - 1) (abs_le.2 ⟨by linarith only [a0], by linarith only [a1]⟩)
    (abs_le.2 ⟨by linarith only [sq_nonneg (val x)], by linarith only [lo]⟩)
  change |ev2 _ _ (nH 0) / 2 ^ 120| ≤ _ at cx
  rw [show (hB 0 : ℝ) = 4 by norm_num [hB]] at cx eH
  rw [show 2 / 3 * val a - (2 * ((if 0 < 6 then 0 else 1 : ℕ) : ℝ) + 1) = 2 / 3 * val a - 1 by norm_num, ite_eq_left (by norm_num : 0 < 6), ite_eq_left (by norm_num : 0 < 6),
    ite_eq_left (by norm_num : 0 < 6)] at eG
  rw [show 4 * val a - (2 * ((0 : ℕ) : ℝ) + 1) = 4 * val a - 1 by norm_num, show (32 : ℝ) / ((((0 : ℕ) : ℝ) + 1) ^ 2 + 136) = 32 / 137 by norm_num] at eH
  have ea : ((0 : ℕ) : ℝ) + val a = val a := by push_cast; ring
  rw [jh, ea] at s1 rG
  rw [yh, ea] at s2 s3 rH
  rw [qh, ea, ← sq] at s3 rH
  rw [← sq] at ll
  have Te : Real.exp (val a * Real.log (val x / 2)) = (val x / 2) ^ val a := by rw [Real.rpow_def_of_pos t0, mul_comm]
  rw [Te] at hP
  have Tp := Real.rpow_pos_of_pos t0 (val a)
  have T1 : (val x / 2) ^ val a ≤ 1 := by
    rw [← Te, Real.exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos a0 (by linarith only [t1])
  have T0 : 1 / 2 ^ 432 ≤ (val x / 2) ^ val a := by
    rw [← Te, ← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 432), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast
    linarith only [Real.log_two_gt_d9, aL]
  have Ti : (val x / 2) ^ (-val a) = 1 / (val x / 2) ^ val a := by rw [Real.rpow_neg t0.le, one_div]
  have e1 : jV (val a) (val x) = (val x / 2) ^ val a * ((val x / 2) ^ (-val a) * jV (val a) (val x)) := by rw [Ti]; field_simp
  have U1 : (val x / 2) ^ (-val a) * jV (val a) (val x) ≤ 11501 / 10000 := by
    rw [Ti, one_div_mul_eq_div, div_le_iff₀ Tp]
    have := mul_le_mul_of_nonneg_left gb Tp.le
    norm_num at this ⊢; linarith only [jb, this, Tp]
  -- the logarithm's part is not large
  have q1 : |((val x / 2) ^ val a) ^ 2 * (cC (val a) * lam (val a) (val x / 2))| ≤ 70 := by
    have c := (cC_le (abs_le.2 ⟨by linarith only [a0], a1⟩)).trans (by rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_three] : 1 / Real.pi ≤ 334 / 1000)
    have m : ((val x / 2) ^ 2) ^ val a ≤ 1 := Real.rpow_le_one (by positivity) (by linarith only [lo]) a0
    rw [max_eq_left m, Real.log_pow, mul_one] at ll
    rw [show ((val x / 2) ^ val a) ^ 2 * (cC (val a) * lam (val a) (val x / 2)) = cC (val a) * (((val x / 2) ^ val a) ^ 2 * lam (val a) (val x / 2)) by ring, abs_mul]
    refine (mul_le_mul c ll (abs_nonneg _) (by norm_num)).trans ?_
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith only [L0]
  obtain ⟨-, fC, -⟩ := ct_ok fma fm fl m1' m0 t0 (μ := val a) hm L0 el
  have hC := ct_low fma fm fl m1' m0 t0 a0 t1 hm L0 el (M := 441 / 100 * -((val x / 2) ^ val a * yV (val a) (val x))) (by linarith only [s2]) (by linarith only [s2, s3])
  unfold smY smJ smP
  generalize ((val x / 2) ^ val a) ^ 2 * (cC (val a) * lam (val a) (val x / 2)) = q at *
  generalize hT : (val x / 2) ^ val a = T at *
  generalize exV fma (clF (a * slF fma x)) = P at *
  generalize smG fma a (syF x) = G at *
  generalize smH fma a (syF x) = H at *
  generalize ctF fma (muF a) (slF fma x) = C at *
  generalize ev2 (2 / 3 * val a - 1) (8 / 43 * (val x ^ 2 / 4) - 1) (nG 0) / 2 ^ 120 = GT at *
  generalize ev2 (4 * val a - 1) (32 / 137 * (val x ^ 2 / 4) - 1) (nH 0) / 2 ^ 120 = HT at *
  generalize hU : (val x / 2) ^ (-val a) * jV (val a) (val x) = U at *
  generalize hV : T * yV (val a) (val x) = W at *
  have GT1 : |GT| ≤ 10001 / 10000 * U := by
    have := abs_sub_abs_le_abs_sub GT U
    rw [abs_of_pos (by linarith only [s1] : 0 < U)] at this; linarith only [this, rG, s1]
  have W1 : -W ≤ 100 := by
    have a := abs_add_three (-(HT + q * GT - W)) HT (q * GT)
    rw [show -(HT + q * GT - W) + HT + q * GT = W by ring, abs_neg, abs_mul, abs_of_neg (by linarith only [s2] : W < 0)] at a
    have b := mul_le_mul q1 (GT1.trans (by linarith only [U1] : _ ≤ (1151 / 1000 : ℝ))) (abs_nonneg _) (by norm_num)
    linarith only [a, b, rH, cx, s2]
  have HH : |val H + q * GT - W| ≤ 2443 / 549755813888 * -W + 4 / 2 ^ 44 := by
    have := abs_add_le (val H - HT) (HT + q * GT - W)
    rw [show val H - HT + (HT + q * GT - W) = val H + q * GT - W by ring] at this; linarith only [this, eH, rH]
  obtain ⟨f2, e2⟩ := mixJ_ok fP fG T0 (T1.trans (by norm_num)) hP eG GT1 (by linarith only [U1]) (by norm_num) (by norm_num)
  obtain ⟨f3, e3⟩ := mixY_ok (Q := 31416 / 10000 * (441 / 100 * -W)) (mY := -W) (q := q) (h := 2443 / 549755813888 * -W + 4 / 2 ^ 44) fP fH f2 fC T0 (T1.trans (by norm_num)) hP e2 GT1
    (by linarith only [U1]) (by norm_num) (by norm_num) (by norm_num; linarith only [s2]) (by norm_num; linarith only [W1]) (by linarith only [s2]) (by linarith only [W1])
    (by linarith only [s2, s3]) (hC.trans (by linarith only [s2])) HH (by rw [abs_of_neg (by linarith only [s2])]; linarith only [s2]) (by linarith only [W1])
  -- relative errors
  have WU := mul_le_mul_of_nonneg_left U1 (by linarith only [s2] : 0 ≤ -W)
  have rJ : |val (P * G) - jV (val a) (val x)| ≤ 7288 / 10 ^ 12 * jV (val a) (val x) := by
    rw [e1]
    have t := abs_add_le (val (P * G) - T * GT) (T * (GT - U))
    rw [show val (P * G) - T * GT + T * (GT - U) = val (P * G) - T * U by ring, abs_mul T, abs_of_pos Tp] at t
    have u := mul_le_mul_of_nonneg_left rG Tp.le
    have v := mul_le_mul_of_nonneg_left s1 Tp.le
    norm_num at e2 ⊢; linarith only [t, e2, u, v, Tp]
  have rY : |T * val (H / P - P * G * C) - W| ≤ 7288 / 10 ^ 12 * -W := by
    refine e3.trans ?_
    norm_num at WU ⊢; linarith only [WU, s2]
  have rY' : |val (H / P - P * G * C) - yV (val a) (val x)| ≤ 7288 / 10 ^ 12 * -yV (val a) (val x) := by
    rw [← hV, ← mul_sub, abs_mul, abs_of_pos Tp] at rY
    refine le_of_mul_le_mul_left ?_ Tp; linarith only [rY]
  have J1 : jV (val a) (val x) ≤ 2 := by
    rw [e1]; exact (mul_le_mul T1 U1 (by linarith only [s1]) zero_le_one).trans (by norm_num)
  have Y1 : -yV (val a) (val x) ≤ 2 ^ 440 := by
    refine le_of_mul_le_mul_left ?_ Tp
    rw [mul_neg, hV]
    refine W1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right T0 (by positivity)))
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), show (2 : ℝ) ^ 440 = 256 * 2 ^ 432 by rw [pow_add _ 432 8]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have aJ := abs_sub_abs_le_abs_sub (val (P * G)) (jV (val a) (val x))
  have aY := abs_sub_abs_le_abs_sub (val (H / P - P * G * C)) (yV (val a) (val x))
  rw [abs_of_pos j0] at aJ
  rw [abs_of_neg N] at aY
  refine ⟨⟨f2, ?_⟩, ⟨f3, ?_⟩, .inl fun c s h => ?_⟩
  · refine le_trans (by linarith only [aJ, rJ, J1] : _ ≤ (4 : ℝ)) (le_trans (by norm_num) (p2_le (by norm_num : 2 ≤ 700)))
  · refine le_trans (by linarith only [aY, rY', N] : _ ≤ 2 * -yV (val a) (val x)) (le_trans (mul_le_mul_of_nonneg_left Y1 (by norm_num)) ?_)
    rw [← pow_succ']; exact p2_le (by norm_num)
  · have cs := cs_low a0 a1 h
    have m1 := low_refl a0 a1 xp lo cs rJ rY'
    obtain ⟨σ, τ, σ1, τ1, st⟩ := abs_add_two (c * val (P * G)) (s * val (H / P - P * G * C))
    have m2 := low_refl a0 a1 xp lo cs (ε := 1001 / 1000) (eJ := σ * val (P * G)) (eY := τ * val (H / P - P * G * C))
      (by rw [abs_mul, σ1, one_mul]; linarith only [aJ, rJ, j0]) (by rw [abs_mul, τ1, one_mul]; linarith only [aY, rY', N])
    rw [show c * (σ * val (P * G)) - s * (τ * val (H / P - P * G * C)) = σ * (c * val (P * G)) - τ * (s * val (H / P - P * G * C)) by ring, ← st] at m2
    have C0 := CV_nonneg (val a) (val x) c s
    change _ ≤ _ * CV (val a) (val x) c s at m1 m2
    norm_num [-abs_mul] at m1 m2 ⊢; linarith only [m1, m2, C0]

/-- **Orders `a < 6`.** -/
theorem sm_all (fma : Bool) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 ≤ val a) (a6 : val a < 6) (hg : Gr (val a)) (x0 : 1 / 2 ^ 149 ≤ val x)
    (fy : Fin64 (syF x)) (vy : val (syF x) = val x ^ 2 / 4) (hd : val x ^ 2 - val a ^ 2 ≤ 3399991 / 100000) : PartOK (val a) (val x) (smJ fma a x) (smY fma a x) := by
  by_cases h : ixW (ktF a) = BitVec.ofNat 32 0 ∧ val x ^ 2 / 4 ≤ 137 / 5040
  · exact sm_low fma fa fx a0 a6 hg h.1 x0 fy vy h.2
  · exact sm_ok fma fa fx a0 a6 hg x0 fy vy hd fun k => (not_le.1 fun l => h ⟨k, l⟩).le

end Mathri.Special.BesselJV.F32
