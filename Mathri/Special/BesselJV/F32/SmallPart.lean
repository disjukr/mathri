/-
**Orders `a < 6` of the binary32 `jv` and `yv`** (`sm_ok`), but for row 0 at `x²/4 < 137/5040` (`Mathri.Special.BesselJV.F32.SmallLowPart`).
-/
module

public import Mathri.Special.BesselJV.F32.Part
public import Mathri.Special.BesselJV.F32.FnRest
public import Mathri.Special.BesselV.F32.SmallArg
import Mathri.Special.BesselJV.F32.SmallCt
import Mathri.Special.BesselJV.F32.SmallE1
import Mathri.Special.BesselJV.F32.SmallMix
import Mathri.Special.BesselJV.F32.SmallPow
import Mathri.Special.BesselJV.F32.SmallTab
import Mathri.Special.BesselJV.SmallExt
import Mathri.Special.BesselJV.SmallRows
import Mathri.Special.BesselV.F32.PreSpec
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-- `T² ≤ e^(2aL)` near `L = 0` and everywhere. -/
theorem tsq_le {a L : ℝ} (a0 : 0 ≤ a) (a6 : a ≤ 6) (L1 : L ≤ 21 / 10) : Real.exp (a * L) ^ 2 ≤ 2 ^ 37 ∧ (|L| ≤ 1 / 16 → Real.exp (a * L) ^ 2 ≤ 22 / 10) := by
  have l2 := Real.log_two_gt_d9
  rw [← Real.exp_nat_mul]
  constructor
  · rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 37), Real.log_pow, Real.exp_le_exp]; push_cast
    rcases le_total 0 L with h | h
    · linarith only [mul_le_mul a6 L1 h (by norm_num), l2]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos a0 h, l2]
  · intro h
    have e : Real.exp ((2 : ℕ) * (a * L)) ≤ Real.exp (3 / 4) := by
      rw [Real.exp_le_exp]; push_cast
      have := (le_abs_self _).trans (le_of_eq (abs_mul a L))
      rw [abs_of_nonneg a0] at this
      linarith only [this, mul_le_mul a6 h (abs_nonneg _) (by norm_num)]
    refine e.trans ?_
    have h4 : Real.exp (3 / 4) ^ 4 ≤ (22 / 10) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
      have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4

theorem sm_ok (fma : Bool) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 ≤ val a) (a6 : val a < 6) (hg : Gr (val a)) (x0 : 1 / 2 ^ 149 ≤ val x)
    (fy : Fin64 (syF x)) (vy : val (syF x) = val x ^ 2 / 4) (hd : val x ^ 2 - val a ^ 2 ≤ 3399991 / 100000) (lo : ixW (ktF a) = BitVec.ofNat 32 0 → 137 / 5040 ≤ val x ^ 2 / 4) :
    PartOK (val a) (val x) (smJ fma a x) (smY fma a x) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have t0 := half_pos xp
  obtain ⟨k, hk, hw, k0, k1, ff, f1, fe⟩ := row_ok6 fa a0 a6 hg
  obtain ⟨-, fm, m1, m0, m1', hm⟩ := mu_ok6 fa a0 hg hk hw k0 k1
  have kr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a2 : val a ^ 2 ≤ ((k + 1) / 2) ^ 2 := pow_le_pow_left₀ a0 (by linarith only [k1]) 2
  have y1 : val x ^ 2 / 4 ≤ ((k + 1) ^ 2 + 13599964 / 100000) / 16 := by linarith only [a2, hd]
  have x16 : val x ≤ 16 := by
    have := pow_le_pow_left₀ a0 a6.le 2
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (by linarith only [this, hd])
  obtain ⟨fl, l1, l0, el⟩ := sl_ok fma fx x0 x16
  have L0 : |Real.log (val x / 2)| ≤ 104 := abs_le.2 ⟨l0, by linarith only [l1]⟩
  obtain ⟨κ, fC, κ0, κ1, κ2, eC⟩ := ct_ok fma fm fl m1' m0 t0 hm L0 el
  obtain ⟨fP, hP⟩ := pw_ok fma fa fl a0 a6.le L0 l1 el
  have y0 : 0 ≤ val (syF x) := by rw [vy]; positivity
  obtain ⟨fH, eH⟩ := smH_ok fma hk hw ff f1 fe fy y0 (by rw [vy]; exact y1)
  obtain ⟨fG, eG⟩ := smG_ok fma fa a0 a6 hk hw k0 k1 fy y0 (by rw [vy]; exact y1) rfl
  have y1' : val x ^ 2 / 4 ≤ ((k + 1) ^ 2 + 136) / 16 := by linarith only [y1]
  obtain ⟨mJ, mY, Q, dG, dH, bJ, bY, mj0, mj1, my0, my1, Q0, Q1, g0, g1, h0, h1, bm, hdJ, hJ, hdY, hY', ym, hq, hQ, tG, tH, fin, fin2⟩ :=
    rows_out hk k0 k1 xp (fun h => lo (by rw [hw, h])) y1' rfl
  have hY := hY'.trans ym
  rw [vy] at eH eG
  have Te : Real.exp (val a * Real.log (val x / 2)) = (val x / 2) ^ val a := by rw [Real.rpow_def_of_pos t0, mul_comm]
  obtain ⟨T2, T3⟩ := tsq_le a0 a6.le l1
  rw [Te] at T2 T3 hP
  have Tp := Real.rpow_pos_of_pos t0 (val a)
  have Ti : (val x / 2) ^ (-val a) = 1 / (val x / 2) ^ val a := by rw [Real.rpow_neg t0.le, one_div]
  have e1 : jV (val a) (val x) = (val x / 2) ^ val a * ((val x / 2) ^ (-val a) * jV (val a) (val x)) := by rw [Ti]; field_simp
  have lb := lam_big t0 m1 L0
  have hb : (1 : ℝ) ≤ hB k := by exact_mod_cast hB_ge k hk
  have gb : (1 : ℝ) ≤ (if k < 6 then 6 else 1) := by split_ifs <;> norm_num
  have GG := (abs_sub_le _ _ _).trans (add_le_add eG tG)
  have HH : |val (smH fma a (syF x)) + ((val x / 2) ^ val a) ^ 2 * (cC (val a - ((k + 1) / 2 : ℕ)) * lam (val a - ((k + 1) / 2 : ℕ)) (val x / 2)) *
      ((val x / 2) ^ (-val a) * jV (val a) (val x)) - (val x / 2) ^ val a * yV (val a) (val x)| ≤ dH + (hB k : ℝ) / 2 ^ 44 := by
    have := abs_add_le (val (smH fma a (syF x)) - ev2 (4 * val a - (2 * k + 1)) (32 / ((k + 1) ^ 2 + 136) * (val x ^ 2 / 4) - 1) (nH k) / 2 ^ 120) (ev2 (4 * val a - (2 * k + 1)) (32 / ((k + 1) ^ 2 + 136) * (val x ^ 2 / 4) - 1) (nH k) / 2 ^ 120 +
      ((val x / 2) ^ val a) ^ 2 * (cC (val a - ((k + 1) / 2 : ℕ)) * lam (val a - ((k + 1) / 2 : ℕ)) (val x / 2)) * ((val x / 2) ^ (-val a) * jV (val a) (val x)) - (val x / 2) ^ val a * yV (val a) (val x))
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans (by linarith only [eH, tH]))
    ring
  have gg : 1 / 2 ^ 44 ≤ dG + (if k < 6 then (6 : ℝ) else 1) / 2 ^ 44 := by
    have := div_le_div_of_nonneg_right gb (by positivity : (0 : ℝ) ≤ 2 ^ 44); linarith only [this, g0]
  have hh : 1 / 2 ^ 44 ≤ dH + (hB k : ℝ) / 2 ^ 44 := by
    have := div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 ^ 44); linarith only [this, h0]
  rw [add_comm _ dG] at GG
  -- `T²·C`
  have hC : |((val x / 2) ^ val a) ^ 2 * val (ctF fma (muF a) (slF fma x)) + ((val x / 2) ^ val a) ^ 2 * (cC (val a - ((k + 1) / 2 : ℕ)) * lam (val a - ((k + 1) / 2 : ℕ)) (val x / 2))| ≤
      14751 / 10 ^ 14 * Q := by
    rw [← mul_add, abs_mul, abs_of_pos (by positivity)]
    have t := mul_le_mul_of_nonneg_left eC (by positivity : 0 ≤ ((val x / 2) ^ val a) ^ 2)
    have i1 : ((val x / 2) ^ val a) ^ 2 * (1 / 2 ^ 149) ≤ 1 / 2 ^ 112 := (mul_le_mul_of_nonneg_right T2 (by positivity)).trans (by norm_num)
    have i2 : ((val x / 2) ^ val a) ^ 2 * κ ≤ 22 / 10 * (131 / 100 / 2 ^ 53) := by
      rcases κ1 with h | h
      · rw [h, mul_zero]; positivity
      · exact mul_le_mul (T3 h) κ2 κ0 (by norm_num)
    norm_num at i1 i2 t ⊢; linarith only [i1, i2, t, hQ, Q0]
  -- the constant
  generalize hcl : cC (val a - ((k + 1) / 2 : ℕ)) * lam (val a - ((k + 1) / 2 : ℕ)) (val x / 2) = CL at *
  unfold smY smJ smP
  generalize hT : (val x / 2) ^ val a = T at *
  generalize exV fma (clF (a * slF fma x)) = P at *
  generalize smG fma a (syF x) = G at *
  generalize smH fma a (syF x) = H at *
  generalize ctF fma (muF a) (slF fma x) = C at *
  have bj1 : bJ ≤ 2 ^ 21 := bm.trans (by linarith only [mj1])
  have bj2 : bJ ≤ 2 ^ 22 := bj1.trans (by norm_num)
  rcases hP with ⟨hs, eP⟩ | ⟨hs, P0, P1⟩
  · have T0 : 1 / 2 ^ 432 ≤ T := by
      rw [← Te]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 432), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast
      linarith only [Real.log_two_gt_d9, hs]
    have T1 : T ≤ 2 ^ 20 := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (T2.trans (by norm_num))
    obtain ⟨f2, e2⟩ := mixJ_ok fP fG T0 T1 eP GG hJ bj2 gg g1
    obtain ⟨f3, e3⟩ := mixY_ok fP fH f2 fC T0 T1 eP e2 hJ bj2 gg g1 hh (h1.trans (by norm_num)) Q0 (Q1.trans (by norm_num)) hq hC HH hY
      (my1.trans (by norm_num))
    have fn := mix_fin a0 xp Tp e2 e3 e1 rfl hdJ hdY hJ bm hY' ym (le_trans (by positivity) gg) (le_trans (by positivity) hh) (by linarith only [Q0]) (by
      rw [add_assoc] at fin ⊢; exact fin) (by
      rw [add_assoc (dH + _)] at fin2 ⊢; exact fin2)
    have bJ0 := (abs_nonneg _).trans hJ
    have Qp : 0 < Q := by linarith only [Q0]
    refine ⟨⟨f2, ?_⟩, ⟨f3, ?_⟩, .inl fun c s _ => fn c s⟩
    · have := abs_sub_abs_le_abs_sub (val (P * G)) (T * ((val x / 2) ^ (-val a) * jV (val a) (val x)))
      rw [abs_mul T, abs_of_pos Tp] at this
      have b : T * ((1 + 1 / 10 ^ 6) * (dG + (if k < 6 then 6 else 1) / 2 ^ 44) + 13 / 10 ^ 14 * bJ + bJ) ≤ 2 ^ 20 * 2 ^ 23 :=
        mul_le_mul T1 (by linarith only [g1, bj1]) (by positivity) (by positivity)
      have b2 := mul_le_mul_of_nonneg_left hJ Tp.le
      refine le_trans ?_ (le_trans (by norm_num : (2 : ℝ) ^ 20 * 2 ^ 23 ≤ 2 ^ 43) (p2_le (by norm_num : 43 ≤ 700)))
      linarith only [this, b, b2, e2]
    · have := abs_sub_abs_le_abs_sub (T * val (H / P - P * G * C)) (T * yV (val a) (val x))
      rw [abs_mul T, abs_of_pos Tp] at this
      have q1 : Q * (dG + (if k < 6 then 6 else 1) / 2 ^ 44) ≤ 2 ^ 50 * 1 := mul_le_mul Q1 g1 (le_trans (by positivity) gg) (by positivity)
      have q2 : Q * bJ ≤ 2 ^ 50 * 2 ^ 21 := mul_le_mul Q1 bj1 bJ0 (by positivity)
      have b : T * |val (H / P - P * G * C)| ≤ 2 ^ 55 := by norm_num at e3 q1 q2 ⊢; linarith only [this, e3, q1, q2, hY, my1, h1]
      refine le_of_mul_le_mul_left (b.trans ?_) Tp
      refine le_trans ?_ (mul_le_mul_of_nonneg_right T0 (by positivity))
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]; exact p2_le (by norm_num)
  · -- the clamp
    have a29 : 28 / 10 ≤ val a := by
      by_contra h
      have := mul_le_mul_of_nonneg_left l0 a0
      linarith only [this, hs, not_le.1 h]
    have k5 : 5 ≤ k := by
      have : (4 : ℝ) < k := by linarith only [a29, k1]
      have : 4 < k := by exact_mod_cast this
      omega
    have l5 : Real.log (val x / 2) ≤ -49 := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (not_le.1 h).le a0
      linarith only [this, hs, a6]
    have t5 : val x / 2 ≤ 1 / 2 ^ 70 := by
      rw [← Real.exp_log t0, ← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 70), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast
      linarith only [Real.log_two_lt_d9, l5]
    have T1 : T ≤ 1 / 2 ^ 430 := by
      rw [← Te]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / 2 ^ 430), one_div, Real.log_inv, Real.log_pow, Real.exp_le_exp]; push_cast
      linarith only [Real.log_two_lt_d9, hs]
    have x2 : val x ^ 2 / 4 ≤ 1 := by
      have := pow_le_pow_left₀ t0.le t5 2
      norm_num at this; linarith only [this]
    obtain ⟨mJ', mY', Q', dG', dH', bJ', bY', -, -, -, my', -, -, -, -, -, -, -, -, -, -, hY₁, ym', -⟩ :=
      rows_out (k := k - 2) (a := val a - 1) (by omega) (by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [k0])
        (by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [k1]) xp (fun h => by omega) (by
          have : (0 : ℝ) ≤ (((k - 2 : ℕ) : ℝ) + 1) ^ 2 := sq_nonneg _
          linarith only [this, x2]) rfl
    have yl := y_tiny (by linarith only [a29]) a6.le xp (t5.trans (by norm_num)) hJ bm mj1 (by rw [hT]; exact hdJ) (hY₁.trans (by linarith only [ym', my']))
    rw [hT] at yl
    have cb : |CL| ≤ 2 ^ 161 := by
      have c := (cC_le m1).trans (by rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_three] : 1 / Real.pi ≤ 1 / 2)
      rw [← hcl, abs_mul]; exact (mul_le_mul c lb (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have Cb : |val C| ≤ 2 ^ 170 := by
      have := abs_sub_abs_le_abs_sub (val C) (-CL)
      rw [sub_neg_eq_add, abs_neg] at this
      norm_num at eC lb cb κ2 ⊢; linarith only [this, eC, lb, cb, κ2]
    have hm' : mJ * (dH + (hB k : ℝ) / 2 ^ 44) ≤ 1 / 10 ^ 7 := by
      have gp : 0 < dG + (if k < 6 then (6 : ℝ) else 1) / 2 ^ 44 := lt_of_lt_of_le (by positivity) gg
      have bJ0 := (abs_nonneg _).trans hJ
      have Qp : 0 < Q := by linarith only [Q0]
      have n2 : 0 ≤ mJ * (Q * (dG + (if k < 6 then (6 : ℝ) else 1) / 2 ^ 44)) := by positivity
      have n3 : 0 ≤ mJ * (Q * bJ) := by positivity
      have n4 : 0 ≤ mY * (dG + (if k < 6 then (6 : ℝ) else 1) / 2 ^ 44) := by positivity
      have n5 : 0 ≤ mJ * mY := by positivity
      norm_num at fin ⊢; linarith only [fin, n2, n3, n4, n5]
    have q0 : |T ^ 2 * CL| ≤ 1 / 2 ^ 200 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul (pow_le_pow_left₀ Tp.le T1 2) cb (abs_nonneg _) (by positivity)).trans ?_
      rw [div_pow, one_pow, ← pow_mul, show 430 * 2 = 161 + 699 by norm_num, pow_add, one_div_mul_eq_div, div_mul_eq_div_div, div_self (by positivity)]
      exact i2_le (by norm_num)
    obtain ⟨r1, r2, r3⟩ := mix_ext (by linarith only [a29]) fP fG fH fC Tp T1 P0 P1 GG g1 hJ bj2 Cb q0 HH mj0 mj1 hm' yl
      (hY.trans (by linarith only [my1])) (h1.trans (by norm_num)) e1 rfl
    exact ⟨r1, r2, .inr r3⟩

end Mathri.Special.BesselJV.F32
