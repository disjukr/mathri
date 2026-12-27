/-
The real-number part of the error bound of the table branch of the kernel `Mathri.Atan.amK`, the
sum (`amk_tail`), from what `Mathri.Atan.amk_red` says of the reduction.
-/
module

public import Mathri.Atan.F64.AnyMode.KernelErr
import Mathri.Atan.F64.CR.XKerR

@[expose] public section

namespace Mathri.Atan

open _root_.Real

set_option exponentiation.threshold 2000

/-- **The sum**: `s + L` against `arctan (q + d)`. -/
theorem amk_tail {q d t R zh res S T P th tl r r2 s es e L : ℝ} (hq0 : 129 / 32768 ≤ q)
    (hQt : |q - t| ≤ q / 2 ^ 7) (ht0 : 1 / 256 < t) (hd : |d| ≤ q / 2 ^ 48)
    (hTab : |th + tl - arctan t| ≤ arctan t / 2 ^ 100) (hTl : |tl| ≤ th / 2 ^ 52)
    (hz : |zh - (q - t) / (1 + q * t)| ≤ |(q - t) / (1 + q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hHz : |(q + d - t) / (1 + (q + d) * t) - zh| ≤ 11 / 10 * arctan q / 2 ^ 48)
    (hzz : |zh + R * res - (q + d - t) / (1 + (q + d) * t)| ≤ arctan q / 2 ^ 92)
    (eS : |S - zh * zh| ≤ |zh * zh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eT : |T - zh * S| ≤ |zh * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hP : |P - amPe (zh * zh)| ≤ 1 / 2 ^ 51) (hPb : |P| ≤ 35 / 100)
    (er : |r - (R * res + tl)| ≤ |R * res + tl| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er2 : |r2 - (T * P + r)| ≤ |T * P + r| / 2 ^ 52 + 1 / 2 ^ 1000)
    (es0 : |s - (th + zh)| ≤ |th + zh| / 2 ^ 52 + 1 / 2 ^ 1000) (hes : es = th - s)
    (ee : |e - (es + zh)| ≤ |es + zh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eL : |L - (r2 + e)| ≤ |r2 + e| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |s + L - arctan (q + d)| ≤ arctan (q + d) / 2 ^ 63 ∧ |L| ≤ arctan (q + d) / 2 ^ 16 := by
  have hq : 0 < q := by linarith only [hq0]
  have ht : 0 < t := by linarith only [ht0]
  obtain ⟨-, -, hzT, -, A0, A1⟩ := Mathri.Atan.kx_pre hq0 hQt hTab hTl hz
  obtain ⟨hHA, hH1⟩ := Mathri.Atan.kx_Hb hq hQt
  obtain ⟨h0, h0d⟩ : ∃ h0, h0 = (q - t) / (1 + q * t) := ⟨_, rfl⟩
  rw [← h0d] at hz hHA hH1
  have zhs : |zh| ≤ 1 / 250 := by
    have := abs_sub_abs_le_abs_sub zh h0
    have : |zh| ≤ 51 / 100 / 2 ^ 7 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
      linarith only [this, hz, hH1]
    exact this.trans (by norm_num)
  have Ap : 0 < arctan q := lt_of_lt_of_le (by positivity) A0
  have zhA : |zh| ≤ arctan q / 120 := by
    have := abs_sub_abs_le_abs_sub zh h0
    have h00 := abs_nonneg h0
    linarith only [this, hz, hHA, A0]
  obtain ⟨hTP, hTPb⟩ := amk_TP zhs eS eT hP hPb
  have zz : zh * zh ≤ 1 / 62500 := by
    rw [← abs_mul_abs_self zh]
    exact (mul_le_mul zhs zhs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have z3 : |zh| * (zh * zh) ≤ arctan q / 2 ^ 22 := by
    have := mul_le_mul zhA zz (mul_self_nonneg _) (by positivity)
    linarith only [this, Ap]
  have z30 : 0 ≤ |zh| * (zh * zh) := mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
  have tiny : (1 : ℝ) / 2 ^ 990 ≤ arctan q / 2 ^ 200 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 9 / 2 ^ 200)
      (div_le_div_of_nonneg_right A0 (by positivity))
  have tiny' : (1 : ℝ) / 2 ^ 1000 ≤ arctan q / 2 ^ 200 := le_trans (by norm_num) tiny
  have one100 : (1 : ℝ) / 2 ^ 100 ≤ arctan q / 2 ^ 91 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 9 / 2 ^ 91)
      (div_le_div_of_nonneg_right A0 (by positivity))
  -- the table
  have At : arctan t ≤ 8 / 5 := by
    have := arctan_lt_pi_div_two t
    linarith only [this, pi_lt_d2]
  have At0 : 0 ≤ arctan t := arctan_nonneg.2 ht.le
  have tab : |th + tl - arctan t| ≤ 8 / 5 / 2 ^ 100 := by linarith only [hTab, At]
  have thb : |th| ≤ 17 / 10 := by
    have h1 := abs_le.1 tab
    have h2 := abs_le.1 hTl
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, At, At0]
  have tlb : |tl| ≤ 2 / 2 ^ 52 := by
    have := le_abs_self th; linarith only [hTl, this, thb]
  -- `R·res`, `r`, `r2`
  obtain ⟨H, hH⟩ : ∃ H, H = (q + d - t) / (1 + (q + d) * t) := ⟨_, rfl⟩
  rw [← hH] at hHz hzz
  have Rr : |R * res| ≤ arctan q * (12 / 10) / 2 ^ 48 := by
    rw [show R * res = (zh + R * res - H) + (H - zh) by ring]
    have := abs_add_le (zh + R * res - H) (H - zh)
    linarith only [this, hzz, hHz, Ap]
  have one51 : (2 : ℝ) / 2 ^ 52 ≤ arctan q / 2 ^ 42 :=
    le_trans (by norm_num : (2 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 9 / 2 ^ 42)
      (div_le_div_of_nonneg_right A0 (by positivity))
  have br : |R * res + tl| ≤ arctan q / 2 ^ 41 := by
    have := abs_add_le (R * res) tl
    linarith only [this, Rr, tlb, one51, Ap]
  have er' : |r - (R * res + tl)| ≤ arctan q / 2 ^ 92 := by
    linarith only [er, br, tiny', Ap]
  have rb : |r| ≤ arctan q / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub r (R * res + tl)
    linarith only [this, er', br, Ap]
  have bTP : |T * P + r| ≤ arctan q / 2 ^ 23 := by
    have := abs_add_le (T * P) r
    linarith only [this, hTPb, z3, tiny, rb, Ap]
  have er2' : |r2 - (T * P + r)| ≤ arctan q / 2 ^ 74 := by
    linarith only [er2, bTP, tiny', Ap]
  have r2b : |r2| ≤ arctan q / 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub r2 (T * P + r)
    linarith only [this, er2', bTP, Ap]
  -- Fast2Sum
  have tz : |th + zh| ≤ 2 := by
    have := abs_add_le th zh
    linarith only [this, thb, zhs]
  have es1 : |es + zh| ≤ 3 / 2 ^ 52 := by
    rw [hes, show th - s + zh = -(s - (th + zh)) by ring, abs_neg]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [es0, tz, this]
  have ee' : |e - (es + zh)| ≤ 1 / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 102 := by norm_num
    linarith only [ee, es1, this]
  have eb : |e| ≤ 4 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub e (es + zh)
    have h2 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [this, ee', es1, h2]
  have one49 : (4 : ℝ) / 2 ^ 52 ≤ arctan q / 2 ^ 40 :=
    le_trans (by norm_num : (4 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 9 / 2 ^ 40)
      (div_le_div_of_nonneg_right A0 (by positivity))
  have br2e : |r2 + e| ≤ arctan q / 2 ^ 21 := by
    have := abs_add_le r2 e
    linarith only [this, r2b, eb, one49, Ap]
  have eL' : |L - (r2 + e)| ≤ arctan q / 2 ^ 72 := by
    linarith only [eL, br2e, tiny', Ap]
  have Lb : |L| ≤ arctan q / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub L (r2 + e)
    linarith only [this, eL', br2e, Ap]
  -- the arctangent
  have dt : -1 < (q + d) * t := by
    have hd' := (abs_le.1 hd).1
    have : 0 ≤ (q + d) * t := mul_nonneg (by linarith only [hd', hq]) ht.le
    linarith only [this]
  have At' : arctan (q + d) = arctan t + arctan H := by
    have := Mathri.Real.arctan_sub_eq dt
    rw [← hH] at this; linarith only [this]
  have Hs : |H| ≤ 1 / 249 := by
    have := abs_sub_abs_le_abs_sub H zh
    have A8 : 11 / 10 * arctan q / 2 ^ 48 ≤ 1 / 2 ^ 40 := by linarith only [A1]
    have : |H| ≤ 1 / 250 + 1 / 2 ^ 40 := by linarith only [this, hHz, A8, zhs]
    exact this.trans (by norm_num)
  have pert : |arctan H - arctan zh - (H - zh)| ≤ |H - zh| / 59000 := by
    have hp : |H * zh| ≤ 1 / 249 * (1 / 250) := am_mul Hs zhs
    have hp' := abs_le.1 hp
    have hD : 0 < 1 + H * zh := by linarith only [hp'.1]
    rw [Mathri.Real.arctan_sub_eq (by linarith only [hp'.1])]
    set w := (H - zh) / (1 + H * zh) with hw
    have wb : |w| ≤ |H - zh| * (101 / 100) := by
      rw [hw, abs_div, abs_of_pos hD, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left (show 100 / 101 ≤ 1 + H * zh by
        linarith only [hp'.1]) (abs_nonneg (H - zh))
      linarith only [this]
    have Hzs : |H - zh| ≤ 1 / 2 ^ 40 := by linarith only [hHz, A1]
    have w1 : |w| ≤ 1 / 2 ^ 39 := by linarith only [wb, Hzs]
    have ser := Mathri.Real.atan_series_err (show |w| < 1 by linarith only [w1]) 1
    rw [show ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * w ^ (2 * i + 1) / (2 * i + 1) = w by simp,
      pow_one] at ser
    have w2 : w ^ 2 ≤ 1 / 2 ^ 78 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) w1 2).trans (by norm_num)
    have s1 : |arctan w - w| ≤ |H - zh| / 2 ^ 60 := by
      refine ser.trans ?_
      rw [div_le_iff₀ (by linarith only [w2])]
      have k := mul_le_mul wb w2 (sq_nonneg _) (by positivity)
      have k2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - w ^ 2 by linarith only [w2])
        (show 0 ≤ |H - zh| / 2 ^ 60 by positivity)
      have := abs_nonneg (H - zh)
      linarith only [k, k2, this]
    have s2 : |w - (H - zh)| ≤ |H - zh| / 59000 * (99 / 100) := by
      have e3 : w - (H - zh) = -(w * (H * zh)) := by
        have : w * (1 + H * zh) = H - zh := by rw [hw, div_mul_cancel₀ _ hD.ne']
        linear_combination this
      rw [e3, abs_neg]
      refine (am_mul wb hp).trans ?_
      have := abs_nonneg (H - zh)
      linarith only [this]
    have := abs_sub_le (arctan w) w (H - zh)
    have h0' := abs_nonneg (H - zh)
    linarith only [this, s1, s2, h0']
  have Ad : arctan q * (1 - 1 / 2 ^ 47) ≤ arctan (q + d) := by
    have hd' := abs_le.1 hd
    have qd : -1 < (q + d) * q := by
      have : 0 ≤ (q + d) * q := mul_nonneg (by linarith only [hd'.1, hq]) hq.le
      linarith only [this]
    have k := Mathri.Real.abs_arctan_sub_le qd
    rw [show q + d - q = d by ring] at k
    have hA := Mathri.Real.div_one_add_sq_le_arctan hq.le
    have q2 : (0 : ℝ) < 1 + q ^ 2 := by positivity
    have qA : q ≤ arctan q * (1 + q ^ 2) := (div_le_iff₀ q2).1 hA
    have D : 0 < 1 + (q + d) * q := by linarith only [qd]
    have k2 : |d| / (1 + (q + d) * q) ≤ arctan q / 2 ^ 47 := by
      rw [div_le_iff₀ D]
      have m : (1 + q ^ 2) / 2 ≤ 1 + (q + d) * q := by
        have := mul_le_mul_of_nonneg_right hd'.1 hq.le
        have q20 : 0 ≤ q * q := mul_self_nonneg q
        linarith only [this, q20]
      have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ arctan q / 2 ^ 47 by positivity)
      linarith only [m', qA, hd, hq]
    have := (abs_le.1 (k.trans k2)).1
    linarith only [this]
  have main : |s + L - arctan (q + d)| ≤ arctan q / 2 ^ 63 * (8 / 10) := by
    have zzH := abs_le.1 hzz
    have p := abs_le.1 pert
    have tab' : |th + tl - arctan t| ≤ 1 / 2 ^ 99 := by
      exact tab.trans (by norm_num)
    have k1 := abs_le.1 eL'
    have k2 := abs_le.1 er2'
    have k3 := abs_le.1 er'
    have k4 := abs_le.1 ee'
    have k5 := abs_le.1 hTP
    have k6 := abs_le.1 tab'
    have Hz' := hHz
    rw [At', abs_le]
    have one99 : (1 : ℝ) / 2 ^ 99 ≤ arctan q / 2 ^ 90 :=
      le_trans (by norm_num : (1 : ℝ) / 2 ^ 99 ≤ 1 / 2 ^ 9 / 2 ^ 90)
        (div_le_div_of_nonneg_right A0 (by positivity))
    constructor <;> linarith only [zzH.1, zzH.2, p.1, p.2, Hz', k1.1, k1.2, k2.1, k2.2, k3.1,
      k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2, hes, z3, tiny, one100, one99, Ap]
  exact ⟨by linarith only [main, Ad, Ap], by linarith only [Lb, Ad, Ap]⟩

end Mathri.Atan
