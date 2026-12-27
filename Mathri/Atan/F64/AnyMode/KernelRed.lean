/-
The real-number part of the error bound of the table branch of the kernel `Mathri.Atan.amK`, the
reduction (`amk_red`): `arctan (q + d) = arctan t + arctan H`, `H = (q + d - t)/(1 + (q + d) t)`,
with `zh` close to `H` and `zh + R·res` much closer. Every operation is within
`|z|/2^52 + 1/2^1000` of its exact value `z`. `Mathri.Atan.amk_tail` sums the parts.
-/
module

public import Mathri.Atan.F64.AnyMode.KernelErr
import Mathri.Atan.F64.CR.XKerR

@[expose] public section

namespace Mathri.Atan

open _root_.Real

set_option exponentiation.threshold 2000

/-- A rounded value `x` of `z`, `|z| ≤ b`: its error. -/
private theorem am_err {x z b : ℝ} (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000) (hz : |z| ≤ b) :
    |x - z| ≤ b / 2 ^ 52 + 1 / 2 ^ 1000 := by
  linarith only [h, hz]

/-- **The reduction.** -/
theorem amk_red {q d t dh c dl R zh r1 r1' res : ℝ} (hq0 : 129 / 32768 ≤ q) (hq1 : q < 255)
    (hQt : |q - t| ≤ q / 2 ^ 7) (ht0 : 1 / 256 < t) (ht1 : t ≤ 256) (hd : |d| ≤ q / 2 ^ 48)
    (edh : |dh - (q * t + 1)| ≤ |q * t + 1| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ec : |c - (q * t + (1 - dh))| ≤ |q * t + (1 - dh)| / 2 ^ 52 + 1 / 2 ^ 1000)
    (edl : |dl - (d * t + c)| ≤ |d * t + c| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eR : |R - 1 / dh| ≤ |1 / dh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ez : |zh - (q - t) * R| ≤ |(q - t) * R| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e1 : |r1 - (-zh * dh + (q - t))| ≤ |-zh * dh + (q - t)| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e1' : |r1' - (r1 + d)| ≤ |r1 + d| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er : |res - (-zh * dl + r1')| ≤ |-zh * dl + r1'| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |zh - (q - t) / (1 + q * t)| ≤ |(q - t) / (1 + q * t)| / 2 ^ 50 + 1 / 2 ^ 200 ∧
      |(q + d - t) / (1 + (q + d) * t) - zh| ≤ 11 / 10 * arctan q / 2 ^ 48 ∧
      |zh + R * res - (q + d - t) / (1 + (q + d) * t)| ≤ arctan q / 2 ^ 92 := by
  have hq : 0 < q := by linarith only [hq0]
  have ht : 0 < t := by linarith only [ht0]
  obtain ⟨n, hn⟩ : ∃ n, n = q - t := ⟨_, rfl⟩
  rw [← hn] at ez e1 hQt ⊢
  obtain ⟨D0, hD0⟩ : ∃ D0, D0 = q * t + 1 := ⟨_, rfl⟩
  rw [← hD0] at edh
  rw [show q * t + (1 - dh) = D0 - dh by rw [hD0]; ring] at ec
  rw [show 1 + q * t = D0 by rw [hD0]; ring,
    show 1 + (q + d) * t = D0 + d * t by rw [hD0]; ring, show q + d - t = n + d by rw [hn]; ring]
  have hqt : 0 < q * t := mul_pos hq ht
  have D01 : 1 ≤ D0 := by linarith only [hqt, hD0]
  have D0p : 0 < D0 := by linarith only [D01]
  have D0m : D0 ≤ 2 ^ 17 := by
    have := mul_le_mul (le_of_lt hq1) ht1 ht.le (by norm_num)
    linarith only [this, hD0]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ D0 / 2 ^ 900 :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900) (by gcongr)
  -- the arctangent at `q`
  have hA := Mathri.Real.div_one_add_sq_le_arctan hq.le
  have q2 : (0 : ℝ) < 1 + q ^ 2 := by positivity
  have qA : q ≤ arctan q * (1 + q ^ 2) := (div_le_iff₀ q2).1 hA
  have A0 : 1 / 2 ^ 9 ≤ arctan q := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ q2]
    have k : q ^ 2 ≤ 255 * q := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hq1.le hq.le
    linarith only [k, hq0]
  have Ap : 0 < arctan q := lt_of_lt_of_le (by positivity) A0
  obtain ⟨t1, t2⟩ := abs_le.1 hQt
  rw [hn] at t1 t2
  have tq : 127 / 128 * q ≤ t := by linarith only [t2]
  have D0q : 127 / 128 * (1 + q ^ 2) ≤ D0 := by
    have := mul_le_mul_of_nonneg_left tq hq.le
    rw [hD0]; linarith only [this]
  have qD : q / D0 ≤ 128 / 127 * arctan q := by
    rw [div_le_iff₀ D0p]
    have := mul_le_mul_of_nonneg_left D0q Ap.le
    linarith only [this, qA]
  -- `h0 = n/D0`
  set h0 := n / D0 with h0d
  have nh : n = h0 * D0 := by rw [h0d, div_mul_cancel₀ _ D0p.ne']
  have h0A : |h0| ≤ arctan q / 127 := by
    rw [h0d, abs_div, abs_of_pos D0p, div_le_iff₀ D0p]
    have k := (div_le_iff₀ D0p).1 qD
    linarith only [k, hQt]
  have h0s : |h0| ≤ 1 / 250 := by
    have k := (Mathri.Atan.kx_Hb hq (show |q - t| ≤ q / 2 ^ 7 by rw [← hn]; exact hQt)).2
    rw [← hn, show 1 + q * t = D0 by rw [hD0]; ring, ← h0d] at k
    exact k.trans (by norm_num)
  -- `dh`, `dl`
  have hd' := abs_le.1 hd
  have dt : |d * t| ≤ D0 / 2 ^ 48 := by
    have := am_mul hd (abs_of_pos ht).le
    refine this.trans ?_
    rw [div_mul_eq_mul_div]; gcongr; linarith only [hD0]
  have D0a : |D0| = D0 := abs_of_pos D0p
  have edh' : |dh - D0| ≤ D0 / 2 ^ 52 + 1 / 2 ^ 1000 := am_err edh D0a.le
  have ddh : |D0 - dh| ≤ D0 / 2 ^ 51 := by
    rw [abs_sub_comm]; linarith only [edh', tiny, D0p]
  have dhl : D0 * (1 - 1 / 2 ^ 51) ≤ dh := by
    have := (abs_le.1 ddh).2; linarith only [this]
  have dhu : dh ≤ D0 * (1 + 1 / 2 ^ 51) := by
    have := (abs_le.1 ddh).1; linarith only [this]
  have dhp : 0 < dh := lt_of_lt_of_le (by linarith only [D0p]) dhl
  have dh1 : 1 / 2 ≤ dh := by linarith only [dhl, D01]
  have ec' : |c - (D0 - dh)| ≤ D0 / 2 ^ 102 := by
    have := am_err ec ddh
    have tc : (1 : ℝ) / 2 ^ 1000 ≤ D0 / 2 ^ 104 := le_trans (by norm_num :
      (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 104) (by gcongr)
    linarith only [this, tc, D0p]
  have cb : |c| ≤ D0 / 2 ^ 48 := by
    have := abs_sub_abs_le_abs_sub c (D0 - dh)
    linarith only [this, ec', ddh, D0p]
  have bdc : |d * t + c| ≤ D0 / 2 ^ 47 := by
    have := abs_add_le (d * t) c
    linarith only [this, dt, cb]
  have edl' : |dl - (d * t + c)| ≤ D0 / 2 ^ 99 + 1 / 2 ^ 1000 := by
    have := am_err edl bdc
    linarith only [this]
  have dlD : |dh + dl - (D0 + d * t)| ≤ D0 / 2 ^ 97 := by
    rw [show dh + dl - (D0 + d * t) = (c - (D0 - dh)) + (dl - (d * t + c)) by ring]
    have := abs_add_le (c - (D0 - dh)) (dl - (d * t + c))
    linarith only [this, ec', edl', tiny, D0p]
  have dlb : |dl| ≤ D0 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub dl (d * t + c)
    linarith only [this, edl', bdc, tiny, D0p]
  -- `R`
  have Rdh : |R * dh - 1| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 980 := by
    have a1 : |1 / dh| = 1 / dh := abs_of_pos (by positivity)
    rw [a1] at eR
    have e : R * dh - 1 = (R - 1 / dh) * dh := by field_simp
    rw [e, abs_mul, abs_of_pos dhp]
    have := mul_le_mul_of_nonneg_right eR dhp.le
    refine this.trans ?_
    have e2 : (1 / dh / 2 ^ 52 + 1 / 2 ^ 1000) * dh = 1 / 2 ^ 52 + dh / 2 ^ 1000 := by
      field_simp
    have dh20 : dh ≤ 2 ^ 20 := by linarith only [dhu, D0m]
    have : dh / 2 ^ 1000 ≤ 1 / 2 ^ 980 := by
      refine le_trans (div_le_div_of_nonneg_right dh20 (by positivity)) (by norm_num)
    linarith only [e2, this]
  have RD0 : |R * D0 - 1| ≤ 101 / 100 / 2 ^ 51 := by
    obtain ⟨r1, r2⟩ := abs_le.1 Rdh
    obtain ⟨s1, s2⟩ := abs_le.1 ddh
    have e : (R * D0 - 1) * dh = (R * dh - 1) * D0 + (D0 - dh) := by ring
    have k : |(R * D0 - 1) * dh| ≤ D0 * (1 / 2 ^ 51 + 1 / 2 ^ 890) := by
      rw [e]
      have t := abs_add_le ((R * dh - 1) * D0) (D0 - dh)
      have t2 := am_mul Rdh D0a.le
      have s := abs_sub_comm D0 dh
      linarith only [t, t2, s, edh', tiny, D0p]
    rw [abs_mul, abs_of_pos dhp] at k
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) dhp
    have := mul_le_mul_of_nonneg_left dhl (show (0 : ℝ) ≤ 101 / 100 / 2 ^ 51 by positivity)
    linarith only [this, k, ‹101 / 100 / 2 ^ 51 * dh < |R * D0 - 1| * dh›, D0p]
  have Rb : |R| ≤ 101 / 100 / D0 := by
    rw [le_div_iff₀ D0p, ← D0a, ← abs_mul]
    have := abs_sub_abs_le_abs_sub (R * D0) 1
    rw [abs_one] at this
    linarith only [this, RD0]
  -- `zh`
  have nR : |n * R - h0| ≤ |h0| * (101 / 100 / 2 ^ 51) := by
    rw [show n * R - h0 = h0 * (R * D0 - 1) by rw [nh]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left RD0 (abs_nonneg _)
  have bnR : |(q - t) * R| ≤ |h0| * (1 + 1 / 2 ^ 50) := by
    rw [← hn]
    have := abs_sub_abs_le_abs_sub (n * R) h0
    have h00 := abs_nonneg h0
    linarith only [this, nR, h00]
  rw [← hn] at bnR
  have ez' : |zh - h0| ≤ |h0| / 2 ^ 50 + 1 / 2 ^ 999 := by
    have := am_err ez bnR
    have t := abs_sub_le zh (n * R) h0
    have h00 := abs_nonneg h0
    linarith only [this, t, nR, h00]
  have zhb : |zh| ≤ arctan q / 126 := by
    have := abs_sub_abs_le_abs_sub zh h0
    linarith only [this, ez', h0A, A0]
  -- `H` against `h0`
  have Dp : 0 < D0 + d * t := by
    have := (abs_le.1 dt).1; linarith only [this, D0p]
  have Hh0 : |(n + d) / (D0 + d * t) - h0| ≤ 101 / 100 * arctan q / 2 ^ 48 := by
    have e : (n + d) / (D0 + d * t) - h0 = d * (1 + t ^ 2) / ((D0 + d * t) * D0) := by
      rw [h0d, div_sub_div _ _ Dp.ne' D0p.ne',
        show (n + d) * D0 - (D0 + d * t) * n = d * (1 + t ^ 2) by rw [hD0, hn]; ring]
    have t2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [e, abs_div, abs_mul, abs_of_pos t2, abs_of_pos (mul_pos Dp D0p),
      div_le_iff₀ (mul_pos Dp D0p)]
    -- `(1 + t²)(1 + q²) = D0² + n²`
    have id1 : (1 + t ^ 2) * (1 + q ^ 2) = D0 ^ 2 + n ^ 2 := by rw [hD0, hn]; ring
    have n2 : n ^ 2 ≤ D0 ^ 2 / 1000 := by
      have k : |n| ≤ D0 / 250 := by
        rw [nh, abs_mul, D0a]
        have := mul_le_mul_of_nonneg_right h0s D0p.le
        linarith only [this]
      have := pow_le_pow_left₀ (abs_nonneg _) k 2
      rw [sq_abs] at this
      have d2 : 0 ≤ D0 ^ 2 := sq_nonneg _
      linarith only [this, d2]
    have k1 : q * (1 + t ^ 2) ≤ arctan q * (D0 ^ 2 * (1001 / 1000)) := by
      have := mul_le_mul_of_nonneg_right qA t2.le
      have i : arctan q * (1 + q ^ 2) * (1 + t ^ 2) = arctan q * (D0 ^ 2 + n ^ 2) := by
        rw [← id1]; ring
      have m := mul_le_mul_of_nonneg_left n2 Ap.le
      linarith only [this, i, m]
    have k2 : D0 * (1 - 1 / 2 ^ 48) ≤ D0 + d * t := by
      have := (abs_le.1 dt).1; linarith only [this]
    have k3 := mul_le_mul_of_nonneg_right hd t2.le
    have k4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k2 D0p.le)
      (show 0 ≤ 101 / 100 * arctan q / 2 ^ 48 by positivity)
    have k5 : 0 ≤ arctan q * D0 ^ 2 := mul_nonneg Ap.le (sq_nonneg _)
    linarith only [k1, k3, k4, k5]
  have Hz : |(n + d) / (D0 + d * t) - zh| ≤ 11 / 10 * arctan q / 2 ^ 48 := by
    have t1 := abs_sub_le ((n + d) / (D0 + d * t)) h0 zh
    rw [abs_sub_comm h0 zh] at t1
    linarith only [t1, Hh0, ez', h0A, A0]
  refine ⟨?_, Hz, ?_⟩
  · have : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [ez', this]
  -- the residual
  have na : |n| = |h0| * D0 := by rw [nh, abs_mul, D0a]
  have zdh : |-zh * dh + n| ≤ |n| / 2 ^ 49 + D0 / 2 ^ 900 := by
    have e : -zh * dh + n = -((zh - n * R) * dh + n * (R * dh - 1)) := by ring
    have bz : |zh - n * R| ≤ |h0| / 2 ^ 51 + 1 / 2 ^ 1000 := by
      refine le_trans (am_err ez bnR) ?_
      have h00 := abs_nonneg h0
      linarith only [h00]
    have k1 := am_mul bz (abs_of_pos dhp).le
    have k2 := am_mul (le_refl |n|) Rdh
    have k3 : (|h0| / 2 ^ 51 + 1 / 2 ^ 1000) * dh ≤ |n| / 2 ^ 50 + D0 / 2 ^ 900 := by
      have h00 := abs_nonneg h0
      have := mul_le_mul_of_nonneg_left dhu
        (show 0 ≤ |h0| / 2 ^ 51 + 1 / 2 ^ 1000 by positivity)
      have d1 : D0 / 2 ^ 999 ≤ D0 / 2 ^ 900 := by gcongr <;> norm_num
      have m : 0 ≤ |h0| * D0 := mul_nonneg h00 D0p.le
      linarith only [this, d1, m, na, D0p]
    rw [e, abs_neg]
    have t := abs_add_le ((zh - n * R) * dh) (n * (R * dh - 1))
    have n0 := abs_nonneg n
    linarith only [t, k1, k2, k3, n0]
  have n0 := abs_nonneg n
  have r1b : |r1 - (-zh * dh + n)| ≤ |n| / 2 ^ 101 + D0 / 2 ^ 899 := by
    have := am_err e1 zdh
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [this, d1, tiny, n0]
  have br1 : |r1 + d| ≤ |n| / 2 ^ 48 + |d| + D0 / 2 ^ 890 := by
    have t := abs_add_le r1 d
    have t2 := abs_sub_abs_le_abs_sub r1 (-zh * dh + n)
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [t, t2, r1b, zdh, n0, d1]
  have r1b' : |r1' - (r1 + d)| ≤ |n| / 2 ^ 100 + |d| / 2 ^ 52 + D0 / 2 ^ 899 := by
    have := am_err e1' br1
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [this, d1, tiny]
  have zdl : |-zh * dl| ≤ |n| / 2 ^ 45 + D0 / 2 ^ 900 := by
    have bz : |zh| ≤ |h0| * 2 + 1 / 2 ^ 999 := by
      have := abs_sub_abs_le_abs_sub zh h0
      have h00 := abs_nonneg h0
      linarith only [this, ez', h00]
    have := am_mul (show |-zh| ≤ |h0| * 2 + 1 / 2 ^ 999 by rwa [abs_neg]) dlb
    refine this.trans ?_
    have d1 : D0 / 2 ^ 1047 ≤ D0 / 2 ^ 900 := by gcongr <;> norm_num
    linarith only [d1, na]
  have zdl' : |-zh * dl + r1'| ≤ |n| / 2 ^ 44 + 2 * |d| + D0 / 2 ^ 880 := by
    have t := abs_add_le (-zh * dl) r1'
    have t2 := abs_sub_abs_le_abs_sub r1' (r1 + d)
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    have d0 := abs_nonneg d
    linarith only [t, t2, zdl, r1b', br1, n0, d0, d1]
  have rb : |res - (-zh * dl + r1')| ≤ |n| / 2 ^ 96 + |d| / 2 ^ 51 + D0 / 2 ^ 899 := by
    have := am_err er zdl'
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [this, d1, tiny]
  obtain ⟨e, he⟩ : ∃ e, e = res - (n + d - zh * (dh + dl)) := ⟨_, rfl⟩
  have eb : |e| ≤ |n| / 2 ^ 94 + |d| / 2 ^ 49 + D0 / 2 ^ 870 := by
    have e2 : e = (res - (-zh * dl + r1')) + (r1' - (r1 + d)) + (r1 - (-zh * dh + n)) := by
      rw [he]; ring
    rw [e2]
    have t1 := abs_add_le (res - (-zh * dl + r1') + (r1' - (r1 + d))) (r1 - (-zh * dh + n))
    have t2 := abs_add_le (res - (-zh * dl + r1')) (r1' - (r1 + d))
    have d0 := abs_nonneg d
    have d1 : (0 : ℝ) ≤ D0 / 2 ^ 900 := by positivity
    linarith only [t1, t2, rb, r1b', r1b, n0, d0, d1]
  -- the sum `zh + R·res`
  obtain ⟨H, hH⟩ : ∃ H, H = (n + d) / (D0 + d * t) := ⟨_, rfl⟩
  rw [← hH] at Hz ⊢
  have HD : H * (D0 + d * t) = n + d := by rw [hH, div_mul_cancel₀ _ Dp.ne']
  have key : zh + R * res - H = (R * (D0 + d * t) - 1) * (H - zh) +
      R * zh * ((D0 + d * t) - (dh + dl)) + R * e := by
    have : res = n + d - zh * (dh + dl) + e := by rw [he]; ring
    rw [this, ← HD]; ring
  have RD : |R * (D0 + d * t) - 1| ≤ 1 / 2 ^ 47 := by
    rw [show R * (D0 + d * t) - 1 = (R * D0 - 1) + R * (d * t) by ring]
    have t1 := abs_add_le (R * D0 - 1) (R * (d * t))
    have t2 := am_mul Rb dt
    have e3 : 101 / 100 / D0 * (D0 / 2 ^ 48) = 101 / 100 / 2 ^ 48 := by field_simp
    linarith only [t1, t2, e3, RD0]
  have m1 := am_mul RD Hz
  have m2 : |R * zh * ((D0 + d * t) - (dh + dl))| ≤ arctan q / 2 ^ 102 := by
    have t1 := am_mul (am_mul Rb zhb) (show |(D0 + d * t) - (dh + dl)| ≤ D0 / 2 ^ 97 by
      rwa [abs_sub_comm])
    have e3 : 101 / 100 / D0 * (arctan q / 126) * (D0 / 2 ^ 97) =
        101 / 100 / 126 * arctan q / 2 ^ 97 := by field_simp
    linarith only [t1, e3, Ap]
  have m3 : |R * e| ≤ arctan q / 2 ^ 94 * (3 / 2) := by
    have t1 := am_mul Rb eb
    have e3 : 101 / 100 / D0 * (|n| / 2 ^ 94 + |d| / 2 ^ 49 + D0 / 2 ^ 870) =
        101 / 100 * (|h0| / 2 ^ 94 + |d| / D0 / 2 ^ 49 + 1 / 2 ^ 870) := by
      rw [na]; field_simp
    have dD : |d| / D0 ≤ q / D0 / 2 ^ 48 := by
      rw [div_right_comm q]; exact div_le_div_of_nonneg_right hd D0p.le
    linarith only [t1, e3, dD, qD, h0A, A0]
  rw [key]
  have t1 := abs_add_le ((R * (D0 + d * t) - 1) * (H - zh) +
    R * zh * ((D0 + d * t) - (dh + dl))) (R * e)
  have t2 := abs_add_le ((R * (D0 + d * t) - 1) * (H - zh))
    (R * zh * ((D0 + d * t) - (dh + dl)))
  linarith only [t1, t2, m1, m2, m3, Ap]

end Mathri.Atan
