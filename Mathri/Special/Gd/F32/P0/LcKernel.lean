/-
The kernel of `logcoshf` (`Mathri.Special.Gd.lcK`): within `2^-25` relatively of `log(cosh a)`,
`a = |x|`, for every finite `x ≠ 0` (`lcK_spec`).
-/
module

public import Mathri.Special.Gd.F32.P0.Fn
import all Mathri.Special.Gd.F32.P0.Kernel
import Mathri.Sinh.F32.AnyMode.Kernel
import Mathri.Asinh.F32.AnyMode.Lp
import Mathri.Asinh.F32.Kernel
import Mathri.Log2.F64.Inst
import Mathri.Log1p.Real
import Mathri.Atan.F32.AnyMode.Core
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan.F32.Arc
import Mathri.Atan.F64.PnAtanKer
import Mathri.Atan.F64.SpecReal
import Mathri.Real.Atan
import Mathri.Real.Sinh
import Mathri.F64.ModeDiv
import Mathri.F64.Sign
import Mathri.F32.Cmp
import Mathri.F32.Dual
import Mathri.F32.Sign
import Mathri.Special.Ndtr.F64.Square
import Mathri.Exp.F32.Inst

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## `logcosh` -/

/-- `log(1 + u)` under a relative change of `u`. -/
private theorem log1p_rel {u v δ : ℝ} (hu : 0 < u) (hδ : δ ≤ 1 / 4) (h : |v - u| ≤ δ * u) :
    |Real.log (1 + v) - Real.log (1 + u)| ≤ 2 * δ * Real.log (1 + u) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hu
    linarith only [this, h1, h2]
  have hδu : δ * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right hδ hu.le
  have hv : 3 / 4 * u ≤ v := by linarith only [h1, hδu]
  have pu : 0 < 1 + u := by linarith only [hu]
  have pv : 0 < 1 + v := by linarith only [hu, hv]
  have hL : u / (1 + u) ≤ Real.log (1 + u) := by
    have := Real.one_sub_inv_le_log_of_pos pu
    rwa [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp; ring] at this
  have hd0 : 0 ≤ δ * (u / (1 + u)) := by positivity
  have key : δ * (u / (1 + u)) ≤ δ * Real.log (1 + u) := mul_le_mul_of_nonneg_left hL hδ0
  have e : Real.log (1 + v) - Real.log (1 + u) = Real.log ((1 + v) / (1 + u)) :=
    (Real.log_div pv.ne' pu.ne').symm
  have up := Real.log_le_sub_one_of_pos (show 0 < (1 + v) / (1 + u) by positivity)
  have lo := Real.one_sub_inv_le_log_of_pos (show 0 < (1 + v) / (1 + u) by positivity)
  rw [e, abs_le]
  constructor
  · have h3 : -(2 * (δ * (u / (1 + u)))) ≤ 1 - ((1 + v) / (1 + u))⁻¹ := by
      rw [inv_div, show 1 - (1 + u) / (1 + v) = (v - u) / (1 + v) by field_simp; ring,
        le_div_iff₀ pv,
        show -(2 * (δ * (u / (1 + u)))) * (1 + v) = -(δ * u) * (2 * (1 + v) / (1 + u)) by
          field_simp]
      have h4 : 1 ≤ 2 * (1 + v) / (1 + u) := by
        rw [le_div_iff₀ pu]; linarith only [hv, hu]
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hδ0 hu.le)
      linarith only [h5, h1]
    linarith only [h3, lo, key]
  · have h3 : (1 + v) / (1 + u) - 1 ≤ δ * (u / (1 + u)) := by
      rw [show (1 + v) / (1 + u) - 1 = (v - u) / (1 + u) by field_simp; ring,
        show δ * (u / (1 + u)) = δ * u / (1 + u) by ring]
      exact div_le_div_of_nonneg_right h2 pu.le
    linarith only [h3, up, key, hd0]

/-- `s·s` against `sinh² a`. -/
private theorem sq_rel {σ s w : ℝ} (hσ : 1 / 2 ^ 149 ≤ σ) (hs : |s - σ| ≤ 1 / 2 ^ 41 * σ)
    (hw : |w - s * s| ≤ 1 / 2 ^ 51 * |s * s|) : |w - σ ^ 2| ≤ 1 / 2 ^ 38 * σ ^ 2 := by
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hs0 : 0 ≤ s := by norm_num at s1; linarith only [s1, hσ0]
  have hd : |s * s - σ ^ 2| ≤ 1 / 2 ^ 41 * σ * (3 * σ) := by
    rw [show s * s - σ ^ 2 = (s - σ) * (s + σ) by ring, abs_mul]
    refine mul_le_mul hs ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith only [hs0, hσ0])]
    norm_num at s2; linarith only [s2, hσ0]
  rw [abs_of_nonneg (mul_self_nonneg s)] at hw
  have h2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  rw [show 1 / 2 ^ 41 * σ * (3 * σ) = 3 / 2 ^ 41 * σ ^ 2 by ring] at hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  norm_num at d1 d2 w1 w2 ⊢
  exact abs_le.2 ⟨by linarith only [d1, d2, w1, w2, h2], by linarith only [d1, d2, w1, w2, h2]⟩

/-- `log(cosh a) = log(1 + sinh² a)/2`. -/
private theorem logcosh_eq (a : ℝ) : Real.log (Real.cosh a) = Real.log (1 + Real.sinh a ^ 2) / 2 := by
  rw [show 1 + Real.sinh a ^ 2 = Real.cosh a ^ 2 by rw [Real.cosh_sq]; ring, Real.log_pow]
  push_cast; ring

/-- The steps for `u ≥ 2^-13`. -/
private theorem lc_main {U w l y L : ℝ} (hU : 0 < U) (hw : |w - U| ≤ 1 / 2 ^ 38 * U)
    (hw0 : 1 / 2 ^ 13 ≤ w) (hl : |l - Real.log (1 + w)| ≤ Real.log (1 + w) / 2 ^ 30)
    (hy : |y - l * (1 / 2)| ≤ 1 / 2 ^ 51 * |l * (1 / 2)|) (hL : L = Real.log (1 + U) / 2) :
    |y - L| ≤ 1 / 2 ^ 25 * L := by
  have h := log1p_rel hU (by norm_num : (1 : ℝ) / 2 ^ 38 ≤ 1 / 4) hw
  have hU0 : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU])
  have hW0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith only [hw0, show (0:ℝ) < 1 / 2 ^ 13 by positivity])
  have hl0 : 0 ≤ l := by
    have := (abs_le.1 hl).1; norm_num at this; linarith only [this, hW0]
  rw [abs_of_nonneg (show 0 ≤ l * (1 / 2) by linarith only [hl0])] at hy
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  rw [hL]
  norm_num at h1 h2 l1 l2 y1 y2 ⊢
  exact abs_le.2 ⟨by linarith only [h1, h2, l1, l2, y1, y2, hU0],
    by linarith only [h1, h2, l1, l2, y1, y2, hU0]⟩

/-- The steps for `u < 2^-13`. -/
private theorem lc_small {U w q r y L : ℝ} (hU : 0 < U) (hw : |w - U| ≤ 1 / 2 ^ 38 * U)
    (hw0 : 0 < w) (hw1 : w ≤ 1 / 2 ^ 13) (hq : |q - w * (1 / 4)| ≤ 1 / 2 ^ 51 * |w * (1 / 4)|)
    (hr : |r - (1 / 2 - q)| ≤ 1 / 2 ^ 51 * |1 / 2 - q|)
    (hy : |y - w * r| ≤ 1 / 2 ^ 51 * |w * r|) (hL : L = Real.log (1 + U) / 2) :
    |y - L| ≤ 1 / 2 ^ 25 * L := by
  have h := log1p_rel hU (by norm_num : (1 : ℝ) / 2 ^ 38 ≤ 1 / 4) hw
  have hs := Mathri.Log1p.log1p_ser (x := w) (by
    rw [abs_of_pos hw0]; exact hw1.trans (by norm_num))
  rw [abs_of_pos hw0] at hs
  have hU0 : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU])
  rw [abs_of_pos (show 0 < w * (1 / 4) by positivity)] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hq1 : |1 / 2 - q| ≤ 1 := by
    norm_num at q1 q2 hw1 ⊢
    exact abs_le.2 ⟨by linarith only [q2, hw1, hw0], by linarith only [q1, hw1, hw0]⟩
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))
  -- `r` against `1/2 - w/4`
  have hr2 : |r - (1 / 2 - w / 4)| ≤ 1 / 2 ^ 50 := by
    obtain ⟨r1, r2⟩ := abs_le.1 hr'
    norm_num at q1 q2 r1 r2 hw1 ⊢
    exact abs_le.2 ⟨by linarith only [q1, q2, r1, r2, hw1, hw0], by linarith only [q1, q2, r1, r2, hw1, hw0]⟩
  have hwr : |w * r - (w / 2 - w ^ 2 / 4)| ≤ w * (1 / 2 ^ 50) := by
    rw [show w * r - (w / 2 - w ^ 2 / 4) = w * (r - (1 / 2 - w / 4)) by ring, abs_mul,
      abs_of_pos hw0]
    exact mul_le_mul_of_nonneg_left hr2 hw0.le
  have hw2 : w ^ 2 ≤ w * (1 / 2 ^ 13) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hw1 hw0.le
  have hw20 : 0 ≤ w ^ 2 := sq_nonneg w
  have hw3 : w ^ 3 ≤ w * (1 / 2 ^ 26) := by
    rw [show w ^ 3 = w * w ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    exact (pow_le_pow_left₀ hw0.le hw1 2).trans (by norm_num)
  have hw30 : 0 ≤ w ^ 3 := by positivity
  have hw4 : w ^ 4 ≤ w * (1 / 2 ^ 39) := by
    rw [show w ^ 4 = w * w ^ 3 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    exact (pow_le_pow_left₀ hw0.le hw1 3).trans (by norm_num)
  obtain ⟨m1, m2⟩ := abs_le.1 hwr
  have hwrb : |w * r| ≤ w := by
    norm_num at m1 m2 hw2
    exact abs_le.2 ⟨by linarith only [m1, hw2, hw0], by linarith only [m2, hw20, hw0]⟩
  obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans (mul_le_mul_of_nonneg_left hwrb (by positivity)))
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rw [hL]
  norm_num at h1 h2 s1 s2 y1 y2 m1 m2 hw2 hw3 hw4 ⊢
  exact abs_le.2 ⟨by linarith only [h1, h2, s1, s2, y1, y2, m1, m2, hw2, hw3, hw4, hw20, hw30, hw0, hU0],
    by linarith only [h1, h2, s1, s2, y1, y2, m1, m2, hw2, hw3, hw4, hw20, hw30, hw0, hU0]⟩

/-- `a ≥ 32`: `log(cosh a)` is `a - log 2` within `2^-24`. -/
private theorem lc_big {a : ℝ} (h : 32 ≤ a) :
    a - Real.log 2 ≤ Real.log (Real.cosh a) ∧
      Real.log (Real.cosh a) ≤ a - Real.log 2 + 1 / 2 ^ 24 := by
  have pa := Real.exp_pos a
  have pn := Real.exp_pos (-a)
  have hc : Real.cosh a = Real.exp a / 2 * (1 + Real.exp (-a) * Real.exp (-a)) := by
    have : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq, mul_add, mul_one,
      show Real.exp a / 2 * (Real.exp (-a) * Real.exp (-a)) =
        Real.exp a * Real.exp (-a) * Real.exp (-a) / 2 by ring, this]
    ring
  have h1 : Real.exp (-a) ≤ 1 / 2 ^ 12 := by
    have h2 := Real.add_one_le_exp (a / 4)
    have h3 : (9 : ℝ) ^ 4 ≤ Real.exp (a / 4) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h2, h]) 4
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (a / 4) = a by push_cast; ring] at h3
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) h3)
  have h2 : Real.exp (-a) * Real.exp (-a) ≤ 1 / 2 ^ 12 * (1 / 2 ^ 12) :=
    mul_le_mul h1 h1 pn.le (by positivity)
  have p2 : 0 < Real.exp (-a) * Real.exp (-a) := by positivity
  have hl : Real.log (Real.cosh a) =
      a - Real.log 2 + Real.log (1 + Real.exp (-a) * Real.exp (-a)) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_exp]
  have l1 := Real.log_nonneg (show 1 ≤ 1 + Real.exp (-a) * Real.exp (-a) by linarith only [p2])
  have l2 := Real.log_le_sub_one_of_pos
    (show 0 < 1 + Real.exp (-a) * Real.exp (-a) by linarith only [p2])
  norm_num at h2
  rw [hl]
  norm_num at l2 ⊢
  exact ⟨l1, by linarith only [l2, h2]⟩

/-- **The kernel of `logcoshf`.** -/
theorem lcKM_spec (fm : Bool) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (lcKM fm m (wordOf x &&& 0x7fffffff#32)) ∧
      |val (lcKM fm m (wordOf x &&& 0x7fffffff#32)) - Real.log (Real.cosh |F32.val x|)| ≤
        1 / 2 ^ 25 * Real.log (Real.cosh |F32.val x|) := by
  have ha0 := abs_pos.2 h0
  have hhu : ∀ {z : ℝ}, 1 / 2 ^ 900 ≤ z → 1 / 2 ^ 900 ≤ |z| := fun h => h.trans (le_abs_self _)
  unfold lcKM
  rw [F32.ax_toNat, show (0x42000000#32).toNat = 0x42000000 from rfl,
    show (0x3f20000000000000#64).toNat = 0x3f20000000000000 from rfl]
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000
  · rw [ite_eq_left h2]
    have hlt := lt32 hx h2
    obtain ⟨sf, se⟩ := shKM_spec fm m hx h0 hlt
    have hσ : 1 / 2 ^ 149 ≤ Real.sinh (|F32.val x|) :=
      (abs_ge hx h0).trans (Real.self_le_sinh_iff.2 ha0.le)
    have hσ0 : 0 < Real.sinh (|F32.val x|) := lt_of_lt_of_le (by positivity) hσ
    have hσ1 := sinh_le hlt
    have hL := logcosh_eq |F32.val x|
    set σ := Real.sinh (|F32.val x|)
    set s := shKM fm m (wordOf x &&& 0x7fffffff#32)
    obtain ⟨s1, s2⟩ := abs_le.1 se
    have hslo : 1 / 2 ^ 150 ≤ val s := by norm_num at s1 hσ ⊢; linarith only [s1, hσ]
    have hshi : val s ≤ 2 ^ 64 := by norm_num at s2 hσ1 ⊢; linarith only [s2, hσ1]
    have hs0 : 0 < val s := lt_of_lt_of_le (by positivity) hslo
    have hss : 1 / 2 ^ 300 ≤ val s * val s :=
      le_trans (by norm_num) (mul_le_mul hslo hslo (by positivity) hs0.le)
    have hss1 : val s * val s ≤ 2 ^ 128 :=
      (mul_le_mul hshi hshi hs0.le (by positivity)).trans (by norm_num)
    obtain ⟨wf, we⟩ := mulM_err m sf sf (by
      rw [abs_of_pos (mul_pos hs0 hs0)]; exact hss1.trans (by norm_num))
    replace we := err_num we (hhu (le_trans (by norm_num) hss))
    change Fin64 (mul64M m s s) at wf
    change |val (mul64M m s s) - _| ≤ _ at we
    set w := mul64M m s s
    have hr := sq_rel hσ se we
    rw [abs_of_pos (mul_pos hs0 hs0)] at we
    obtain ⟨w1, w2⟩ := abs_le.1 we
    have hwlo : 1 / 2 ^ 301 ≤ val w := by norm_num at w1 hss ⊢; linarith only [w1, hss]
    have hwhi : val w ≤ 2 ^ 130 := by norm_num at w2 hss1 ⊢; linarith only [w2, hss1, hss]
    have hw0 : 0 < val w := lt_of_lt_of_le (by positivity) hwlo
    have hU : 0 < σ ^ 2 := by positivity
    obtain ⟨e1, e2⟩ := pos_word wf hw0
    have hwa : wordAbs 0x3f20000000000000 = 1 / 2 ^ 13 := by unfold wordAbs; norm_num
    obtain ⟨hf, hv⟩ := half_spec
    rw [e2]
    by_cases h3 : ExecFloat.Binary.toNatBits w < 0x3f20000000000000
    · rw [ite_eq_left h3]
      have hw1 := (Mathri.Special.Ndtr.mag_lt wf hw0.le (by norm_num) hwa (by rw [e1]; exact h3)).le
      obtain ⟨qf, qv⟩ := quart_spec
      obtain ⟨f1, d1⟩ := mulM_err m wf qf (by
        rw [qv, abs_of_pos (by positivity)]; norm_num at hw1 ⊢; linarith only [hw1])
      rw [qv] at d1
      replace d1 := err_num d1 (hhu (by norm_num at hwlo ⊢; linarith only [hwlo]))
      change |val (mul64M m w (f64w wQuart)) - _| ≤ _ at d1
      change Fin64 (mul64M m w (f64w wQuart)) at f1
      set q := mul64M m w (f64w wQuart)
      have d1' := d1
      rw [abs_of_pos (show 0 < val w * (1 / 4) by positivity)] at d1'
      obtain ⟨q1, q2⟩ := abs_le.1 d1'
      have hq0 : 0 ≤ val q := by norm_num at q1; linarith only [q1, hw0]
      have hq1 : val q ≤ 1 / 4 := by norm_num at q2 hw1; linarith only [q2, hw1, hw0]
      obtain ⟨f2, d2⟩ := subM_err m hf f1 (by
        rw [hv, abs_of_nonneg (by linarith only [hq1])]
        exact le_trans (by linarith only [hq0] : _ ≤ (1 : ℝ)) (by norm_num))
      rw [hv] at d2
      replace d2 := err_num d2 (hhu (le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 4)
        (by linarith only [hq1])))
      change |val (sub64M m (f64w wHalf) q) - _| ≤ _ at d2
      change Fin64 (sub64M m (f64w wHalf) q) at f2
      set r := sub64M m (f64w wHalf) q
      have d2' := d2
      rw [abs_of_pos (show 0 < 1 / 2 - val q by linarith only [hq1])] at d2'
      obtain ⟨r1, r2⟩ := abs_le.1 d2'
      have hr0 : 1 / 8 ≤ val r := by norm_num at r1; linarith only [r1, hq1, hq0]
      have hr1 : val r ≤ 1 := by norm_num at r2; linarith only [r2, hq1, hq0]
      have hwr : 1 / 2 ^ 301 * (1 / 8) ≤ val w * val r :=
        mul_le_mul hwlo hr0 (by norm_num) hw0.le
      have hwr1 : val w * val r ≤ 2 ^ 130 * 1 :=
        mul_le_mul hwhi hr1 (by linarith only [hr0]) (by positivity)
      obtain ⟨f3, d3⟩ := mulM_err m wf f2 (by
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hwr)]; exact hwr1.trans (by norm_num))
      replace d3 := err_num d3 (hhu (le_trans (by norm_num) hwr))
      exact ⟨f3, lc_small hU hr hw0 hw1 d1 d2 d3 hL⟩
    · rw [ite_eq_right h3]
      have hw1 := Mathri.Special.Ndtr.le_mag wf hw0.le (by norm_num) hwa (by rw [e1]; omega)
      obtain ⟨lf, le'⟩ := lpKM_spec fm m wf hw1 hwhi
      change Fin64 (lpKM fm m w) at lf
      change |val (lpKM fm m w) - _| ≤ _ at le'
      have hl1 := Mathri.Asinh.log1p_ge14 hw1
      have hl2 : Real.log (1 + val w) ≤ 2 ^ 130 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + val w by linarith only [hw0])
        linarith only [this, hwhi]
      obtain ⟨l1, l2⟩ := abs_le.1 le'
      have hb1 : 1 / 2 ^ 15 ≤ val (lpKM fm m w) := by norm_num at l1 hl1 ⊢; linarith only [l1, hl1]
      have hb2 : val (lpKM fm m w) ≤ 2 ^ 131 := by norm_num at l2 hl2 ⊢; linarith only [l2, hl2]
      have hb0 : 0 < val (lpKM fm m w) := lt_of_lt_of_le (by positivity) hb1
      obtain ⟨f3, d3⟩ := mulM_err m lf hf (by
        rw [hv, abs_of_pos (by positivity)]
        exact le_trans (by linarith only [hb2, hb0] : _ ≤ (2 : ℝ) ^ 131) (by norm_num))
      rw [hv] at d3
      replace d3 := err_num d3 (hhu (le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 15 * (1 / 2))
        (by linarith only [hb1])))
      exact ⟨f3, lc_main hU hr hw1 le' d3 hL⟩
  · rw [ite_eq_right h2]
    have h32 := ge32 hx h2
    obtain ⟨af, av⟩ := absKM_spec m hx
    obtain ⟨lf, le'⟩ := ln2_spec
    have hmax : |F32.val x| ≤ 2 ^ 128 := (F32.abs_val_lt x hx).le.trans_eq (by norm_num)
    obtain ⟨b1, b2⟩ := lc_big h32
    generalize Real.log (Real.cosh |F32.val x|) = F at b1 b2 ⊢
    have g1 := Real.log_two_gt_d9
    have g2 := Real.log_two_lt_d9
    obtain ⟨l1, l2⟩ := abs_le.1 le'
    norm_num at l1 l2 g1 g2 b2
    have hd : 0 < |F32.val x| - val (f64w wLn2) := by linarith only [h32, l2, g2]
    obtain ⟨f3, d3⟩ := subM_err m af lf (by
      rw [av, abs_of_pos hd]
      exact le_trans (by linarith only [hmax, l1, g1] : _ ≤ (2 : ℝ) ^ 128) (by norm_num))
    rw [av] at d3
    replace d3 := err_num d3 (hhu (le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1)
      (by linarith only [h32, l2, g2])))
    refine ⟨f3, ?_⟩
    rw [abs_of_pos hd] at d3
    change |val (sub64M m (absKM m (wordOf x &&& 0x7fffffff#32)) (f64w wLn2)) - _| ≤ _ at d3
    obtain ⟨d1, d2⟩ := abs_le.1 d3
    generalize val (sub64M m (absKM m (wordOf x &&& 0x7fffffff#32)) (f64w wLn2)) = y at d1 d2 ⊢
    norm_num at d1 d2 ⊢
    exact abs_le.2 ⟨by linarith only [d1, d2, l1, l2, g1, g2, b1, b2, h32],
      by linarith only [d1, d2, l1, l2, g1, g2, b1, b2, h32]⟩

/-- The kernel of `logcoshf` is in the binary32 range. -/
theorem lcKM_max (fm : Bool) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    |val (lcKM fm m (wordOf x &&& 0x7fffffff#32))| ≤ F32.maxR := by
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000
  · refine small_max (Real.log_nonneg (Real.one_le_cosh _)) ?_ (lcKM_spec fm m hx h0).2
    have h3 : Real.cosh |F32.val x| ≤ Real.exp |F32.val x| := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -|F32.val x| ≤ |F32.val x| by
        have := abs_nonneg (F32.val x); linarith only [this])
      linarith only [this]
    have h4 := Real.log_le_log (Real.cosh_pos _) h3
    rw [Real.log_exp] at h4
    have := lt32 hx h2
    exact (h4.trans this.le).trans (by norm_num)
  · unfold lcKM
    rw [F32.ax_toNat, show (0x42000000#32).toNat = 0x42000000 from rfl, ite_eq_right h2]
    have h32 := ge32 hx h2
    obtain ⟨af, av⟩ := absKM_spec m hx
    obtain ⟨lf, le'⟩ := ln2_spec
    have hm := F32.abs_val_le_max hx
    have g1 := Real.log_two_gt_d9
    have g2 := Real.log_two_lt_d9
    obtain ⟨l1, l2⟩ := abs_le.1 le'
    norm_num at l1 l2 g1 g2
    have hmax : |F32.val x| ≤ 2 ^ 128 := (F32.abs_val_lt x hx).le.trans_eq (by norm_num)
    obtain ⟨-, v⟩ := subM_spec m af lf (by
      rw [av, abs_of_pos (by linarith only [h32, l2, g2])]
      exact le_trans (by linarith only [hmax, l1, g1] : _ ≤ (2 : ℝ) ^ 128) (by norm_num))
    rw [av] at v
    have m1 := Model.roundAt_mono fmt (show |F32.val x| - val (f64w wLn2) ≤ |F32.val x| by
      linarith only [l1, g1]) m
    have m2 := Model.roundAt_mono fmt (show 0 ≤ |F32.val x| - val (f64w wLn2) by
      linarith only [l2, g2, h32]) m
    have ga : OnGrid |F32.val x| := by have := Mathri.F64.onGrid_val af; rwa [av] at this
    rw [roundAtM_of_onGrid m ga, ← v] at m1
    rw [roundAtM_of_onGrid m onGrid_zero, ← v] at m2
    rw [show val (sub64M m (absKM m (wordOf x &&& 0x7fffffff#32)) (f64w wLn2)) = _ from rfl,
      abs_of_nonneg m2]
    exact m1.trans hm

/-- The kernel of `logcoshf` in round-to-nearest. -/
theorem lcK_spec (fm : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (lcK fm (wordOf x &&& 0x7fffffff#32)) ∧
      |val (lcK fm (wordOf x &&& 0x7fffffff#32)) - Real.log (Real.cosh |F32.val x|)| ≤
        1 / 2 ^ 25 * Real.log (Real.cosh |F32.val x|) := lcKM_spec fm .nearest hx h0

theorem lcK_max (fm : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    |val (lcK fm (wordOf x &&& 0x7fffffff#32))| ≤ F32.maxR := lcKM_max fm .nearest hx h0

end Mathri.Special.Gd
