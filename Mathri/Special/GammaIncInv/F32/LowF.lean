/-
Path L of the program, from `P` and `Q` (`LRow.low_ok`): the exponent, and the clamp at -200, below which `x` rounds to 0.
-/
module

public import Mathri.Special.GammaIncInv.F32.LowE
import Mathri.Special.GammaIncInv.Exist
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

theorem low200 : Fin64 (c64 wLow) ∧ val (c64 wLow) = -200 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLow) (q := -200) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem pOf_lga {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : pOf a t = Real.exp (a * (Real.log ((a + 1) * t) - lga a)) := by
  rw [pOf_exp ha ht, lga]; congr 1; field_simp

section
variable {r : BitVec 32} {F : RatP} {T lo hi a p q : ℝ} {A P Q : Binary64}

/-- The exponent. -/
theorem LRow.lb_near (R : LRow r F T lo hi) {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (hr : rowF A = r) (h0 : lo ≤ a) (h1 : a ≤ hi) :
    Fin64 (lbF K A P Q) ∧ 0 < -Real.log p / a ∧
      |val (lbF K A P Q) - (Real.log p / a + lga a)| ≤ 9 / 10 / 2 ^ 32 + 1 / 2 ^ 41 + 1 / 2 ^ 44 * (-Real.log p / a) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h.p0
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have a16 : a ≤ 16 := h1.trans R.hi1
  have W := lp_near hK h
  obtain ⟨fG, eG, bG⟩ := R.lga_near h.fA h.eA hr a0 h0 h1
  set l := -Real.log p with hl
  have lq : q ≤ l := by have := Real.log_le_sub_one_of_pos p0; rw [hl]; linarith only [this, h.pq]
  have l0 : 0 < l := q0.trans_le lq
  have l3 : l ≤ 2 ^ 8 := by
    have := Real.log_le_log (by positivity) h.p0
    have l2 := Real.log_two_lt_d9
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; rw [hl]; linarith only [this, l2]
  have ia0 : 1 / 16 ≤ 1 / a := one_div_le_one_div_of_le a0 a16
  have ia1 : 1 / a ≤ 2 ^ 149 := by rw [div_le_iff₀ a0]; have := h.a0; rw [div_le_iff₀ (by positivity)] at this; linarith only [this]
  have ia : 0 < 1 / a := by positivity
  have U : Nr 1 (cN 1 / A) (1 / a) := by
    have hA : Nr 0 A a := by have := Nr.exact h.fA (by rw [h.eA]; exact a0.le) 0; rwa [h.eA] at this
    have := Ab.div (cN_nr (n := 1) (by norm_num) 0) hA a0 (by
      rw [Nat.cast_one]; exact mid_of (n := 149) (by norm_num) (le_trans (by norm_num) ia0) ia1) (by norm_num)
    rwa [Nat.cast_one] at this
  have M : Mid (2 * l * (1 / a)) := by
    refine mid_of (n := 200) (by norm_num) ?_ ?_
    · have := mul_le_mul (h.q0.trans lq) ia0 (by positivity) l0.le
      refine le_trans ?_ (le_trans this (by linarith only [mul_pos l0 ia]))
      norm_num
    · have := mul_le_mul l3 ia1 ia.le (by positivity)
      calc 2 * l * (1 / a) = 2 * (l * (1 / a)) := by ring
        _ ≤ 2 * (2 ^ 8 * 2 ^ 149) := by linarith only [this]
        _ ≤ 2 ^ 200 := by norm_num
  have WU := W.mul U M (by norm_num)
  set m := l / a with hm
  have m0 : 0 < m := div_pos l0 a0
  have e1 : Real.log p * (1 / a) = -m := by rw [hm, hl]; ring
  have e2 : 2 * l * (1 / a) = 2 * m := by rw [hm]; ring
  rw [e1, e2] at WU
  obtain ⟨fW, -, eW⟩ := WU
  push_cast at eW
  have m1 : m ≤ 2 ^ 200 := by have := M.pos; have := mul_le_mul l3 ia1 ia.le (by positivity : (0 : ℝ) ≤ 2 ^ 8); rw [hm]; calc l / a = l * (1 / a) := by ring
                                                                                                                    _ ≤ _ := this
                                                                                                                    _ ≤ _ := by norm_num
  have big : (2 : ℝ) ^ 210 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨w1, w2⟩ := abs_le.1 eW
  obtain ⟨g1, g2⟩ := abs_le.1 eG
  obtain ⟨g3, g4⟩ := abs_le.1 bG
  have s1 : |val (((cN 1 - P - Q) / P + K.lg.run P) * (cN 1 / A)) + val (lgaF A)| ≤ 2 * m + 6 := by
    rw [abs_le]; constructor <;> linarith only [w1, w2, g1, g2, g3, g4, m0]
  obtain ⟨fS, eS⟩ := add_r fW fG (s1.trans (by norm_num at m1 big ⊢; linarith only [m1, big]))
  obtain ⟨s3, s4⟩ := abs_le.1 eS
  refine ⟨fS, m0, ?_⟩
  have e3 : Real.log p / a = -m := by rw [hm, hl]; ring
  rw [e3]
  change |val (((cN 1 - P - Q) / P + K.lg.run P) * (cN 1 / A) + lgaF A) - _| ≤ _
  rw [abs_le]; constructor <;> linarith only [w1, w2, g1, g2, s3, s4, s1, m0, sm]

/-- **Path L.** -/
theorem LRow.low_ok (R : LRow r F T lo hi) {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (hr : rowF A = r) (h0 : lo ≤ a) (h1 : a ≤ hi)
    (hT : ∀ t, 0 < t → pOf a t ≤ p * (1 + a / 2 ^ 31) → t ≤ T) {x : ℝ} (hx : 0 < x) (hp : igamma a x = p) : Close (lowF K A P Q) x := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h.a0
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h.p0
  have a16 : a ≤ 16 := h1.trans R.hi1
  obtain ⟨fS, m0, eS⟩ := R.lb_near hK h hr h0 h1
  have bG := (R.lga_near h.fA h.eA hr a0 h0 h1).2.2
  obtain ⟨g3, g4⟩ := abs_le.1 bG
  obtain ⟨fw, vw⟩ := low200
  set S := lbF K A P Q with hS
  set m := -Real.log p / a with hm
  have elp : Real.log p = -(a * m) := by rw [hm]; field_simp
  have elm : Real.log p / a = -m := by rw [hm]; ring
  rw [elm] at eS
  obtain ⟨s1, s2⟩ := abs_le.1 eS
  have ep : p = Real.exp (-(a * m)) := by rw [← elp, Real.exp_log p0]
  change Close (K.ex.run (if S < c64 wLow then c64 wLow else S) *
    ratF (K.ex.run (if S < c64 wLow then c64 wLow else S) / (A + cN 1)) A (rowF A)) x
  by_cases hc : S < c64 wLow
  · -- the clamp
    rw [ite_eq_left hc]
    rw [lt_iff fS fw, vw] at hc
    have m1 : -m + lga a ≤ -(1999 / 10) := by linarith only [s1, hc, g4, m0]
    obtain ⟨t, t0, et, k⟩ := R.core hK h.fA h.eA hr a0 h0 h1 fw (by rw [vw]) (by rw [vw]; norm_num)
    rw [vw] at et
    have l2 := Real.log_two_lt_d9
    have E : Real.exp (-(199 : ℝ)) ≤ 1 / 2 ^ 280 := by
      rw [← Real.le_log_iff_exp_le (by positivity), one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2]
    have E2 : Real.exp (-(200 : ℝ)) ≤ Real.exp (-199) := Real.exp_le_exp.2 (by norm_num)
    have E0 := Real.exp_pos (-(200 : ℝ))
    obtain ⟨t1, t2⟩ := abs_le.1 et
    have small : (1 : ℝ) / 2 ^ 280 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have at0 := mul_pos a0 t0
    have tT : t ≤ T := by linarith only [t2, E, E2, small, R.T0, at0]
    obtain ⟨fX, eX⟩ := k tT
    -- the bound of the rational
    obtain ⟨c, hs⟩ := R.sq
    have gb : ∀ t, 0 < t → t ≤ T → 0 < F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) ∧
        F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) ≤ 2 ^ 25 := fun t t0 tT => by
      obtain ⟨⟨n1, n2⟩, d1, d2⟩ := nd_range R.rb hs (R.xr t t0.le tT).1 (R.vr a h0 h1).1
      have d0 : 0 < F.den (F.argx t) (F.argv a) := by linarith only [d1]
      exact ⟨div_pos (by linarith only [n1]) d0, by rw [div_le_iff₀ d0]; linarith only [n2, d1]⟩
    -- above the true `x`
    set t' := Real.exp (-199) / (a + 1) with ht'
    have a1 : 0 < a + 1 := by linarith only [a0]
    have t'0 : 0 < t' := by positivity
    have et' : (a + 1) * t' = Real.exp (-199) := by rw [ht']; field_simp
    have t'T : t' ≤ T := by linarith only [et', E, small, R.T0, mul_pos a0 t'0]
    have pt : pOf a t' = Real.exp (a * (-199 - lga a)) := by rw [pOf_lga a0 t'0, et', Real.log_exp]
    have pt1 : pOf a t' < 1 := by
      rw [pt, Real.exp_lt_one_iff]; exact mul_neg_of_pos_of_neg a0 (by linarith only [g3])
    obtain ⟨x', x'0, hx'⟩ := exists_igamma a0 (by rw [pt]; exact Real.exp_pos _) pt1
    have c' := R.cov a t' _ x' a0 h0 h1 t'0 t'T (by rw [sub_self, abs_zero, pt]; positivity) x'0 hx'
    have lt : p < pOf a t' := by
      rw [ep, pt, Real.exp_lt_exp, ← mul_neg]; exact mul_lt_mul_of_pos_left (by linarith only [m1]) a0
    have xx : x < x' := lt_of_igamma a0 x'0 (by rw [hp, hx']; exact lt)
    have g' := (gb t' t'0 t'T).2
    have g'' := gb t t0 tT
    rw [et'] at c'
    have b1 := mul_le_mul E g' (gb t' t'0 t'T).1.le (by positivity)
    have b2 := mul_le_mul (show (a + 1) * t ≤ 2 * Real.exp (-199) by linarith only [t2, E2, E0]) g''.2 g''.1.le (by positivity)
    have e3 : (1 : ℝ) / 2 ^ 280 * 2 ^ 25 = 1 / 2 ^ 100 * (1 / 2 ^ 155) := by norm_num
    have x1 := (abs_le.1 c').2
    obtain ⟨x2, x3⟩ := abs_le.1 eX
    have y0 := mul_pos (mul_pos a1 t0) g''.1
    refine ⟨fX, ?_⟩
    have e5 : (1 : ℝ) / 2 ^ 152 = 8 * (1 / 2 ^ 155) := by norm_num
    have e6 : (0 : ℝ) < 1 / 2 ^ 155 := by positivity
    rw [e5]
    rw [e3] at b1
    have E' := mul_le_mul_of_nonneg_right E (by positivity : (0 : ℝ) ≤ 2 ^ 25)
    rw [e3] at E'
    generalize (1 : ℝ) / 2 ^ 155 = z at *
    rw [abs_le]; constructor <;> linarith only [x1, x2, x3, y0, b1, b2, E', e6, xx, hx]
  · rw [ite_eq_right hc]
    rw [lt_iff fS fw, vw] at hc
    have hc := not_lt.1 hc
    have m2 : m ≤ 206 := by linarith only [s2, hc, g4, m0]
    obtain ⟨t, t0, et, k⟩ := R.core hK h.fA h.eA hr a0 h0 h1 fS hc (by linarith only [s2, g4, m0, m2])
    obtain ⟨t1, t2⟩ := abs_le.1 et
    have E0 := Real.exp_pos (val S)
    have y0 : 0 < (a + 1) * t := by positivity
    -- the logarithm
    set d := Real.log ((a + 1) * t) - (-m + lga a) with hd
    have dS : |Real.log ((a + 1) * t) - val S| ≤ 1 / 2 ^ 44 := by
      have e : Real.log ((a + 1) * t) - val S = Real.log ((a + 1) * t / Real.exp (val S)) := by rw [Real.log_div y0.ne' E0.ne', Real.log_exp]
      set w := (a + 1) * t / Real.exp (val S)
      have w1 : 1 - 1 / 2 ^ 45 ≤ w := by rw [le_div_iff₀ E0]; linarith only [t1]
      have w2 : w ≤ 1 + 1 / 2 ^ 45 := by rw [div_le_iff₀ E0]; linarith only [t2]
      have w0 : 0 < w := by linarith only [w1]
      have k1 := Real.log_le_sub_one_of_pos w0
      have k2 := Real.one_sub_inv_le_log_of_pos w0
      have k3 : w⁻¹ ≤ 1 + 1 / 2 ^ 44 := by rw [inv_le_comm₀ w0 (by positivity)]; refine le_trans ?_ w1; norm_num
      rw [e, abs_le]; constructor <;> linarith only [k1, k2, k3, w2]
    have hd1 : |d| ≤ 24 / 25 / 2 ^ 32 := by
      obtain ⟨d1, d2⟩ := abs_le.1 dS
      rw [hd, abs_le]; constructor <;> linarith only [d1, d2, s1, s2, m2]
    have pt : pOf a t = p * Real.exp (a * d) := by
      rw [pOf_lga a0 t0, ep, ← Real.exp_add]; congr 1; rw [hd]; ring
    have ad : |a * d| ≤ 24 / 25 / 2 ^ 32 * a := by rw [abs_mul, abs_of_pos a0, mul_comm]; exact mul_le_mul_of_nonneg_right hd1 a0.le
    have ad1 : |a * d| ≤ 1 / 2 ^ 28 := by linarith only [ad, a16]
    have ex1 : |Real.exp (a * d) - 1| ≤ 39 / 40 / 2 ^ 32 * a := by
      have k1 := Real.abs_exp_sub_one_sub_id_le (x := a * d) (ad1.trans (by norm_num))
      have k2 := abs_add_le (Real.exp (a * d) - 1 - a * d) (a * d)
      rw [sub_add_cancel] at k2
      have k3 : (a * d) ^ 2 ≤ 1 / 2 ^ 28 * |a * d| := by rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right ad1 (abs_nonneg _)
      linarith only [k1, k2, k3, ad, a0]
    obtain ⟨u1, u2⟩ := abs_le.1 ex1
    have tT : t ≤ T := hT t t0 (by rw [pt]; exact mul_le_mul_of_nonneg_left (by linarith only [u2, a0]) p0.le)
    obtain ⟨fX, eX⟩ := k tT
    have near : |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t) := by
      rw [pt, show p - p * Real.exp (a * d) = -(p * (Real.exp (a * d) - 1)) by ring, abs_neg, abs_mul, abs_of_pos p0]
      have k1 := mul_le_mul_of_nonneg_left ex1 p0.le
      have k2 := mul_le_mul_of_nonneg_left u1 (mul_pos p0 a0).le
      have k3 := mul_le_mul_of_nonneg_left a16 (mul_pos p0 a0).le
      linarith only [k1, k2, k3, mul_pos p0 a0]
    have c := R.cov a t p x a0 h0 h1 t0 tT near hx hp
    set y := (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))
    obtain ⟨c1, c2⟩ := abs_le.1 c
    have k1 := abs_sub_le (val (K.ex.run S * ratF (K.ex.run S / (A + cN 1)) A (rowF A))) y x
    rw [abs_sub_comm y x] at k1
    refine ⟨fX, ?_⟩
    have e0 : (0 : ℝ) < 1 / 2 ^ 152 := by positivity
    have y1 : y ≤ (1 + 1 / 2 ^ 20) * x := by linarith only [c2, c1, hx]
    linarith only [k1, eX, c, y1, e0, hx]

end

end Mathri.Special.GammaIncInv.F32
