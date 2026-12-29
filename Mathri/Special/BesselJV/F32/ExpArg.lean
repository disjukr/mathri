/-
The exponent of the binary32 `jv` and `yv` below the transition region: `a·log((a + r)/x) - r` as computed is within
`(5.74·a + 4.6·r + 3.1·η)·2^-53` of `η` (`eta_ok`), that is within `4/5·2^-26` and `2^-33·r` as long as `η ≤ 301` (`eta_small`).
-/
module

public import Mathri.Special.BesselJV.F32.Rug
public import Mathri.Special.BesselV.F32.Fn
public import Mathri.Special.BesselN.Exp
import Mathri.Special.BesselV.F32.LnSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-- The logarithm of a number with a relative error. -/
private theorem log_rl {v V k : ℝ} (h : BesselN.F32.Rl v V k) (hV : 0 < V) (k0 : 0 ≤ k) (k1 : k ≤ 100) :
    0 < v ∧ |Real.log v - Real.log V| ≤ (k + 1 / 1000) / 2 ^ 53 := by
  have p := h.pos hV (k1.trans (by norm_num))
  have v0 : 0 < v := (mul_pos hV (by norm_num)).trans_le p.1
  refine ⟨v0, ?_⟩
  rw [BesselN.F32.Rl, abs_of_pos hV] at h
  have e : |v / V - 1| ≤ k / 2 ^ 53 := by
    rw [show v / V - 1 = (v - V) / V by field_simp, abs_div, abs_of_pos hV, div_le_iff₀ hV]; exact h
  have r0 : 0 < v / V := div_pos v0 hV
  rw [← Real.log_div v0.ne' hV.ne']
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have up := Real.log_le_sub_one_of_pos r0
  have lo := Real.one_sub_inv_le_log_of_pos r0
  have k2 : k / 2 ^ 53 ≤ 1 / 2 ^ 46 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [k1]
  have k3 : 0 ≤ k / 2 ^ 53 := by positivity
  have iv : (v / V)⁻¹ ≤ 1 + (k + 1 / 1000) / 2 ^ 53 := by
    rw [inv_le_iff_one_le_mul₀ r0]
    have a := mul_le_mul_of_nonneg_left (show 1 - k / 2 ^ 53 ≤ v / V by linarith only [e1]) (by positivity : 0 ≤ 1 + (k + 1 / 1000) / 2 ^ 53)
    refine le_trans ?_ a
    have b := mul_le_mul k2 k2 k3 (by positivity)
    rw [add_div]
    have c := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 53)
    norm_num at b c ⊢; linarith only [b, c]
  rw [abs_le]
  constructor
  · linarith only [lo, iv]
  · rw [add_div]; have : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 53 := by positivity
    linarith only [up, e2, this]

/-- `r³ ≤ 3·a²·η`. -/
theorem eta_ge {A X : ℝ} (hX : 0 < X) (hA : X < A) : rE A X ^ 3 ≤ 3 * A ^ 2 * etaE A X := by
  have A0 : 0 < A := hX.trans hA
  have p : 0 < A ^ 2 - X ^ 2 := by have := pow_lt_pow_left₀ hA hX.le (n := 2) (by norm_num); linarith only [this]
  have R0 : 0 < rE A X := Real.sqrt_pos.2 p
  have sq : rE A X ^ 2 = A ^ 2 - X ^ 2 := Real.sq_sqrt p.le
  have q0 : 0 < A + rE A X := by linarith only [A0, R0]
  rw [etaE, ← Real.log_div q0.ne' hX.ne']
  generalize rE A X = R at *
  have t0 : 0 ≤ R / A := by positivity
  have Ra : R < A := by
    by_contra c
    have := pow_le_pow_left₀ A0.le (not_lt.1 c) 2
    have h := pow_pos hX 2
    linarith only [sq, this, h]
  have t1 : R / A < 1 := (div_lt_one A0).2 Ra
  have s := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) (Real.hasSum_log_sub_log_of_abs_lt_one (x := R / A) (by rw [abs_of_nonneg t0]; exact t1))
  have z1 : 0 < 1 - R / A := by linarith only [t1]
  rw [← Real.log_div (by positivity) z1.ne', show (1 + R / A) / (1 - R / A) = ((A + R) / X) ^ 2 by
    rw [div_pow, show 1 + R / A = (A + R) / A by field_simp, show 1 - R / A = (A - R) / A by field_simp,
      div_div_div_cancel_right₀ A0.ne', div_eq_div_iff (sub_pos.2 Ra).ne' (by positivity)]
    linear_combination (A + R) * sq, Real.log_pow, Finset.sum_range_succ, Finset.sum_range_one] at s
  norm_num at s
  generalize Real.log ((A + R) / X) = L at *
  have s' : R / A + 1 / 3 * (R / A) ^ 3 ≤ L := by linarith only [s]
  have m := mul_le_mul_of_nonneg_left s' (by positivity : 0 ≤ 3 * A ^ 3)
  have e : 3 * A ^ 3 * (R / A + 1 / 3 * (R / A) ^ 3) = 3 * A ^ 2 * R + R ^ 3 := by field_simp
  rw [e] at m; linarith only [m]

variable {a x r : Binary64}

/-- **The exponent as computed.** -/
theorem eta_ok (fma : Bool) (fa : Fin64 a) (fx : Fin64 x) (fr : Fin64 r) (a6 : 6 ≤ val a) (a24 : val a ≤ 2 ^ 24) (x0 : 1 / 2 ^ 149 ≤ val x)
    (xa : val x < val a) (hr : BesselN.F32.Rl (val r) (rE (val a) (val x)) (254 / 100)) (r4 : 4 ≤ rE (val a) (val x)) :
    let e := maM .nearest fma a (lnV fma ((a + r) / x)) (-r)
    0 ≤ etaE (val a) (val x) ∧ Fin64 e ∧
      |val e - etaE (val a) (val x)| ≤ (574 / 100 * val a + 46 / 10 * rE (val a) (val x) + 31 / 10 * etaE (val a) (val x)) / 2 ^ 53 := by
  intro e
  have X0 : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have A0 : 0 < val a := X0.trans xa
  have hra : rE (val a) (val x) ≤ val a := by
    rw [rE]; exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg (val x)])).trans (le_of_eq (Real.sqrt_sq A0.le))
  have h0 : 0 ≤ etaE (val a) (val x) := by
    have g := eta_ge X0 xa
    have r3 := pow_pos (by linarith only [r4] : 0 < rE (val a) (val x)) 3
    exact (pos_of_mul_pos_right (r3.trans_le g) (by positivity)).le
  refine ⟨h0, ?_⟩
  have hra' := hra
  have ha2 : val a ≤ 2 ^ 24 := a24
  obtain ⟨f1, e1⟩ := rl_add fa fr ((BesselN.F32.Rl.refl (val a)).mono (by norm_num)) hr (by norm_num) A0.le (by linarith only [r4])
    (mid2 (m := 0) (n := 26) (by rw [pow_zero]; linarith only [a6, r4]) (by norm_num at ha2 ⊢; linarith only [ha2, hra]) (by norm_num) (by norm_num))
  have x24 : val x ≤ 2 ^ 24 := xa.le.trans a24
  have Q1 : 1 ≤ (val a + rE (val a) (val x)) / val x := by rw [le_div_iff₀ X0]; linarith only [xa, r4]
  have Q2 : (val a + rE (val a) (val x)) / val x ≤ 2 ^ 174 := by
    rw [div_le_iff₀ X0]
    have : (2 : ℝ) ^ 174 * (1 / 2 ^ 149) ≤ 2 ^ 174 * val x := mul_le_mul_of_nonneg_left x0 (by positivity)
    norm_num at this ha2 ⊢; linarith only [this, ha2, hra]
  obtain ⟨f2, e2⟩ := rl_div f1 fx e1 (BesselN.F32.Rl.refl (val x)) (by norm_num) le_rfl (by norm_num) (by norm_num) X0.ne'
    (mid2 (m := 0) (n := 174) (by rw [pow_zero, div_one]; exact Q1) Q2 (by norm_num) (by norm_num))
  have eL : Real.log ((val a + rE (val a) (val x)) / val x) = Real.log (val a + rE (val a) (val x)) - Real.log (val x) :=
    Real.log_div (by linarith only [A0, r4]) X0.ne'
  have hη : etaE (val a) (val x) = val a * Real.log ((val a + rE (val a) (val x)) / val x) - rE (val a) (val x) := by rw [eL, etaE]
  rw [hη] at h0 ⊢
  generalize rE (val a) (val x) = R at *
  generalize (val a + R) / val x = Q at *
  have Q0 : 0 < Q := by linarith only [Q1]
  obtain ⟨p0, lq⟩ := log_rl e2 Q0 (by norm_num) (by norm_num)
  have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ((a + r) / x) := by
    have := (e2.pos Q0 (by norm_num)).1
    have z : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at z this ⊢; linarith only [z, this, Q1]
  obtain ⟨fl, el⟩ := lnV_ok fma f2 p1
  change Fin64 (maM .nearest fma a (lnV fma ((a + r) / x)) (-r)) ∧ |val (maM .nearest fma a (lnV fma ((a + r) / x)) (-r)) - _| ≤ _
  generalize lnV fma ((a + r) / x) = l at *
  generalize val ((a + r) / x) = q at *
  have L0 : 0 ≤ Real.log Q := Real.log_nonneg Q1
  have L1 : Real.log Q ≤ 121 := by
    have a1 := Real.log_le_log Q0 Q2
    rw [Real.log_pow] at a1; push_cast at a1
    have := Real.log_two_lt_d9; linarith only [a1, this]
  generalize Real.log Q = L at *
  have lq' : |Real.log q| ≤ L + 1 / 2 ^ 48 := by
    have := abs_sub_abs_le_abs_sub (Real.log q) L
    rw [abs_of_nonneg L0] at this
    norm_num at lq ⊢; linarith only [this, lq]
  have dl : |val l - L| ≤ (573 / 100 + 1001 / 1000 * L) / 2 ^ 53 := by
    have := abs_sub_le (val l) (Real.log q) L
    norm_num at el lq lq' ⊢; linarith only [this, el, lq, lq']
  have dA := mul_le_mul_of_nonneg_left dl A0.le
  rw [← abs_of_pos A0, ← abs_mul, abs_of_pos A0, mul_sub] at dA
  have rv : |val r - R| ≤ 254 / 100 / 2 ^ 53 * R := by rw [BesselN.F32.Rl, abs_of_pos (by linarith only [r4] : 0 < R)] at hr; exact hr
  have AL : 0 ≤ val a * L := mul_nonneg A0.le L0
  have AL1 : val a * L ≤ 2 ^ 24 * 121 := mul_le_mul a24 L1 L0 (by positivity)
  have dA2 : |val a * val l - val a * L| ≤ 1 / 1000 := by
    refine dA.trans ?_
    norm_num at a24 AL1 ⊢; linarith only [a24, AL1]
  have rv2 : |val r - R| ≤ 1 / 1000 := by refine rv.trans ?_; norm_num at a24 ⊢; linarith only [a24, hra]
  obtain ⟨d1, d2⟩ := abs_le.1 dA2
  obtain ⟨d3, d4⟩ := abs_le.1 rv2
  have fn := neg_fin fr
  obtain ⟨fe, ee⟩ := mas_ok fma fa fl fn (by
      rw [abs_le]; have : (2 : ℝ) ^ 32 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      norm_num at this AL1 ⊢; constructor <;> linarith only [this, AL, AL1, d1, d2]) (by
      rw [val_neg fr, abs_neg, abs_le]; have : (2 : ℝ) ^ 32 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      norm_num at this a24 ⊢; constructor <;> linarith only [this, d3, d4, a24, hra, r4])
  refine ⟨fe, ?_⟩
  rw [val_neg fr] at ee
  have t1 : |val a * val l| ≤ val a * L + |val a * val l - val a * L| := by
    have := abs_sub_abs_le_abs_sub (val a * val l) (val a * L)
    rw [abs_of_nonneg AL] at this; linarith only [this]
  have t2 : |val a * val l + -val r - (val a * L - R)| ≤ |val a * val l - val a * L| + |val r - R| := by
    rw [show val a * val l + -val r - (val a * L - R) = (val a * val l - val a * L) - (val r - R) by ring]; exact abs_sub _ _
  have t3 : |val a * val l + -val r| ≤ (val a * L - R) + (|val a * val l - val a * L| + |val r - R|) := by
    have := abs_sub_abs_le_abs_sub (val a * val l + -val r) (val a * L - R)
    rw [abs_of_nonneg h0] at this; linarith only [this, t2]
  have t4 := abs_sub_le (val (maM .nearest fma a l (-r))) (val a * val l + -val r) (val a * L - R)
  rw [mul_div_assoc', mul_add] at dA
  norm_num [-abs_mul] at ee dA rv ⊢
  linarith only [t1, t2, t3, t4, ee, dA, rv, a6, h0, r4, AL, dA2, rv2]

/-- The error of the exponent as long as it is at most 301. -/
theorem eta_small {A X D : ℝ} (hX : 0 < X) (hA : X < A) (a24 : A ≤ 2 ^ 24) (h1 : etaE A X ≤ 301) (r4 : 4 ≤ rE A X) (hg : 2 * A ^ 2 ≤ rE A X ^ 3)
    (hD : D ≤ (574 / 100 * A + 46 / 10 * rE A X + 31 / 10 * etaE A X) / 2 ^ 53) : D ≤ 4 / 5 / 2 ^ 26 ∧ D ≤ 1 / 2 ^ 40 * rE A X := by
  have A0 : 0 < A := hX.trans hA
  have g := eta_ge hX hA
  have hra : rE A X ≤ A := by
    rw [rE]; exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg X])).trans (le_of_eq (Real.sqrt_sq A0.le))
  generalize rE A X = R at *
  generalize etaE A X = E at *
  have R0 : 0 < R := by linarith only [r4]
  constructor
  · refine hD.trans ?_
    rcases le_total A (2 ^ 23) with h | h
    · norm_num at h ⊢; linarith only [h, hra, h1]
    · have R1 : R ≤ A / 20 := by
        by_contra c
        have a := pow_le_pow_left₀ (by positivity) (not_le.1 c).le 3
        have b := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * A ^ 2)
        have d := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A ^ 2)
        have e := pow_pos A0 2
        rw [div_pow] at a
        norm_num at a d; linarith only [a, b, d, e, g]
      norm_num at a24 ⊢; linarith only [a24, R1, h1]
  · have AR : A ≤ 2 ^ 10 * R := by
      by_contra c
      have c := (not_le.1 c).le
      have a := pow_le_pow_left₀ (by positivity) c 2
      have b : 2 ^ 21 * R ^ 2 ≤ R ^ 2 * R := by norm_num at a ⊢; linarith only [a, hg]
      have d : (2 : ℝ) ^ 21 ≤ R := le_of_mul_le_mul_left (by linarith only [b]) (pow_pos R0 2)
      norm_num at c d a24; linarith only [c, d, a24]
    refine hD.trans ?_
    norm_num at AR ⊢; linarith only [AR, h1, r4]

end Mathri.Special.BesselJV.F32
