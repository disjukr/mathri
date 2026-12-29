/-
`cot(πa)` for tiny `a`, `2^-1026 < a < 2^-60`, without FMA: it is `1/(πa)` within `2^-100`, relatively. With `y = a·2^542`
the quotient `(Ih + Il)/y`, `Ih + Il ≈ 1/π`, is `q0 + r/y`, `q0 ≈ Ih/y` and `r = Ih + Il - q0·y` through the exact product
`q0·y = p + e` (`Mathri.F64.dkP`); then the result is scaled by `2^542`, exactly or beyond the largest finite value
(`tinyP_spec`).
-/
module

public import Mathri.Special.Cotpi.Data
public import Mathri.Special.Cotpi.Spec
public import Mathri.F64.TwoProd
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.Tight
import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor

@[expose] public section

namespace Mathri.Special.Cotpi.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Cotpi.Data

set_option exponentiation.threshold 3000
set_option maxRecDepth 10000

/-- The quotient `(Ih + Il)/y`. -/
def tinyQ (y : Binary64) : Binary64 :=
  d64 wIh * (d64 wOne64 / y) +
    ((d64 wIh - d64 wIh * (d64 wOne64 / y) * y - dkP (d64 wIh * (d64 wOne64 / y)) y (d64 wIh * (d64 wOne64 / y) * y)) +
      d64 wIl) * (d64 wOne64 / y)

/-- The result. -/
def tinyP (a : Binary64) : Binary64 := tinyQ (a * d64 wUp) * d64 wUp

/-- `tinyP`, in the context `[a, …]`. -/
def tinyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "1/(pi*a), as (Ih + Il)/y scaled by 2^542, y = a*2^542 and Ih + Il = 1/pi: q0 = Ih/y nearly,") <|
  .note (.rem "corrected by the residue r of the quotient, through the exact product q0*y.") <|
  .let_ "y" (.mul64 (v# 0) (.f64 wUp)) <|
  .let_ "inv" (.div64 (.f64 wOne64) (v# 0)) <|
  .let_ "q0" (.mul64 (.f64 wIh) (v# 0)) <|
  .let_ "p" (.mul64 (v# 0) (v# 2)) <|
  -- [p, q0, inv, y, a]
  .let_ "e" (dkPCall (v# 1) (v# 3) (v# 0)) <|
  .let_ "r" (.add64 (.sub64 (.sub64 (.f64 wIh) (v# 1)) (v# 0)) (.f64 wIl)) <|
  .mul64 (.add64 (v# 3) (.mul64 (v# 0) (v# 4))) (.f64 wUp)

theorem tinyIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    tinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = tinyP a := by
  simp only [tinyIR, Exp.evalP, dkPCall_eval, Env.get]
  rfl

/-- `cot u` near `1/u`. -/
theorem cot_tiny {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1 / 2 ^ 58) : |1 / u - Real.cot u| ≤ 1 / 2 ^ 110 * (1 / u) := by
  have hs := Mathri.Real.abs_sin_sub_self_le u
  rw [abs_of_pos h0] at hs
  have c1 := Real.one_sub_sq_div_two_le_cos (x := u)
  have c2 := Real.cos_le_one u
  have u2 : u ^ 2 ≤ 1 / 2 ^ 116 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have u3 : u ^ 3 = u * u ^ 2 := by ring
  have hs' := abs_le.1 hs
  have s1 : u / 2 ≤ Real.sin u := by
    have := mul_le_mul_of_nonneg_left u2 h0.le
    rw [u3] at hs'; norm_num at this; linarith only [hs'.1, this, h0]
  have s0 : 0 < Real.sin u := by linarith only [s1, h0]
  rw [Real.cot_eq_cos_div_sin, div_sub_div _ _ h0.ne' s0.ne', one_mul, abs_div, abs_of_pos (mul_pos h0 s0),
    div_le_iff₀ (mul_pos h0 s0)]
  have e : 1 / 2 ^ 110 * (1 / u) * (u * Real.sin u) = 1 / 2 ^ 110 * Real.sin u := by field_simp
  rw [e]
  have a1 := mul_le_mul_of_nonneg_left c1 h0.le
  have a2 := mul_le_mul_of_nonneg_left c2 h0.le
  have a3 := mul_le_mul_of_nonneg_left u2 h0.le
  rw [u3] at hs'
  rw [show u * (1 - u ^ 2 / 2) = u - u * u ^ 2 / 2 by ring] at a1
  rw [abs_le]
  generalize u * u ^ 2 = c at *
  norm_num at a3 ⊢
  constructor <;> linarith only [hs'.1, hs'.2, a1, a2, a3, s1, h0]

private theorem ih_spec : Fin64 (d64 wIh) ∧ Fin64 (d64 wIl) ∧ 31 / 100 ≤ val (d64 wIh) ∧ val (d64 wIh) ≤ 32 / 100 ∧
    |val (d64 wIl)| ≤ 1 / 2 ^ 55 ∧ |val (d64 wIh) + val (d64 wIl) - 1 / Real.pi| ≤ 1 / 2 ^ 90 := by
  obtain ⟨f1, v1⟩ := of_decodes qIh_ok
  obtain ⟨f2, v2⟩ := of_decodes qIl_ok
  rw [show val (d64 wIh) = _ from v1, show val (d64 wIl) = _ from v2]
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · unfold qIh; norm_num
  · unfold qIh; norm_num
  · unfold qIl; norm_num [abs_div]
  · have hp := Real.pi_gt_three
    have k : (((qIh + qIl : ℚ) : ℝ)) * Real.pi - 1 ≤ 1 / 2 ^ 90 ∧ -(1 / 2 ^ 90) ≤ (((qIh + qIl : ℚ) : ℝ)) * Real.pi - 1 := by
      have h := Mathri.Real.pi_mem96
      have hq : (0 : ℝ) ≤ ((qIh + qIl : ℚ) : ℝ) := by unfold qIh qIl; norm_num
      have a := mul_le_mul_of_nonneg_left h.1 hq
      have b := mul_le_mul_of_nonneg_left h.2 hq
      constructor
      · refine (sub_le_sub_right b 1).trans ?_
        unfold qIh qIl; norm_num
      · refine le_trans ?_ (sub_le_sub_right a 1)
        unfold qIh qIl; norm_num
    rw [← Rat.cast_add]
    rw [show ((qIh + qIl : ℚ) : ℝ) - 1 / Real.pi = (((qIh + qIl : ℚ) : ℝ) * Real.pi - 1) / Real.pi by
      field_simp, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    refine (abs_le.2 ⟨k.2, k.1⟩).trans ?_
    norm_num; linarith only [hp]

private theorem up_spec : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (542 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes qUp_ok
  refine ⟨f, ?_⟩
  rw [v]; unfold qUp; norm_num

private theorem err (v : ℝ) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 53 * |v| + 1 / 2 ^ 1000 := by
  have h := roundAt_err v
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at h
  exact h.trans (add_le_add_right (by unfold η; norm_num) _)

/-- The quotient over the reals, everything a multiple of `w = 1/y`. -/
private theorem quot {Ih Il Y w I q0 P r1 r m : ℝ} (hY : 0 < Y) (hw : w = 1 / Y) (hw1 : 1 / 2 ^ 482 ≤ w)
    (i0 : 31 / 100 ≤ Ih) (i1 : Ih ≤ 32 / 100) (i2 : |Il| ≤ 1 / 2 ^ 55)
    (hI : |I - w| ≤ 1 / 2 ^ 52 * w) (hq : |q0 - Ih * I| ≤ 1 / 2 ^ 52 * w) (hP : P = q0 * Y)
    (h1 : |r1 - (Ih - P)| ≤ 1 / 2 ^ 53 * |Ih - P| + 1 / 2 ^ 1000)
    (h2 : |r - (r1 + Il)| ≤ 1 / 2 ^ 53 * |r1 + Il| + 1 / 2 ^ 1000)
    (h3 : |m - r * I| ≤ 1 / 2 ^ 53 * |r * I| + 1 / 2 ^ 1000) :
    |Ih - P| ≤ 1 / 2 ^ 50 ∧ |r| ≤ 1 / 2 ^ 48 ∧ |r * I| ≤ 1 / 2 ^ 47 * w ∧ |q0 + m - (Ih + Il) * w| ≤ 1 / 2 ^ 95 * w := by
  have w0 : 0 < w := by rw [hw]; positivity
  have hYw : Y * w = 1 := by rw [hw]; field_simp
  have q1 : |q0 - Ih * w| ≤ 1 / 2 ^ 51 * w := by
    rw [show q0 - Ih * w = (q0 - Ih * I) + Ih * (I - w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith only [i0] : 0 ≤ Ih)]
    have := mul_le_mul i1 hI (abs_nonneg _) (by norm_num)
    norm_num at this hq ⊢; linarith only [this, hq, w0]
  have p1 : |Ih - P| ≤ 1 / 2 ^ 51 := by
    have e : Ih - P = -((q0 - Ih * w) * Y) := by rw [hP, sub_mul, mul_assoc, mul_comm w, hYw]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hY]
    have := mul_le_mul_of_nonneg_right q1 hY.le
    rwa [mul_assoc, mul_comm w, hYw, mul_one] at this
  have r1' : |r1 - (Ih - P)| ≤ 1 / 2 ^ 103 := h1.trans (by norm_num at p1 ⊢; linarith only [p1])
  have r1a : |r1 + Il| ≤ 1 / 2 ^ 49 := by
    have a := abs_add_le (r1 - (Ih - P)) ((Ih - P) + Il)
    have b := abs_add_le (Ih - P) Il
    rw [show r1 - (Ih - P) + (Ih - P + Il) = r1 + Il by ring] at a
    norm_num at r1' p1 i2 ⊢; linarith only [a, b, r1', p1, i2]
  have r2' : |r - (r1 + Il)| ≤ 1 / 2 ^ 101 := h2.trans (by norm_num at r1a ⊢; linarith only [r1a])
  have ra : |r| ≤ 1 / 2 ^ 48 := by
    have := abs_le_of_sub r2'; norm_num at this r1a ⊢; linarith only [this, r1a]
  have Ia : |I| ≤ 2 * w := by
    have := abs_le_of_sub hI; rw [abs_of_pos w0] at this; norm_num at this; linarith only [this, w0]
  have rI : |r * I| ≤ 1 / 2 ^ 47 * w := by
    rw [abs_mul]; refine (mul_le_mul ra Ia (abs_nonneg _) (by positivity)).trans (le_of_eq ?_); ring
  refine ⟨p1.trans (by norm_num), ra, rI, ?_⟩
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw1 (by positivity)); norm_num
  have m1 : |m - r * I| ≤ 1 / 2 ^ 99 * w := by
    refine h3.trans ?_
    norm_num at rI hη ⊢; linarith only [rI, hη, w0]
  have r3 : |r * (I - w)| ≤ 1 / 2 ^ 100 * w := by
    rw [abs_mul]; refine (mul_le_mul ra hI (abs_nonneg _) (by positivity)).trans (le_of_eq ?_); ring
  have r4 : |(r - (Ih - P + Il)) * w| ≤ 1 / 2 ^ 100 * w := by
    rw [abs_mul, abs_of_pos w0]
    refine mul_le_mul_of_nonneg_right ?_ w0.le
    have := abs_add_le (r - (r1 + Il)) (r1 - (Ih - P))
    rw [show r - (r1 + Il) + (r1 - (Ih - P)) = r - (Ih - P + Il) by ring] at this
    norm_num at r1' r2' ⊢; linarith only [this, r1', r2']
  have eP : q0 = P * w := by rw [hP, mul_assoc, hYw, mul_one]
  rw [show q0 + m - (Ih + Il) * w = (m - r * I) + r * (I - w) + (r - (Ih - P + Il)) * w by rw [eP]; ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  norm_num at m1 r3 r4 ⊢
  linarith only [m1, r3, r4, w0]

/-- The rounded quotient. -/
private theorem tinyQ_spec {y : Binary64} (fy : Fin64 y) (h0 : 2 ^ (-484 : ℤ) ≤ val y) (h1 : val y ≤ 2 ^ (482 : ℤ)) :
    ∃ z : ℝ, Fin64 (tinyQ y) ∧ val (tinyQ y) = Model.roundAt fmt z ∧
      |z - 1 / Real.pi * (1 / val y)| ≤ 1 / 2 ^ 85 * (1 / val y) := by
  obtain ⟨f1, f2, i0, i1, i2, i3⟩ := ih_spec
  obtain ⟨g1, v1⟩ := wOne64_spec
  have hY : 0 < val y := lt_of_lt_of_le (two_zpow_pos _) h0
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / val y := ⟨_, rfl⟩
  have w1 : 1 / 2 ^ 482 ≤ w := by
    rw [hw]; refine one_div_le_one_div_of_le hY ?_; exact_mod_cast h1
  have w2 : w ≤ 2 ^ (484 : ℤ) := by
    rw [hw, div_le_iff₀ hY]
    have := mul_le_mul_of_nonneg_left h0 (two_zpow_pos 484).le
    rwa [← zpow_add₀ (by norm_num), show (484 + -484 : ℤ) = 0 by norm_num, zpow_zero] at this
  have w0 : 0 < w := by rw [hw]; positivity
  have big : ∀ {v : ℝ}, |v| ≤ 2 * w → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    refine (mul_le_mul_of_nonneg_left w2 (by norm_num)).trans ?_
    rw [show (2 : ℝ) * 2 ^ (484 : ℤ) = 2 ^ (485 : ℤ) by rw [show (485 : ℤ) = 1 + 484 by norm_num, zpow_add₀ (by norm_num), zpow_one]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w1 (by positivity)); norm_num
  -- the reciprocal
  have fI : Fin64 (d64 wOne64 / y) := div_fin g1 fy hY.ne' (big (by
    rw [v1, ← hw, abs_of_pos w0]; linarith only [w0]))
  have hI : |val (d64 wOne64 / y) - w| ≤ 1 / 2 ^ 52 * w := by
    rw [div_val fy fI, v1, ← hw]
    refine (err w).trans ?_
    rw [abs_of_pos w0]; norm_num at hη ⊢; linarith only [hη, w0]
  have aI := abs_le_of_sub hI
  rw [abs_of_pos w0] at aI
  -- the first quotient
  have hb : |val (d64 wIh) * val (d64 wOne64 / y)| ≤ 1 / 2 * w := by
    rw [abs_mul, abs_of_nonneg (by linarith only [i0])]
    refine (mul_le_mul i1 aI (abs_nonneg _) (by norm_num)).trans ?_
    norm_num; linarith only [w0]
  have fq : Fin64 (d64 wIh * (d64 wOne64 / y)) := mul_fin f1 fI (big (hb.trans (by linarith only [w0])))
  have hq : |val (d64 wIh * (d64 wOne64 / y)) - val (d64 wIh) * val (d64 wOne64 / y)| ≤ 1 / 2 ^ 52 * w := by
    rw [mul_val fq]; refine (err _).trans ?_
    norm_num at hη hb ⊢; linarith only [hη, hb, w0]
  unfold tinyQ
  generalize hI' : d64 wOne64 / y = I at *
  generalize hq' : d64 wIh * I = q0 at *
  -- its size
  have q1 : |val q0 - val (d64 wIh) * w| ≤ 1 / 2 ^ 51 * w := by
    rw [show val q0 - val (d64 wIh) * w = (val q0 - val (d64 wIh) * val I) + val (d64 wIh) * (val I - w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith only [i0] : 0 ≤ val (d64 wIh))]
    have := mul_le_mul i1 hI (abs_nonneg _) (by norm_num)
    norm_num at this hq ⊢; linarith only [this, hq, w0]
  have k0 := mul_le_mul_of_nonneg_right i0 w0.le
  have k1 := mul_le_mul_of_nonneg_right i1 w0.le
  have q2 : 3 / 10 * w ≤ val q0 ∧ val q0 ≤ 1 / 2 * w := by
    have := abs_le.1 q1; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, k0, k1, w0]
  have q3 : 0 < val q0 := by linarith only [q2.1, w0]
  have hYw : val y * w = 1 := by rw [hw]; field_simp
  have PY : 3 / 10 ≤ val q0 * val y ∧ val q0 * val y ≤ 1 / 2 := by
    have a := mul_le_mul_of_nonneg_right q2.1 hY.le
    have c := mul_le_mul_of_nonneg_right q2.2 hY.le
    rw [mul_assoc, mul_comm w, hYw, mul_one] at a c
    exact ⟨a, c⟩
  obtain ⟨fp, fe, ve⟩ := dkP_spec fq fy (by
      rw [abs_of_pos q3]; refine le_trans ?_ q2.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left w1 (by norm_num))
      norm_num) (by
      rw [abs_of_pos q3]; refine q2.2.trans ((mul_le_mul_of_nonneg_left w2 (by norm_num)).trans ?_)
      norm_num) (by rw [abs_of_pos hY]; exact h0) (by
      rw [abs_of_pos hY]; exact h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by
      rw [abs_of_nonneg (by linarith only [PY.1])]; refine PY.2.trans ?_
      rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (one_le_pow₀ (by norm_num)))
  have ep := err (val q0 * val y)
  rw [← mul_val fp] at ep
  have ep' : |val (q0 * y) - val q0 * val y| ≤ 1 / 2 ^ 53 := by
    refine ep.trans ?_
    rw [abs_of_nonneg (by linarith only [PY.1])]; norm_num; linarith only [PY.2]
  have eP : |val (d64 wIh) - val q0 * val y| ≤ 1 / 2 ^ 51 := by
    have e : val (d64 wIh) - val q0 * val y = -((val q0 - val (d64 wIh) * w) * val y) := by
      rw [sub_mul, mul_assoc _ w, mul_comm w, hYw]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hY]
    have := mul_le_mul_of_nonneg_right q1 hY.le
    rwa [mul_assoc, mul_comm w, hYw, mul_one] at this
  generalize hp' : q0 * y = p at *
  -- the residue
  obtain ⟨fa, va⟩ := sub_sterb f1 fp (by have := abs_le.1 ep'; norm_num at this; linarith only [this.1, PY.1, i1]) (by
    have := abs_le.1 ep'; norm_num at this; linarith only [this.2, PY.2, i0]) (i1.trans (by norm_num))
  have e1 : val (d64 wIh - p) - val (dkP q0 y p) = val (d64 wIh) - val q0 * val y := by rw [va, ve]; ring
  obtain ⟨fb, vb⟩ := sub_ok fa fe (by rw [e1]; exact eP.trans (by norm_num))
  have hr1 := err (val (d64 wIh - p) - val (dkP q0 y p))
  rw [← vb, e1] at hr1
  have b1 := abs_le_of_sub hr1
  obtain ⟨fc, vc⟩ := add_ok fb f2 (by
    refine (abs_add_le _ _).trans ?_
    norm_num at b1 eP i2 ⊢; linarith only [b1, eP, i2])
  have hr2 := err (val (d64 wIh - p - dkP q0 y p) + val (d64 wIl))
  rw [← vc] at hr2
  generalize d64 wIh - p - dkP q0 y p + d64 wIl = r at *
  -- the correction
  have hrI := fun m h3 => quot (m := m) hY hw w1 i0 i1 i2 hI hq rfl hr1 hr2 h3
  have hrI0 := (hrI (val r * val I) (by rw [sub_self, abs_zero]; positivity)).2.2.1
  have fm : Fin64 (r * I) := mul_fin fc fI (big (hrI0.trans (by norm_num; linarith only [w0])))
  have hm := err (val r * val I)
  rw [← mul_val fm] at hm
  have H := (hrI _ hm).2.2.2
  refine ⟨val q0 + val (r * I), ?_, ?_, ?_⟩
  · refine add_fin fq fm (big ?_)
    have a := abs_le_of_sub H
    have b : |(val (d64 wIh) + val (d64 wIl)) * w| ≤ 1 * w := by
      rw [abs_mul, abs_of_pos w0]
      refine mul_le_mul_of_nonneg_right ?_ w0.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by linarith only [i0])]; norm_num at i2 ⊢; linarith only [i1, i2]
    norm_num at a b ⊢; linarith only [a, b, w0]
  · exact add_val (add_fin fq fm (big (by
      have a := abs_le_of_sub H
      have b : |(val (d64 wIh) + val (d64 wIl)) * w| ≤ 1 * w := by
        rw [abs_mul, abs_of_pos w0]
        refine mul_le_mul_of_nonneg_right ?_ w0.le
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith only [i0])]; norm_num at i2 ⊢; linarith only [i1, i2]
      norm_num at a b ⊢; linarith only [a, b, w0])))
  · rw [← hw]
    have a := mul_le_mul_of_nonneg_right i3 w0.le
    rw [← abs_of_pos w0, ← abs_mul, abs_of_pos w0] at a
    have c := abs_add_le (val q0 + val (r * I) - (val (d64 wIh) + val (d64 wIl)) * w)
      ((val (d64 wIh) + val (d64 wIl) - 1 / Real.pi) * w)
    rw [show val q0 + val (r * I) - (val (d64 wIh) + val (d64 wIl)) * w +
      (val (d64 wIh) + val (d64 wIl) - 1 / Real.pi) * w = val q0 + val (r * I) - 1 / Real.pi * w by ring] at c
    norm_num at H a c ⊢
    linarith only [H, a, c, w0]

/-- **The tiny arguments.** -/
theorem tinyP_spec {a : Binary64} (fa : Fin64 a) (h0 : 2 ^ (-1026 : ℤ) ≤ val a) (h1 : val a ≤ 2 ^ (-60 : ℤ)) :
    0 < cotpiR (val a) ∧ Close64 (tinyP a) (cotpiR (val a)) 0 := by
  obtain ⟨fS, vS⟩ := up_spec
  have hA : 0 < val a := lt_of_lt_of_le (two_zpow_pos _) h0
  have gy : OnGrid (val a * 2 ^ (542 : ℤ)) := by
    obtain ⟨n, e, hn, h2, h3⟩ := onGrid_val fa
    exact ⟨n, e + 542, by rw [hn, zpow_add₀ (by norm_num)]; ring, h2, by omega⟩
  have y1 : val a * 2 ^ (542 : ℤ) ≤ 2 ^ (482 : ℤ) := by
    have := mul_le_mul_of_nonneg_right h1 (two_zpow_pos 542).le
    rwa [← zpow_add₀ (by norm_num), show (-60 + 542 : ℤ) = 482 by norm_num] at this
  have y0 : 2 ^ (-484 : ℤ) ≤ val a * 2 ^ (542 : ℤ) := by
    have := mul_le_mul_of_nonneg_right h0 (two_zpow_pos 542).le
    rwa [← zpow_add₀ (by norm_num), show (-1026 + 542 : ℤ) = -484 by norm_num] at this
  have fy : Fin64 (a * d64 wUp) := mul_fin fa fS (by
    rw [vS, abs_of_nonneg (mul_nonneg hA.le (two_zpow_pos _).le)]
    exact y1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vy : val (a * d64 wUp) = val a * 2 ^ (542 : ℤ) := by
    rw [mul_val fy, vS]; exact roundAt_of_onGrid gy
  obtain ⟨z, fq, vq, hz⟩ := tinyQ_spec fy (by rw [vy]; exact y0) (by rw [vy]; exact y1)
  rw [vy] at hz
  have hp := Real.pi_pos
  -- the value
  have ut : Real.pi * val a ≤ 1 / 2 ^ 58 := by
    have := mul_le_mul Real.pi_le_four h1 hA.le (by norm_num)
    refine this.trans ?_; norm_num
  have hc := cot_tiny (mul_pos hp hA) ut
  change |_ - cotpiR (val a)| ≤ _ at hc
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ (542 : ℤ) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  rw [← hS] at hz
  obtain ⟨V, hV⟩ : ∃ V, V = 1 / (Real.pi * val a) := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  rw [← hV] at hc
  have e1 : 1 / Real.pi * (1 / (val a * S)) = V / S := by rw [hV]; field_simp
  have e2 : 1 / (val a * S) = Real.pi * V / S := by rw [hV]; field_simp
  rw [e1, e2] at hz
  have hzS : |z * S - V| ≤ 1 / 2 ^ 80 * V := by
    have := mul_le_mul_of_nonneg_right hz S0.le
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, sub_mul, div_mul_cancel₀ _ S0.ne', mul_assoc,
      div_mul_cancel₀ _ S0.ne'] at this
    have k := mul_le_mul_of_nonneg_right Real.pi_le_four V0.le
    norm_num at this ⊢; linarith only [this, k, V0]
  have hc' := abs_le.1 hc
  have C0 : 1 / 2 * V ≤ cotpiR (val a) := by norm_num at hc'; linarith only [hc'.2, V0]
  have C1 : 0 < cotpiR (val a) := by linarith only [C0, V0]
  have hzC : |z * S - cotpiR (val a)| ≤ 1 / 2 ^ 75 * cotpiR (val a) := by
    have := abs_sub_le (z * S) V (cotpiR (val a))
    norm_num at hzS hc C0 ⊢; linarith only [this, hzS, hc, C0, V0]
  refine ⟨C1, ?_⟩
  -- the size of `z`
  have V1 : 1 ≤ V := by
    rw [hV, le_div_iff₀ (mul_pos hp hA), one_mul]; exact ut.trans (by norm_num)
  have z1 : 1 / 2 ≤ z * S := by have := abs_le.1 hzS; norm_num at this; linarith only [this.1, V1]
  have zpos : 0 < z := by
    by_contra h; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) S0.le; linarith only [this, z1]
  have z2 : (2 : ℝ) ^ (-543 : ℤ) ≤ z := by
    rw [hS] at z1
    have := mul_le_mul_of_nonneg_right z1 (two_zpow_pos (-542)).le
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show (542 + -542 : ℤ) = 0 by norm_num, zpow_zero, mul_one] at this
    refine le_trans (le_of_eq ?_) this
    rw [show (-543 : ℤ) = -1 + -542 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have rS : Model.roundAt fmt (z * S) = Model.roundAt fmt z * S := by
    rw [hS]
    refine roundAt_mul_two_zpow 542 ?_ ?_
    · rw [abs_of_pos zpos]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans z2
    · rw [← hS, abs_of_nonneg (by linarith only [z1])]
      refine le_trans ?_ z1
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have gS : OnGrid (Model.roundAt fmt z * S) := by rw [← rS]; exact onGrid_roundAt _
  have near : |Model.roundAt fmt z * S - cotpiR (val a)| ≤ ulp (cotpiR (val a)) := by
    rw [← rS]
    refine faithful (hzC.trans ?_)
    have := ulp_ge (cotpiR (val a))
    rw [abs_of_pos C1, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
    norm_num at this ⊢; linarith only [this, C1]
  have rpos : 0 < Model.roundAt fmt z * S := by
    refine mul_pos (lt_of_lt_of_le (two_zpow_pos (-543)) ?_) S0
    refine rn_ge ?_ z2
    exact ⟨1, -543, by simp, by norm_num, by norm_num⟩
  unfold tinyP
  rcases mul_ovf fq fS (by rw [vq, vS, ← hS]; exact rpos) with ⟨f, v⟩ | ⟨e, h⟩
  · refine Or.inl ⟨f, ?_⟩
    rw [v, vq, vS, ← hS, roundAt_of_onGrid gS, zpow_zero, one_mul]; exact near
  · refine Or.inr ⟨?_, ?_⟩
    · rw [e]; unfold infOf64; rw [ite_eq_right (not_lt.2 C1.le)]
    · rw [vq, vS, ← hS, posMax_eq] at h
      have := (abs_le.1 near).2
      rw [abs_of_pos C1, zpow_zero, one_mul, max64_def,
        show (2 : ℝ) ^ 1024 - 2 ^ 971 = 9007199254740991 * 2 ^ (971 : ℤ) by norm_num]
      linarith only [h, this]

end Mathri.Special.Cotpi.F64
