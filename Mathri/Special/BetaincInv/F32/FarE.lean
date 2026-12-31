/-
The residual by the fraction, `a ≥ 2`: `R` for `log p - log I`, and the fraction `P` for `I/D`.
-/
module

public import Mathri.Special.BetaincReg.F32.Pref
public import Mathri.Special.BetaincInv.F32.Eval
public import Mathri.Special.BetaincInv.FarR
import Mathri.Special.BetaincReg.F32.Out
import Mathri.Special.BetaincReg.Wt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32
open FloatLib.Numerics (betainc betainc_pos betainc_le_one)

/-- `log(V/(rt g1 fr)) - e`. -/
def farRF (g c d e : Bool) (A B R X Y D P V : Binary64) : Binary64 :=
  lg0F (V / (rF c d e A B R * gF c d e A B R * P)) - expF g c d e A B R X Y D

/-- What the lemmas on the fraction want. -/
structure FarIn (g c d e : Bool) (A B R X Y D : Binary64) (a b x : ℝ) : Prop where
  p : PaIn c d e A B R a b
  hX : Nr 1 X x
  hY : Nr 1 Y (1 - x)
  hD : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000
  x0 : 1 / 2 ^ 149 ≤ x
  x1 : x < 1
  y0 : 1 / 2 ^ 149 ≤ 1 - x
  g1 : g = true → c = true ∧ -(1 / 2) ≤ val (D * (cN 1 / A))
  g2 : g = false → c = true → val (D * (cN 1 / A)) ≤ -(1 / 2)
  a2 : 2 ≤ a
  ok : FarOk a b x

private theorem big' {z : ℝ} (h : |z| ≤ 2 ^ 400) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

section
variable {g c d e : Bool} {A B R X Y D V : Binary64} {a b x p : ℝ}

theorem FarIn.reg (h : FarIn g c d e A B R X Y D a b x) : Reg a b x := h.ok.reg h.a2 h.x1

/-- The exponent is a number, and below -124 the value is below every `p`. -/
theorem FarIn.expo (h : FarIn g c d e A B R X Y D a b x) : Fin64 (expF g c d e A B R X Y D) ∧
    (val (expF g c d e A B R X Y D) < -124 → betainc a b x ≤ 1 / 2 ^ 150) ∧
    (-124 ≤ val (expF g c d e A B R X Y D) → -125 ≤ sE c d e a b x ∧ |val (expF g c d e A B R X Y D) - sE c d e a b x| ≤ 3150000 / 2 ^ 52) := by
  have a0 : 0 < a := by linarith only [h.a2]
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.p.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have hE := fun {N : ℝ} (N0 : 0 ≤ N) (hN : -N ≤ sE c d e a b x) =>
    expF_near h.p.pA h.p.pB h.p.pR h.hX h.hY h.hD h.p.a0 h.p.a1 h.p.b0 h.p.b1 h.x0 h.x1 h.y0 h.p.f h.reg h.g1 h.g2 N0 hN
  refine ⟨(hE (N := max 0 (-sE c d e a b x)) (le_max_left _ _) (by linarith only [le_max_right 0 (-sE c d e a b x)])).1, fun hlt => ?_, fun hge => ?_⟩
  · refine expo_tiny a0 b0 xp h.x1 h.p.f h.reg ?_
    by_contra hh
    rw [not_le] at hh
    have := (abs_le.1 (hE (N := 123) (by norm_num) (by linarith only [hh])).2).1
    norm_num at this; linarith only [this, hh, hlt]
  · have hS : -125 ≤ sE c d e a b x := by
      by_contra hh
      rw [not_le] at hh
      have := (abs_le.1 (hE (N := -sE c d e a b x) (by linarith only [hh]) (by linarith only [])).2).2
      norm_num at this; linarith only [this, hh, hge]
    exact ⟨hS, (hE (N := 125) (by norm_num) hS).2.trans (by norm_num)⟩

/-- The fraction. -/
theorem FarIn.frac (h : FarIn g c d e A B R X Y D a b x) (f : Bool) (hS : -125 ≤ sE c d e a b x) :
    Nr 2300000 (loF f A B R X Y (-D)) (pn a b x 14 / qn a b x 14) ∧ Mid (pn a b x 14 / qn a b x 14) := by
  have a0 : 0 < a := by linarith only [h.a2]
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.p.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  obtain ⟨s1, -, -⟩ := expo_size a0 b0 xp h.x1 h.p.f h.reg (N := 125) (by norm_num) hS
  have hG : Grow a b x := by
    rcases h.reg with ⟨a8, b8, q⟩ | ⟨h8, q⟩
    · exact grow_A a8 b8 xp q
    · exact grow_own a0 b0 xp h8 q
  have hd : |(a + b) * x - a| ≤ 2 ^ 14 := s1.trans (by norm_num)
  have d3 := reg_d a0 b0 xp h.x1 h.reg
  refine loF_near (f := f) { A := h.p.pA, B := h.p.pB, R := h.p.pR, X := h.hX, Y := h.hY, L := ?_, a0 := h.p.a0, a1 := h.p.a1, b0 := h.p.b0, b1 := h.p.b1, x0 := h.x0, x1 := h.x1, y0 := h.y0, l := (by rw [abs_sub_comm]; exact hd), t := ?_ } hG
  · have e : |a - (a + b) * x| = |(a + b) * x - a| := abs_sub_comm _ _
    refine ⟨neg_fin h.hD.1, le_add_of_nonneg_right (by positivity), ?_⟩
    rw [val_neg h.hD.1, show -val D - (a - (a + b) * x) = -(val D - ((a + b) * x - a)) by ring, abs_neg, e]
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 2 ^ 60) := by norm_num
    have n := abs_nonneg ((a + b) * x - a)
    refine h.hD.2.trans ?_
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    norm_num at t ⊢; linarith only [t, n]
  · rcases h.reg with ⟨-, -, q⟩ | ⟨h8, -⟩
    · have k := (abs_le.1 s1).1
      norm_num at k q ⊢; linarith only [q, k]
    · rcases lt_or_ge a 8 with a8 | a8
      · have := mul_pos a0 xp
        norm_num; linarith only [d3, a8, this]
      · have b8 : b < 8 := by by_contra hh; exact h8 ⟨a8, not_lt.1 hh⟩
        have := mul_le_of_le_one_right b0.le h.x1.le
        norm_num; linarith only [this, b8]

/-- The truncation, small. -/
theorem FarIn.trunc (h : FarIn g c d e A B R X Y D a b x) : 0 < betainc a b x ∧ 0 < dn a b x ∧ betainc a b x ≤ 8 * dn a b x ∧
    |betainc a b x - ap a b x| ≤ 1 / 2 ^ 26 * betainc a b x ∧ Bnd a b x := by
  have a0 : 0 < a := by linarith only [h.a2]
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.p.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have I0 := betainc_pos a0 b0 xp h.x1.le
  have r := far_real h.a2 b0 xp h.x1 h.ok
  refine ⟨I0, dn_pos a0 b0 xp h.x1, ?_, ?_, r⟩
  · have := abs_nonneg (betainc a b x - ap a b x)
    unfold Bnd at r; norm_num at r; linarith only [r, this]
  · rcases h.reg with ⟨a8, b8, q⟩ | ⟨h8, q⟩
    · exact (acc_A a8 b8 xp h.x1 q).trans (mul_le_mul_of_nonneg_right (by norm_num) I0.le)
    · exact (cover a0 b0 xp h.x1 h8 q).1

/-- **The residual.** -/
theorem farRF_near (h : FarIn g c d e A B R X Y D a b x) (f : Bool) (hE : -124 ≤ val (expF g c d e A B R X Y D))
    (hV : Nr 1 V p) (p0 : 1 / 2 ^ 150 ≤ p) (p1 : p ≤ 1) :
    Fin64 (farRF g c d e A B R X Y D (loF f A B R X Y (-D)) V) ∧
    |val (farRF g c d e A B R X Y D (loF f A B R X Y (-D)) V) - (Real.log p - Real.log (ap a b x))| ≤ 7400000 / 2 ^ 52 ∧
      |Real.log p - Real.log (ap a b x)| ≤ 1200 := by
  have a0 : 0 < a := by linarith only [h.a2]
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.p.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have pp : 0 < p := lt_of_lt_of_le (by positivity) p0
  obtain ⟨fE, -, k⟩ := h.expo
  obtain ⟨hS, kE⟩ := k hE
  obtain ⟨nL, mL⟩ := h.frac f hS
  obtain ⟨I0, D0, -, tr, -⟩ := h.trunc
  have I1 := betainc_le_one a0 b0 xp.le h.x1.le
  obtain ⟨nG, bG⟩ := gF_near h.p
  obtain ⟨nT, bT⟩ := rF_near h.p
  have ed : dn a b x = √(rz c a * rz d b / rz e (a + b)) * (nz c a * nz d b / nz e (a + b)) * Real.exp (sE c d e a b x) := by
    rw [dn_kD h.p.f a0 b0 xp h.x1, kD]; ring
  have bK := bT.mul bG
  have m1 := nT.mul nG (bK.mid (by norm_num) (by norm_num)) (by norm_num)
  have lp := mL.pos
  have eA : ap a b x = √(rz c a * rz d b / rz e (a + b)) * (nz c a * nz d b / nz e (a + b)) * (pn a b x 14 / qn a b x 14) * Real.exp (sE c d e a b x) := by
    unfold ap; rw [ed]; ring
  have A1 : ap a b x ≤ 2 := by have := (abs_le.1 tr).1; norm_num at this; linarith only [this, I1]
  have A0 : 1 / 2 ^ 130 * dn a b x ≤ ap a b x := by
    have t := (abs_le.1 tr).2
    have s := dn_le a0 b0 xp h.x1
    have s2 := s.trans (mul_le_mul_of_nonneg_right h.p.a1 I0.le)
    norm_num at t s2 ⊢; linarith only [t, s2, I0]
  have L0 : 1 / 2 ^ 130 ≤ pn a b x 14 / qn a b x 14 := by
    unfold ap at A0; rw [mul_comm] at A0; exact le_of_mul_le_mul_left A0 D0
  generalize pn a b x 14 / qn a b x 14 = l at *
  generalize √(rz c a * rz d b / rz e (a + b)) * (nz c a * nz d b / nz e (a + b)) = k at *
  have k0 := bK.pos
  have ex : Real.exp (-(sE c d e a b x)) ≤ 2 ^ 182 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 182 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_pow]; push_cast; linarith only [Real.log_two_gt_d9, hS]
  have kl : k * l ≤ 2 ^ 183 := by
    have e1 : k * l = ap a b x * Real.exp (-(sE c d e a b x)) := by
      rw [eA, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [e1]
    exact (mul_le_mul A1 ex (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have kl0 : 1 / 2 ^ 676 ≤ k * l := by
    refine le_trans ?_ (mul_le_mul bK.1 L0 (by positivity) k0.le); norm_num
  have klp : 0 < k * l := mul_pos k0 lp
  have m2 := m1.mul nL (mid_of (n := 676) (by norm_num) kl0 (kl.trans (by norm_num))) (by norm_num)
  have q0 : 1 / 2 ^ 333 ≤ p / (k * l) := by
    rw [le_div_iff₀ klp]
    refine (mul_le_mul_of_nonneg_left kl (by positivity)).trans (le_trans (by norm_num) p0)
  have q1 : p / (k * l) ≤ 2 ^ 676 := by
    rw [div_le_iff₀ klp]
    have := mul_le_mul_of_nonneg_left kl0 (by positivity : (0 : ℝ) ≤ 2 ^ 676)
    rw [mul_one_div_cancel (by positivity)] at this
    exact p1.trans this
  have m3 := Ab.div hV m2 klp (mid_of (n := 676) (by norm_num) (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) q0) q1) (by norm_num)
  have qp : 0 < p / (k * l) := div_pos pp klp
  obtain ⟨y0, lr⟩ := log_rel (e := 3872900 / 2 ^ 52) qp (m3.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) qp.le)) (by norm_num)
  unfold farRF
  set Z := V / (rF c d e A B R * gF c d e A B R * loF f A B R X Y (-D)) with hZ
  have z4 : 1 / 2 ^ 400 ≤ val Z := by
    have t := (abs_le.1 m3.2.2).1
    have s : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 * (1 / 2 ^ 333) := by norm_num
    have s2 : ((1 + (20 + (3 * 2 ^ 19 + 8) + 1 + 2300000 + 1) + 1 : ℕ) : ℝ) / 2 ^ 52 ≤ 1 / 2 := by norm_num
    have := mul_le_mul_of_nonneg_right s2 qp.le
    generalize (1 : ℝ) / 2 ^ 400 = z at *
    generalize (1 : ℝ) / 2 ^ 333 = z' at *
    linarith only [t, s, this, q0]
  obtain ⟨fl, kl', bl⟩ := lg0F_near m3.1 z4
  have el : Real.log (p / (k * l)) = Real.log p - Real.log (ap a b x) + sE c d e a b x := by
    rw [eA, Real.log_div pp.ne' klp.ne', Real.log_mul klp.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [el] at lr
  -- the size of the logarithm
  have b2 : -505 ≤ Real.log (p / (k * l)) := by
    have := Real.log_le_log (by positivity) q0
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, Real.log_two_lt_d9]
  have b3 : Real.log (p / (k * l)) ≤ 500 := by
    have := Real.log_le_log qp q1
    rw [Real.log_pow] at this
    push_cast at this; linarith only [this, Real.log_two_lt_d9]
  rw [el] at b2 b3
  generalize Real.log p - Real.log (ap a b x) = u at *
  have t70 : (21 / 10 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 52 := by
    have : (2 : ℝ) ^ 1070 = 2 ^ 1000 * 2 ^ 70 := by rw [← pow_add]
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have bl' : |Real.log (val Z)| ≤ 506 := by
    rw [abs_le]; have := abs_le.1 lr; norm_num at this; constructor <;> linarith only [this.1, this.2, b2, b3]
  have e1 : |val (lg0F Z) - (u + sE c d e a b x)| ≤ 4013000 / 2 ^ 52 := by
    have t := abs_sub_le (val (lg0F Z)) (Real.log (val Z)) (u + sE c d e a b x)
    generalize (21 / 10 : ℝ) / 2 ^ 1070 = z at *
    norm_num at lr kl' t70 ⊢; linarith only [t, lr, kl', t70, bl']
  have e2 : |val (lg0F Z) - val (expF g c d e A B R X Y D) - u| ≤ 7163000 / 2 ^ 52 := by
    have t := abs_sub (val (lg0F Z) - (u + sE c d e a b x)) (val (expF g c d e A B R X Y D) - sE c d e a b x)
    rw [show val (lg0F Z) - (u + sE c d e a b x) - (val (expF g c d e A B R X Y D) - sE c d e a b x) =
      val (lg0F Z) - val (expF g c d e A B R X Y D) - u by ring] at t
    norm_num at e1 kE ⊢; linarith only [t, e1, kE]
  have s6 : sE c d e a b x ≤ 510 + 180 := by
    have k3 : dn a b x ≤ 2 ^ 128 * betainc a b x := (dn_le a0 b0 xp h.x1).trans (mul_le_mul_of_nonneg_right h.p.a1 I0.le)
    rw [ed] at k3
    have k4 : 1 / 2 ^ 546 * Real.exp (sE c d e a b x) ≤ 2 ^ 128 := (mul_le_mul_of_nonneg_right (le_trans (by norm_num) bK.1) (Real.exp_pos _).le).trans
      (k3.trans (mul_le_of_le_one_right (by positivity) I1))
    have k5 : Real.exp (sE c d e a b x) ≤ 2 ^ 674 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at k4; exact k4.trans (by norm_num)
    have := Real.log_le_log (Real.exp_pos _) k5
    rw [Real.log_exp, Real.log_pow] at this
    push_cast at this; linarith only [this, Real.log_two_lt_d9]
  have bu : |u| ≤ 1200 := by rw [abs_le]; constructor <;> linarith only [b2, b3, s6, hS]
  have fS := sub_fin fl fE (big' (by
    have := abs_sub_abs_le_abs_sub (val (lg0F Z) - val (expF g c d e A B R X Y D)) u
    refine le_trans ?_ (show (1201 : ℝ) ≤ 2 ^ 400 by norm_num)
    norm_num at e2; linarith only [this, e2, bu]))
  refine ⟨fS, ?_, bu⟩
  rw [sub_val fS]
  refine (roff e2).trans ?_
  have t70' : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 52 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1070 = z at *
  norm_num at t70' ⊢; linarith only [t70', bu]

/-- **The evaluation.** -/
theorem far_ev (h : FarIn g c d e A B R X Y D a b x) (f : Bool) (hE : -124 ≤ val (expF g c d e A B R X Y D))
    (hV : Nr 1 V p) (p0 : 1 / 2 ^ 150 ≤ p) (p1 : p ≤ 1) :
    Ev (farRF g c d e A B R X Y D (loF f A B R X Y (-D)) V * loF f A B R X Y (-D)) (cN 1 / loF f A B R X Y (-D))
      (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x) := by
  obtain ⟨fR, kR, bu⟩ := farRF_near h f hE hV p0 p1
  obtain ⟨nL, mL⟩ := h.frac f (h.expo.2.2 hE).1
  obtain ⟨I0, D0, I8, tr, bn⟩ := h.trunc
  have a0 : 0 < a := by linarith only [h.a2]
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) h.p.b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h.x0
  have J0 : 1 / 2 ^ 140 ≤ betainc a b x / dn a b x := by
    rw [le_div_iff₀ D0]
    have s := (dn_le a0 b0 xp h.x1).trans (mul_le_mul_of_nonneg_right h.p.a1 I0.le)
    norm_num at s ⊢; linarith only [s, I0]
  have J1 : betainc a b x / dn a b x ≤ 8 := by rw [div_le_iff₀ D0]; exact I8
  have Jp : 0 < betainc a b x / dn a b x := div_pos I0 D0
  have eJ : dn a b x / betainc a b x = 1 / (betainc a b x / dn a b x) := by rw [one_div_div]
  have el : pn a b x 14 / qn a b x 14 = ap a b x / dn a b x := by unfold ap; field_simp
  set τ := |betainc a b x - ap a b x| with hτ
  have τ0 : 0 ≤ τ := abs_nonneg _
  have tr' : |ap a b x - betainc a b x| ≤ τ / betainc a b x * betainc a b x := by rw [div_mul_cancel₀ _ I0.ne', hτ, abs_sub_comm]
  have e1 : τ / betainc a b x ≤ 1 / 2 ^ 26 := by rw [div_le_iff₀ I0]; exact tr
  obtain ⟨-, lr⟩ := log_rel I0 tr' (e1.trans (by norm_num))
  rw [eJ]
  generalize loF f A B R X Y (-D) = P at *
  refine ev_of (ρ := 7400000 / 2 ^ 52 + (1 + 1 / 2 ^ 19) * (τ / betainc a b x)) fR ?_ nL.1 ?_ J0 (J1.trans (by norm_num)) ?_ ?_ ?_
  · have t := abs_add_le (val (farRF g c d e A B R X Y D P V) - (Real.log p - Real.log (ap a b x)))
      (-(Real.log (ap a b x) - Real.log (betainc a b x)))
    rw [abs_neg, show val (farRF g c d e A B R X Y D P V) - (Real.log p - Real.log (ap a b x)) +
      -(Real.log (ap a b x) - Real.log (betainc a b x)) = val (farRF g c d e A B R X Y D P V) -
        (Real.log p - Real.log (betainc a b x)) + 2 * (Real.log (betainc a b x) - Real.log (betainc a b x)) by ring, sub_self, mul_zero, add_zero] at t
    linarith only [t, kR, lr]
  · have t := abs_sub_le (val P) (pn a b x 14 / qn a b x 14) (betainc a b x / dn a b x)
    have k := nL.2.2
    have t2 : |ap a b x / dn a b x - betainc a b x / dn a b x| ≤ 1 / 2 ^ 26 * (betainc a b x / dn a b x) := by
      rw [← sub_div, abs_div, abs_of_pos D0, abs_sub_comm, ← mul_div_assoc]; exact div_le_div_of_nonneg_right tr D0.le
    rw [el] at t k
    have t3 := (abs_le.1 t2).2
    norm_num at t k t2 t3 ⊢; linarith only [t, k, t2, t3, Jp]
  · have e2 : (7400000 / 2 ^ 52 + (1 + 1 / 2 ^ 19) * (τ / betainc a b x)) * (betainc a b x / dn a b x) =
        (7400000 / 2 ^ 52 * betainc a b x + (1 + 1 / 2 ^ 19) * τ) / dn a b x := by field_simp
    rw [e2, div_le_iff₀ D0]
    unfold Bnd at bn
    rw [← hτ] at bn
    norm_num at bn ⊢; linarith only [bn, τ0, D0, I0]
  · norm_num at e1 ⊢; linarith only [e1]
  · refine le_trans ?_ (show (1201 : ℝ) ≤ 2 ^ 200 by norm_num)
    have t := abs_add_le (Real.log p - Real.log (ap a b x)) (Real.log (ap a b x) - Real.log (betainc a b x))
    rw [sub_add_sub_cancel] at t
    norm_num at lr e1 ⊢; linarith only [t, bu, lr, e1]
end

end Mathri.Special.BetaincInv.F32
