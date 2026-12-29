/-
`Q = 1 - e^(-W)·(1 + m)` for `a ≤ 1`, `x ≤ 1`, `W < 1`, from the pieces of `SmallE` (`qH_near`).
-/
module

public import Mathri.Special.GammaInc.SmallH
public import Mathri.Special.GammaInc.SmallE
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `Q` for `W < 1`. -/
def qH (_b : Bool) (K : Ker64) (E El m1 m2 : Binary64) : Binary64 :=
  let k := K (-E)
  let q := scaleF (d64 4607182418800017408) k.2.2
  let T := k.1 * q
  let f := (k.2.1 + k.1 * (-El)) * q
  let d := t2s (d64 4607182418800017408) (-T)
  let u := em2 E El
  if E < d64 4571153621781053440 then combo (d64 4607182418800017408) u (u - E) E (SL.word 0) m1 m2 else combo T f f d.1 d.2 m1 m2

/-- From the pieces to `Q`. -/
theorem qIn_near {T f g hh ll m1 m2 : Binary64} {V φ γ ε ε' eA a M Q η μ : ℝ} (H : QIn V T f g hh ll φ γ ε ε') (f1 : Fin64 m1) (f2 : Fin64 m2) (V0 : 0 ≤ V) (V1 : V ≤ 1)
    (a0 : 1 / 2 ^ 460 ≤ a) (_a1 : a ≤ 1) (hm : |val m1 + val m2 - M| ≤ (η + 1 / 1000) / 2 ^ 53 * a) (hm2 : |val m2| ≤ 9 / 8 / 2 ^ 49 * a) (hm1 : |val m1| ≤ 1002 / 1000 * a)
    (hm1' : |val m1| ≤ 3 / 4) (hA : |val (T * m1) - val T * val m1| ≤ eA) (eA1 : eA ≤ 1) (φ1 : φ ≤ 1) (γ1 : γ ≤ 101 / 100 / 2 ^ 8) (hμ : 102 / 100 / 2 ^ 8 * a ≤ μ) (μ1 : μ ≤ 1)
    (u3 : |val ll| ≤ μ) (u4 : 1 / 2 ^ 53 * |val hh - val (T * m1)| ≤ μ) (Q0 : 0 < Q) (_Q1 : Q ≤ 1) (hQ : |1 - V * (1 + M) - Q| ≤ (1 / 2 ^ 57 + 1 / 2 ^ 60) * a)
    (hB : (η * V + 3 / 20) * a + 2 ^ 53 * (1001 / 1000 * eA) + 2 ^ 53 * (1001 / 1000 * ε + 1005 / 1000 * (ε' * a)) + 201 / 100 * φ + 16 * μ + 101 / 100 * Q ≤ 8 * Q) :
    Close64 (combo T f g hh ll m1 m2) Q 3 ∧ |val (combo T f g hh ll m1 m2) - Q| ≤ 8 / 2 ^ 53 * Q := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have γ0 := (abs_nonneg _).trans H.hg
  have ε0 := (abs_nonneg _).trans H.s
  have ε1 := (abs_nonneg _).trans H.t
  have φ0 := (abs_nonneg _).trans H.hf
  have eA0 := (abs_nonneg _).trans hA
  have μ0 : 1 / 2 ^ 900 ≤ μ := le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 102 / 100 / 2 ^ 8))) hμ
  have gm2 : |val g * val m2| ≤ 8 / 7 / 2 ^ 57 * a := by
    rw [abs_mul]; have := mul_le_mul (H.hg.trans γ1) hm2 (abs_nonneg _) (by positivity)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 / 2 ^ 8 * (9 / 8 / 2 ^ 49) ≤ 8 / 7 / 2 ^ 57) ap.le
    linarith only [this, n]
  obtain ⟨g1, g2⟩ := combo_near H.fT H.ff H.fg H.fh H.fl f1 f2 (H.T1.trans (by norm_num)) H.h1 (hm1'.trans (by norm_num)) hA eA1 H.hf φ1 (by
      rw [abs_mul]; have := mul_le_mul H.T1 hm2 (abs_nonneg _) (by norm_num)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1001 : ℝ) / 1000 * (9 / 8 / 2 ^ 49) ≤ 102 / 100 / 2 ^ 8) ap.le
      linarith only [this, n, hμ]) (by
      rw [abs_mul]; have := mul_le_mul (H.hg.trans γ1) hm1 (abs_nonneg _) (by positivity)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 / 2 ^ 8 * (1002 / 1000) ≤ 102 / 100 / 2 ^ 8) ap.le
      linarith only [this, n, hμ]) u3 u4 μ1 μ0
  have s := H.s
  have t := H.t
  have hg := H.hg
  clear H hA u3 u4
  generalize combo T f g hh ll m1 m2 = r at *
  set R := val hh + val ll - val T * val m1 - val T * val m2 - val g * val m1 - val f with hR
  have mm : |val m1 + val m2| ≤ 1003 / 1000 * a := (abs_add_le _ _).trans (by
    have n := mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) / 2 / 2 ^ 51 ≤ 1 / 1000) ap.le
    linarith only [hm1, hm2, n])
  -- `R` against `Q`
  have RQ : |R - Q| ≤ ε + 1003 / 1000 * (ε' * a) + 8 / 7 / 2 ^ 57 * a + V * ((η + 1 / 1000) / 2 ^ 53 * a) + (1 / 2 ^ 57 + 1 / 2 ^ 60) * a := by
    have k1 := abs_add_le (val hh + val ll - val f - (1 - V)) ((V - val T - val g) * (val m1 + val m2))
    have k2 := abs_add_le (val hh + val ll - val f - (1 - V) + (V - val T - val g) * (val m1 + val m2)) (val g * val m2)
    have k3 := abs_add_le (-(V * (val m1 + val m2 - M))) (1 - V * (1 + M) - Q)
    have k4 := abs_add_le (val hh + val ll - val f - (1 - V) + (V - val T - val g) * (val m1 + val m2) + val g * val m2) (-(V * (val m1 + val m2 - M)) + (1 - V * (1 + M) - Q))
    rw [show val hh + val ll - val f - (1 - V) + (V - val T - val g) * (val m1 + val m2) + val g * val m2 + (-(V * (val m1 + val m2 - M)) + (1 - V * (1 + M) - Q)) = R - Q by
      rw [hR]; ring] at k4
    rw [abs_mul (V - val T - val g)] at k1
    rw [abs_neg, abs_mul V, abs_of_nonneg V0] at k3
    have j1 := mul_le_mul t mm (abs_nonneg _) ε1
    have j2 := mul_le_mul_of_nonneg_left hm V0
    linarith only [k1, k2, k3, k4, j1, j2, s, gm2, hQ]
  have RQ' := abs_le_of_sub RQ
  rw [abs_of_pos Q0] at RQ'
  have E1 : |val r - Q| ≤ 8 / 2 ^ 53 * Q := by
    have k := abs_sub_le (val r) R Q
    have c : (0 : ℝ) < 2 ^ 53 := by positivity
    refine le_of_mul_le_mul_left ?_ c
    have k' := mul_le_mul_of_nonneg_left k c.le
    have g2' := mul_le_mul_of_nonneg_left g2 c.le
    have r1 := mul_le_mul_of_nonneg_left RQ c.le
    have r2 := mul_le_mul_of_nonneg_left RQ' (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [k', g2', r1, r2, hB, ap, mul_nonneg V0 ap.le, mul_le_mul_of_nonneg_right V1 ap.le, ε0, mul_nonneg ε1 ap.le, eA0, φ0, μ0, Q0]
  refine ⟨Or.inl ⟨g1, E1.trans ?_⟩, E1⟩
  have u := ulp_ge Q
  rw [abs_of_pos Q0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  linarith only [u]

/-- **`Q` for `W < 1`.** -/
theorem qH_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El m1 m2 : Binary64} {W a x H P η : ℝ} (hE : ENear E El W) (E1 : val E ≤ 1) (a0 : 1 / 2 ^ 460 ≤ a) (a1 : a ≤ 1)
    (x0 : 0 < x) (x1 : x ≤ 1) (hW : W = -(a * Real.log x)) (f1 : Fin64 m1) (f2 : Fin64 m2) (hm : |val m1 + val m2 - a * H| ≤ (η + 1 / 1000) / 2 ^ 53 * a)
    (hm2 : |val m2| ≤ 9 / 8 / 2 ^ 49 * a) (hm1 : |val m1| ≤ 1002 / 1000 * a) (hm1' : |val m1| ≤ 3 / 4) (hP : |x ^ a * (1 + a * H) - P| ≤ 1 / 2 ^ 57 * (a * x ^ a) + 1 / 2 ^ 60 * a) (Q0 : 0 < 1 - P)
    (Q1 : 1 - P ≤ 1) (low : val E < 1 / 2 ^ 8 → (η * x ^ a + 229 / 1000) * a + 71 / 1000 * W ≤ 699 / 100 * (1 - P))
    (high : 1 / 2 ^ 8 ≤ val E → (η * x ^ a + 229 / 1000) * a + 101 / 100 * (x ^ a * |a * H|) + (19 / 10 + 22 / 10 * W) / 1024 * (1 + a) ≤ 699 / 100 * (1 - P)) (η0 : η ≤ 1000) :
    Close64 (qH b K E El m1 m2) (1 - P) 3 ∧ |val (qH b K E El m1 m2) - (1 - P)| ≤ 8 / 2 ^ 53 * (1 - P) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have W0 : 0 ≤ W := by
    rw [hW]; have := mul_nonneg ap.le (neg_nonneg.2 (Real.log_nonpos x0.le x1)); linarith only [this]
  have ex : Real.exp (-W) = x ^ a := by rw [hW, Real.rpow_def_of_pos x0]; ring_nf
  have V0 := Real.exp_pos (-W)
  have V1 : Real.exp (-W) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [W0])
  have h1' := abs_le.1 hE.hi
  have t : (1 : ℝ) / 2 ^ 980 ≤ 1 / 2 ^ 500 * a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 500))
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * a := le_trans (by norm_num) t
  have hQ : |1 - Real.exp (-W) * (1 + a * H) - (1 - P)| ≤ (1 / 2 ^ 57 + 1 / 2 ^ 60) * a := by
    rw [show 1 - Real.exp (-W) * (1 + a * H) - (1 - P) = -(Real.exp (-W) * (1 + a * H) - P) by ring, abs_neg, ex]
    rw [ex] at V1
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ap.le V1) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 57)
    linarith only [hP, this]
  rw [← ex] at high low
  obtain ⟨fc, vc⟩ : Fin64 (d64 4571153621781053440) ∧ val (d64 4571153621781053440) = 1 / 2 ^ 8 := by
    have := of_decodes (w := 4571153621781053440) (q := 1 / 2 ^ 8) (by decide +kernel); push_cast at this; exact this
  unfold qH
  simp only
  by_cases h : E < d64 4571153621781053440
  · rw [ite_eq_left h]
    rw [lt_iff hE.fE fc, vc] at h
    have q := qLow hE W0 h.le
    have W1 : W ≤ 1001 / 1000 / 2 ^ 8 := by linarith only [h1'.1, h, W0]
    have e0 : |val E| ≤ 1001 / 1000 * W := by rw [abs_of_nonneg (by linarith only [h1'.1, W0])]; linarith only [h1'.2, W0]
    have T1 : val (d64 4607182418800017408 * m1) = val m1 ∧ val (d64 4607182418800017408) = 1 := by
      obtain ⟨fo, vo⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
        have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this
      obtain ⟨-, v, -⟩ := op_mul fo f1 (by rw [vo, one_mul]; exact hm1'.trans (by norm_num))
      exact ⟨by rw [v, vo, one_mul]; exact roundAt_of_onGrid (onGrid_val f1), vo⟩
    have Wa := mul_le_mul_of_nonneg_right W1 ap.le
    have a500 := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 53 * (4 * (1 / 2 ^ 500)) ≤ 1 / 10000) ap.le
    refine qIn_near q f1 f2 V0.le V1 a0 a1 hm hm2 hm1 hm1' (eA := 0) (by rw [T1.1, T1.2, one_mul, sub_self, abs_zero]) zero_le_one ?_ le_rfl
      (μ := 102 / 100 / 2 ^ 8 * a + 1 / 2 ^ 52 * W) (by linarith only [W0]) ?_ ?_ ?_ Q0 Q1 hQ ?_
    · have n : (103 : ℝ) / 100 / 2 ^ 9 * (1001 / 1000 / 2 ^ 8) + 1 / 2 ^ 980 ≤ 1 := by norm_num
      linarith only [W1, n]
    · linarith only [W1, a1, W0]
    · have : val (SL.word 0) = 0 := by have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2; exact_mod_cast this
      rw [this, abs_zero]; positivity
    · rw [T1.1]; have := abs_sub (val E) (val m1); linarith only [this, e0, hm1, W0, ap]
    · have l := low h
      have aa := mul_le_of_le_one_right ap.le a1
      linarith only [l, t, Wa, a500, W0, ap, aa, Q0]
  · rw [ite_eq_right h]
    rw [lt_iff hE.fE fc, vc, not_lt] at h
    have W1 : W ≤ 101 / 100 := by linarith only [h1'.1, E1, W0]
    have q := qMid b hK hE W0 (W1.trans (by norm_num))
    simp only at q
    have hT := q.T1
    have hTV : |val ((K (-E)).1 * scaleF (d64 4607182418800017408) (K (-E)).2.2)| ≤ Real.exp (-W) + 1 / 2 ^ 11 := by
      have k := abs_sub (Real.exp (-W) - val ((K (-E)).1 * scaleF (d64 4607182418800017408) (K (-E)).2.2) - val (((K (-E)).2.1 + (K (-E)).1 * -El) * scaleF (d64 4607182418800017408) (K (-E)).2.2))
        (Real.exp (-W) - val (((K (-E)).2.1 + (K (-E)).1 * -El) * scaleF (d64 4607182418800017408) (K (-E)).2.2))
      have k2 := abs_sub (Real.exp (-W)) (val (((K (-E)).2.1 + (K (-E)).1 * -El) * scaleF (d64 4607182418800017408) (K (-E)).2.2))
      rw [show ∀ u v w : ℝ, u - v - w - (u - w) = -v from fun u v w => by ring, abs_neg] at k
      rw [abs_of_pos V0] at k2
      have n : (13 / 10 + 21 / 10 * (101 / 100) : ℝ) / 2 ^ 63 + 101 / 100 / 2 ^ 12 ≤ 1 / 2 ^ 11 := by norm_num
      linarith only [k, k2, q.t, q.hf, n, W1]
    have hA := (op_mul q.fT f1 (by
      rw [abs_mul]; exact (mul_le_mul hT hm1' (abs_nonneg _) (by norm_num)).trans (by norm_num))).2.2
    generalize (K (-E)).1 * scaleF (d64 4607182418800017408) (K (-E)).2.2 = T at *
    generalize ((K (-E)).2.1 + (K (-E)).1 * -El) * scaleF (d64 4607182418800017408) (K (-E)).2.2 = f at *
    generalize (t2s (d64 4607182418800017408) (-T)).1 = d1 at *
    generalize (t2s (d64 4607182418800017408) (-T)).2 = d2 at *
    have mM : |val m1| ≤ |a * H| + 1 / 2 ^ 41 * a := by
      have k := abs_add_le (val m1 + val m2 - a * H) (a * H)
      have k2 := abs_sub (val m1 + val m2) (val m2)
      rw [sub_add_cancel] at k
      rw [add_sub_cancel_right] at k2
      have e : (η + 1 / 1000) / 2 ^ 53 * a ≤ 1001 / 2 ^ 53 * a := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [η0]) (by positivity)) ap.le
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1001 : ℝ) / 2 ^ 53 + 9 / 8 / 2 ^ 49 ≤ 1 / 2 ^ 41) ap.le
      linarith only [k, k2, hm, hm2, e, n]
    have TM : |val T * val m1| ≤ Real.exp (-W) * |a * H| + 1 / 1000 * a := by
      rw [abs_mul]
      have k := mul_le_mul_of_nonneg_right hTV (abs_nonneg (val m1))
      have k2 := mul_le_mul_of_nonneg_left mM V0.le
      have k3 := mul_le_mul_of_nonneg_right V1 (by positivity : 0 ≤ 1 / 2 ^ 41 * a)
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 11 * (1002 / 1000) + 1 / 2 ^ 41 ≤ 1 / 1000) ap.le
      linarith only [k, k2, k3, n, hm1]
    have TM1 : |val T * val m1| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hT hm1' (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have a500 := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 53 * (4 * (1 / 2 ^ 500)) ≤ 1 / 10000) ap.le
    have n50 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 10000 / 1024 / 16 := by norm_num
    refine qIn_near q f1 f2 V0.le V1 a0 a1 hm hm2 hm1 hm1' (eA := 1 / 2 ^ 53 * (Real.exp (-W) * |a * H| + 1 / 1000 * a) + 1 / 2 ^ 1000) ?_ ?_ (by norm_num) (by norm_num)
      (μ := 102 / 100 / 2 ^ 8 * a + 1 / 2 ^ 50) (le_add_of_nonneg_right (by positivity)) ?_ ?_ ?_ Q0 Q1 hQ ?_
    · linarith only [hA, TM]
    · have k := mul_le_mul_of_nonneg_left (show Real.exp (-W) * |a * H| ≤ 1000 by
        have h1 := high h
        have := mul_nonneg V0.le (abs_nonneg (a * H))
        have hη := (abs_nonneg _).trans hm
        have e : (η + 1 / 1000) / 2 ^ 53 * a = (η + 1 / 1000) * a / 2 ^ 53 := by ring
        rw [e] at hη
        have e2 := mul_nonneg hη (by positivity : (0 : ℝ) ≤ 2 ^ 53)
        rw [div_mul_cancel₀ _ (by positivity)] at e2
        have p := mul_nonneg (by positivity : 0 ≤ (19 / 10 + 22 / 10 * W) / 1024) (by linarith only [ap] : 0 ≤ 1 + a)
        linarith only [h1, this, mul_nonneg V0.le e2, mul_le_mul_of_nonneg_right V1 ap.le, Q1, ap, p]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have n : (1 : ℝ) / 2 ^ 53 * 1000 + 1 / 2 ^ 53 * (1 / 1000) + 1 / 2 ^ 1000 ≤ 1 := by norm_num
      linarith only [k, n, a1]
    · linarith only [a1, n50]
    · have := q.l1; have n : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 50 := by norm_num
      linarith only [this, n, ap]
    · have k := abs_sub (val d1) (val (T * m1))
      have k2 := abs_le_of_sub hA
      have n : (1 : ℝ) / 2 ^ 53 * (2 + (1 + (1 / 2 ^ 53 * 1 + 1 / 2 ^ 1000))) ≤ 1 / 2 ^ 50 := by norm_num
      linarith only [k, k2, q.h1, TM1, n, ap]
    · have l := high h
      have Wa := mul_le_mul_of_nonneg_right W1 ap.le
      have p0 := mul_nonneg V0.le (abs_nonneg (a * H))
      have p1 := mul_nonneg W0 ap.le
      linarith only [l, t2, a500, W0, ap, Q0, n50, p0, p1]

end Mathri.Special.GammaInc
