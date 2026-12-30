/-
The product of the amplitude, down to `2^-530`, and the sum: `osY_ok`.
-/
module

public import Mathri.Special.BesselN.F64.Run
import Mathri.Special.BesselN.F64.OsAmp
import Mathri.Special.BesselN.F64.PairErr
import Mathri.Special.GammaInc.MulTiny
import Mathri.F64.TwoProdTiny
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- The error of a product `a·w` against `a`, whatever `w`. -/
private theorem mulE_amp (b : Bool) {a w : Binary64} (fa : Fin64 a) (fw : Fin64 w) (a0 : 1 / 2 ^ 531 ≤ |val a|) (a1 : |val a| ≤ 1 / 2) (w1 : |val w| ≤ 11 / 10) :
    Fin64 (mulE b a w (a * w)) ∧ |val (mulE b a w (a * w)) - (val a * val w - val (a * w))| ≤ |val a| / 2 ^ 100 := by
  have ap : 0 < |val a| := lt_of_lt_of_le (by positivity) a0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * |val a| := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity))
  have k : |val a * val w| ≤ 11 / 10 * |val a| := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left w1 ap.le; linarith only [this]
  have big : (1 : ℝ) ≤ 2 ^ 900 ∧ (1 : ℝ) ≤ 2 ^ 1000 := ⟨one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  obtain ⟨fp, -, ep⟩ := op_mul fa fw (by linarith only [k, a1, big.2])
  cases b
  · have z : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by norm_num
    rcases le_or_gt |val a| ((2 : ℝ) ^ (-484 : ℤ)) with c | c
    · obtain ⟨-, f, e⟩ := dkP_tiny fa fw c (w1.trans (by norm_num))
      exact ⟨f, e.trans (le_trans (by norm_num) (div_le_div_of_nonneg_right a0 (by positivity)))⟩
    rcases le_or_gt (1 / 2 ^ 400) |val w| with d | d
    · have q := mul_le_mul c.le d (by positivity) ap.le
      rw [← abs_mul] at q
      obtain ⟨f, e⟩ := mulE_rel false fa fw (le_trans (by norm_num) a0) (by linarith only [a1, big.1]) (le_trans (by norm_num) d) (by linarith only [w1, big.1])
        (le_trans (by norm_num) q) (by linarith only [k, a1, big.1])
      exact ⟨f, e.trans (by linarith only [k, t, ap, (by norm_num : (1 : ℝ) / 2 ^ 999 = 2 * (1 / 2 ^ 1000))])⟩
    · have hw : Fin64 (dkH w) ∧ |val (dkH w)| ≤ 2 * (1 / 2 ^ 400) := by
        rcases lt_or_ge |val w| ((2 : ℝ) ^ (-484 : ℤ)) with s | s
        · have := GammaInc.dkH_tiny fw s; exact ⟨this.1, this.2.trans (by norm_num)⟩
        · have := GammaInc.dkH_le fw s (by linarith only [d, (by norm_num : (1 : ℝ) / 2 ^ 400 ≤ 1)]); exact ⟨this.1, this.2.trans (by linarith only [d])⟩
      have ha := GammaInc.dkH_le fa c.le (a1.trans (by norm_num))
      obtain ⟨f, e⟩ := GammaInc.dkP_tiny (c := 2 * |val a|) (β := 1 / 2 ^ 400) fa fw ⟨ha.1, by rw [one_mul]; exact ha.2⟩ hw (by linarith only [ap]) (by rw [one_mul]; exact d.le)
        (by linarith only [a1]) (by norm_num) (by rw [z] at c; have := mul_le_mul_of_nonneg_right c.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400); refine le_trans (by norm_num) (this.trans ?_)
                                                  linarith only [mul_pos ap (by positivity : (0 : ℝ) < 1 / 2 ^ 400)]) (by positivity) (by positivity)
      refine ⟨f, (abs_sub _ _).trans ?_⟩
      have k2 : |val a * val w| ≤ 1 / 2 ^ 400 * |val a| := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left d.le ap.le; linarith only [this]
      rw [abs_sub_comm] at ep
      have n := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 9 * (2 / 2 ^ 400) + 2 / 2 ^ 400 ≤ 1 / 2 ^ 100) ap.le
      linarith only [e, ep, k2, t, n, ap]
  · have e1 : val a * val w + val (-(a * w)) = -(val (a * w) - val a * val w) := by rw [val_neg fp]; ring
    have q : |val a * val w + val (-(a * w))| ≤ 1 / 2 ^ 53 * |val a * val w| + 1 / 2 ^ 1000 := by rw [e1, abs_neg]; exact ep
    obtain ⟨f, v⟩ := GammaInc.fma_wide fa fw (neg_fin fp) (q.trans (by linarith only [k, a1, big.2, t, ap]))
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma a w (-(a * w))) - _| ≤ _
    rw [show val a * val w - val (a * w) = val a * val w + val (-(a * w)) by rw [val_neg fp]; ring]
    linarith only [v, q, k, t, ap]

/-- The result, before the last rounding `z`. -/
def osY (b : Bool) (a w : Binary64 × Binary64) : Binary64 := (pmul b a w).1 + (pmul b a w).2

theorem osY_ok (b : Bool) {a w : Binary64 × Binary64} {A : ℝ} (f1 : Fin64 a.1) (f2 : Fin64 a.2) (g1 : Fin64 w.1) (g2 : Fin64 w.2) (A0 : 1 / 2 ^ 530 ≤ A) (A1 : A ≤ 1 / 4)
    (a1 : |val a.1 - A| ≤ A / 2 ^ 46) (a2 : |val a.2| ≤ A / 2 ^ 45) (a3 : |val a.1 + val a.2 - A| ≤ A / 2 ^ 88) (w1 : |val w.1| ≤ 11 / 10) (w2 : |val w.2| ≤ 1 / 2 ^ 52) :
    Fin64 (osY b a w) ∧ ∃ z, val (osY b a w) = Model.roundAt fmt z ∧ |z - A * (val w.1 + val w.2)| ≤ A / 2 ^ 80 := by
  have p : 0 < A := lt_of_lt_of_le (by positivity) A0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * A := le_trans (by norm_num) (mul_le_mul_of_nonneg_left A0 (by positivity))
  have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have a1' := abs_le.1 a1
  have ap : 0 < val a.1 := by linarith only [a1'.1, p]
  have aa : |val a.1| = val a.1 := abs_of_pos ap
  have au : |val a.1| ≤ 11 / 10 * A := by rw [aa]; linarith only [a1'.2, p]
  obtain ⟨fE, eE⟩ := mulE_amp b f1 g1 (by rw [aa]; linarith only [a1'.1, A0, p, (by norm_num : (1 : ℝ) / 2 ^ 531 = 1 / 2 * (1 / 2 ^ 530))]) (by linarith only [au, A1]) w1
  have k0 := mul_le' au w1
  obtain ⟨fP, -, eP⟩ := op_mul f1 g1 (k0.trans (by linarith only [A1, big]))
  have k1 := mul_le' au w2
  obtain ⟨h1, -, e1⟩ := op_mul f1 g2 (k1.trans (by linarith only [A1, big]))
  have k2 := mul_le' a2 w1
  obtain ⟨h2, -, e2⟩ := op_mul f2 g1 (k2.trans (by linarith only [A1, big]))
  have k0' := abs_le.1 k0; have k1' := abs_le.1 k1; have k2' := abs_le.1 k2
  have e1 : |val (a.1 * w.2) - val a.1 * val w.2| ≤ A / 2 ^ 90 := e1.trans (by linarith only [k1, t, p])
  have e2 : |val (a.2 * w.1) - val a.2 * val w.1| ≤ A / 2 ^ 90 := e2.trans (by linarith only [k2, t, p])
  have eP : |val (a.1 * w.1) - val a.1 * val w.1| ≤ A / 2 ^ 52 := eP.trans (by linarith only [k0, t, p])
  have eE : |val (mulE b a.1 w.1 (a.1 * w.1)) - (val a.1 * val w.1 - val (a.1 * w.1))| ≤ A / 2 ^ 90 := eE.trans (by linarith only [au, p])
  have e1' := abs_le.1 e1; have e2' := abs_le.1 e2; have eP' := abs_le.1 eP; have eE' := abs_le.1 eE
  have k3 : |val (a.1 * w.2) + val (a.2 * w.1)| ≤ A / 2 ^ 44 := by rw [abs_le]; constructor <;> linarith only [e1'.1, e1'.2, e2'.1, e2'.2, k1'.1, k1'.2, k2'.1, k2'.2, p]
  obtain ⟨h3, -, e3⟩ := op_add h1 h2 (k3.trans (by linarith only [A1, big]))
  have e3 : |val (a.1 * w.2 + a.2 * w.1) - (val (a.1 * w.2) + val (a.2 * w.1))| ≤ A / 2 ^ 90 := e3.trans (by linarith only [k3, t, p])
  have e3' := abs_le.1 e3; have k3' := abs_le.1 k3
  have k4 : |val (mulE b a.1 w.1 (a.1 * w.1)) + val (a.1 * w.2 + a.2 * w.1)| ≤ A / 2 ^ 43 := by
    rw [abs_le]; constructor <;> linarith only [eE'.1, eE'.2, eP'.1, eP'.2, e3'.1, e3'.2, k3'.1, k3'.2, p]
  obtain ⟨h4, -, e4⟩ := op_add fE h3 (k4.trans (by linarith only [A1, big]))
  have e4 := e4.trans (show _ ≤ A / 2 ^ 90 by linarith only [k4, t, p])
  have e4' := abs_le.1 e4; have k4' := abs_le.1 k4
  have k5 : |val (pmul b a w).1 + val (pmul b a w).2| ≤ 2 := by
    show |val (a.1 * w.1) + val (mulE b a.1 w.1 (a.1 * w.1) + (a.1 * w.2 + a.2 * w.1))| ≤ _
    rw [abs_le]; constructor <;> linarith only [e4'.1, e4'.2, k4'.1, k4'.2, eP'.1, eP'.2, k0'.1, k0'.2, p, A1]
  obtain ⟨h5, v5, -⟩ := op_add (a := (pmul b a w).1) (b := (pmul b a w).2) fP h4 (k5.trans (by norm_num))
  refine ⟨h5, _, v5, ?_⟩
  show |val (a.1 * w.1) + val (mulE b a.1 w.1 (a.1 * w.1) + (a.1 * w.2 + a.2 * w.1)) - _| ≤ _
  have m1 := abs_le.1 (mul_le' a3 (show |val w.1 + val w.2| ≤ 12 / 10 from (abs_add_le _ _).trans (by linarith only [w1, w2])))
  have m2 := abs_le.1 (mul_le' a2 w2)
  rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, m2.1, m2.2, e4'.1, e4'.2, e3'.1, e3'.2, eE'.1, eE'.2, e1'.1, e1'.2, e2'.1, e2'.2, p]

end Mathri.Special.BesselN.F64
