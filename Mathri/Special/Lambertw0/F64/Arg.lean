/-
The logarithm as an argument of the rows of the binary64 `lambertw0` and `lambertwm1`, with FMA (`b`) or without:

* `lnA`: `log X` for a normal `X`, or `log X - 52·log 2` for an `X` scaled by `2^52`, as a pair (`lnA_spec`);
* `gap_spec`: `(lh - c) + ll` against `L - c`.
-/
module

public import Mathri.Special.Lambertw0.F64.Cell
public import Mathri.Special.F64.LnPair
public import Mathri.Special.F64.PairSum
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.Core
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma Mathri.Erf Mathri.Atan Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The logarithm -/

/-- `(lh, ll)`, with the exponent offset `A`. -/
def lnA (b : Bool) (W : L64Words) (X A : Binary64) : Binary64 × Binary64 :=
  if b then ((lnHead (l64Ker W X A).1).1, ExecFloat.Binary.fma (l64Ker W X A).2 (d64 wLnH) (lnHead (l64Ker W X A).1).2)
  else lnHeadD (l64dKer W X A).1 (l64dKer W X A).2

private theorem lnHead_zero {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (h0 : val h = 0) (l0 : val l = 0) :
    Fin64 (lnHead h).1 ∧ val (lnHead h).1 = 0 ∧ Fin64 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ∧
      val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) = 0 := by
  obtain ⟨fH, fL, -⟩ := lnw64_spec
  have z : ∀ {x y c : Binary64}, Fin64 x → Fin64 y → Fin64 c → val x = 0 → val c = 0 →
      Fin64 (ExecFloat.Binary.fma x y c) ∧ val (ExecFloat.Binary.fma x y c) = 0 := fun {x y c} fx fy fc hx hc => by
    have e : val x * val y + val c = 0 := by rw [hx, hc, zero_mul, add_zero]
    have f := fma_fin fx fy fc (by rw [e, abs_zero]; positivity)
    exact ⟨f, by rw [fma_exact f (by rw [e]; exact onGrid_zero), e]⟩
  have e : val h * val (d64 wLnH) = 0 := by rw [h0, zero_mul]
  have f1 := mul_fin fh fH (by rw [e, abs_zero]; positivity)
  have v1 : val (h * d64 wLnH) = 0 := by rw [mul_exact f1 (by rw [e]; exact onGrid_zero), e]
  obtain ⟨f2, v2⟩ := z fh fH (neg_fin f1) h0 (by rw [val_neg f1, v1, neg_zero])
  obtain ⟨f3, v3⟩ := z fh fL f2 h0 v2
  obtain ⟨f4, v4⟩ := z fl fH f3 l0 v3
  exact ⟨f1, v1, f4, v4⟩

/-- **The logarithm.** -/
theorem lnA_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X A : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) {n : ℤ} (fA : Fin64 A) (vA : val A = n) (hn : n = 1024 ∨ n = 1076)
    (hy1 : |Real.logb 2 (val X) + 1024 - n| ≤ 1074) :
    Fin64 (lnA b W X A).1 ∧ Fin64 (lnA b W X A).2 ∧
      |val (lnA b W X A).1 + val (lnA b W X A).2 - (Real.logb 2 (val X) + 1024 - n) * Real.log 2| ≤
        |(Real.logb 2 (val X) + 1024 - n) * Real.log 2| / 2 ^ 61 ∧
      |val (lnA b W X A).2| ≤ |(Real.logb 2 (val X) + 1024 - n) * Real.log 2| / 2 ^ 11 := by
  set y := Real.logb 2 (val X) + 1024 - n with hy
  have y0 := abs_nonneg y
  have Λ0 := Mathri.Real.log2_pos
  have Λ2 := Mathri.Real.log2_gt
  have hya : |y * Real.log 2| = |y| * Real.log 2 := by rw [abs_mul, abs_of_pos Λ0]
  have ℓ0 := abs_nonneg (y * Real.log 2)
  have fin : ∀ {h l : Binary64}, |val h + val l - y| ≤ 37 / 2 ^ 69 * |y| → |val l| ≤ 1 / 2 ^ 12 * |y| → y = 0 →
      val h = 0 ∧ val l = 0 := fun {h l} e1 e2 h0 => by
    rw [h0, abs_zero, mul_zero] at e1 e2
    have a := abs_nonpos_iff.1 e2
    have b := abs_nonpos_iff.1 e1
    exact ⟨by linarith only [a, b], a⟩
  cases b
  · have k := l64KerB_spec (by norm_num) (by norm_num) (l64BodyP_ok (P := dkP) hI l64dTP) hI.tab fX hlo fA vA hn
    rw [← hy] at k
    change Fin64 (l64dKer W X A).1 ∧ Fin64 (l64dKer W X A).2 ∧ |val (l64dKer W X A).1 + val (l64dKer W X A).2 - y| ≤ _ ∧
      |val (l64dKer W X A).2| ≤ _ ∧ _ at k
    obtain ⟨g1, g2, e1, e2, e3⟩ := k
    have k1 := e1.trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (37 : ℝ) / 2 ^ 69) y0)
    have k2 := e2.trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 12) y0)
    simp only [lnA, Bool.false_eq_true, ite_false]
    rcases e3 with h0 | h0
    · obtain ⟨z1, z2⟩ := fin k1 k2 h0
      obtain ⟨f1, v1, f2, v2⟩ := lnHeadD_zero g1 g2 z1 z2
      refine ⟨f1, f2, ?_, ?_⟩
      · rw [v1, v2, h0]; simp
      · rw [v2, abs_zero]; positivity
    · obtain ⟨f1, f2, s, d, -⟩ := lnHeadD_spec g1 g2 k1 k2 h0 hy1
      refine ⟨f1, f2, s.trans (by linarith only [ℓ0]), d.trans ?_⟩
      rw [hya]; nlinarith only [Λ2, y0]
  · have k := l64KerB_spec (by norm_num) (by norm_num) (l64Body_ok hI) hI.tab fX hlo fA vA hn
    rw [← l64Ker_eqB, ← hy] at k
    obtain ⟨g1, g2, e1, e2, e3⟩ := k
    have k1 := e1.trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (37 : ℝ) / 2 ^ 69) y0)
    have k2 := e2.trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 12) y0)
    simp only [lnA, ite_true]
    rcases e3 with h0 | h0
    · obtain ⟨z1, z2⟩ := fin k1 k2 h0
      obtain ⟨f1, v1, f2, v2⟩ := lnHead_zero g1 g2 z1 z2
      refine ⟨f1, f2, ?_, ?_⟩
      · rw [v1, v2, h0]; simp
      · rw [v2, abs_zero]; positivity
    · obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 h0 hy1
      obtain ⟨fH, -⟩ := lnw64_spec
      generalize hL : y * Real.log 2 = L at *
      set h := (l64Ker W X A).1
      set l := (l64Ker W X A).2
      have L1 : |L| ≤ 1074 := by rw [hya]; nlinarith only [hy1, Mathri.Real.log2_lt, Λ0, y0]
      have L2 : 1 / 2 ^ 55 ≤ |L| := by rw [hya]; nlinarith only [h0, Λ2, y0]
      have ht := abs_add_le (val l * val (d64 wLnH)) (val (lnHead h).2)
      have fd : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) :=
        fma_fin g2 fH f2 (Mathri.Log.big1023 (by linarith only [ht, s2, s3, L1, ℓ0]))
      have ed := rn_err (val l * val (d64 wLnH) + val (lnHead h).2)
      rw [← fma_val fd] at ed
      have tiny : (1 : ℝ) / 2 ^ 200 ≤ |L| / 2 ^ 140 := by
        rw [le_div_iff₀ (by norm_num)]; refine le_trans (by norm_num) L2
      refine ⟨f1, fd, ?_, ?_⟩
      · have e := abs_add_le (val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - L)
          (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - (val l * val (d64 wLnH) + val (lnHead h).2))
        rw [show val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - L +
          (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - (val l * val (d64 wLnH) + val (lnHead h).2)) =
          val (lnHead h).1 + val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - L by ring] at e
        linarith only [e, s1, s2, s3, ed, ht, tiny, ℓ0]
      · have e := abs_le_of_sub ed
        linarith only [e, s2, s3, ht, tiny, ℓ0]

/-! ## The logarithm less the center -/

/-- **The reduced argument** in the row found by `v ≈ lh`. -/
theorem gap_spec {lo hi c : ℚ} {C : RowCert} (h : gapOK lo hi c C = true) {lh ll wc : Binary64} {L v : ℝ}
    (f1 : Fin64 lh) (f2 : Fin64 ll) (fc : Fin64 wc) (vc : val wc = c) (e1 : |val lh + val ll - L| ≤ |L| / 2 ^ 61)
    (e2 : |val ll| ≤ |L| / 2 ^ 11) (hv : |v - val lh| ≤ 1 / 2 ^ 42) (v1 : (lo : ℝ) ≤ v) (v2 : v ≤ hi)
    (hL : |L| ≤ 2 ^ 20) :
    |L - c| ≤ (C.rn : ℝ) / 2 ^ 40 ∧ Fin64 (lh - wc + ll) ∧ |val (lh - wc + ll) - (L - c)| ≤ C.ez / 2 ^ 256 := by
  simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := h
  have L0 := abs_nonneg L
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 hv
  -- the size of `L`
  have hA : |L| ≤ (gapA lo hi : ℝ) := by
    have m : |v| ≤ max |(lo : ℝ)| |(hi : ℝ)| := abs_le_max_abs_abs v1 v2
    have t : |L| ≤ |v| + 1 / 2 ^ 42 + |L| / 2 ^ 11 + |L| / 2 ^ 61 := by
      have := abs_le.1 (le_refl |v|)
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, this.1, this.2]
    unfold gapA
    push_cast
    generalize max |(lo : ℝ)| |(hi : ℝ)| = M at m ⊢
    have : 0 ≤ M := (abs_nonneg _).trans m
    linarith only [t, m, this, L0]
  have hS : |L - v| ≤ (gapS lo hi : ℝ) := by
    unfold gapS; push_cast
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hA, hL]
  have hSl : |val lh - L| ≤ (gapS lo hi : ℝ) := by
    unfold gapS; push_cast
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hA, hL]
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  obtain ⟨k, hk0, h3'⟩ : ∃ k : ℝ, (k = 1 ∧ (C.r : ℝ) + gapS lo hi ≤ |(c : ℝ)| / 2 ∨ k = 2) ∧
      ((C.r : ℝ) + gapS lo hi) / 2 ^ 53 * (k + 1 / 2 ^ 10) + gapA lo hi / 2 ^ 61 + 1 / 2 ^ 100 ≤ C.ez / 2 ^ 256 := by
    by_cases hc : C.r + gapS lo hi ≤ |c| / 2
    · rw [ite_eq_left hc] at h3
      have a := (Rat.cast_le (K := ℝ)).2 h3
      have b := (Rat.cast_le (K := ℝ)).2 hc
      push_cast at a b
      exact ⟨1, .inl ⟨rfl, b⟩, a⟩
    · rw [ite_eq_right hc] at h3
      have a := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at a
      exact ⟨2, .inr rfl, a⟩
  have h4' := (Rat.cast_le (K := ℝ)).2 h4
  push_cast at h1' h2' h4'
  have s1 := abs_le.1 hS
  have hr : |L - c| ≤ C.r := by
    rw [abs_le]; constructor <;> linarith only [s1.1, s1.2, h1', h2', v1, v2]
  have d1 : |val lh - val wc| ≤ C.r + gapS lo hi := by
    rw [vc, show val lh - c = (L - c) + (val lh - L) by ring]
    exact (abs_add_le _ _).trans (add_le_add hr hSl)
  have l1 : |val ll| ≤ 2 ^ 20 := e2.trans ((div_le_self L0 (by norm_num)).trans hL)
  have S0 : 0 ≤ (gapS lo hi : ℝ) := (abs_nonneg _).trans hS
  have r0 : 0 ≤ (C.r : ℝ) := (abs_nonneg _).trans hr
  have AS : (gapA lo hi : ℝ) ≤ 2 ^ 11 * gapS lo hi := by unfold gapS; push_cast; linarith only []
  -- the subtraction
  obtain ⟨g1, w1⟩ := sub_ok f1 fc (d1.trans (h4'.trans (by norm_num)))
  have hk : |val (lh - wc) - (val lh - val wc)| ≤
      (C.r + gapS lo hi) / 2 ^ 53 * (k - 1) + 1 / 2 ^ 200 := by
    rcases hk0 with ⟨rfl, hc⟩ | rfl
    · have : Model.roundAt fmt (val lh - val wc) = val lh - val wc := by
        have d := abs_le.1 (d1.trans hc)
        rcases le_total 0 (c : ℝ) with h0 | h0
        · rw [abs_of_nonneg h0, ← vc] at d
          exact sterbenz (onGrid_val f1) (onGrid_val fc) (by rw [← vc] at h0; linarith only [d.2, h0]) (by linarith only [d.1])
        · rw [abs_of_nonpos h0, ← vc] at d
          rw [← vc] at h0
          have := sterbenz (onGrid_neg (onGrid_val fc)) (onGrid_neg (onGrid_val f1)) (by linarith only [d.2])
            (by linarith only [d.1, h0])
          rwa [show -val wc - -val lh = val lh - val wc by ring] at this
      rw [w1, this, sub_self, abs_zero]; positivity
    · rw [w1]
      refine (rn_err _).trans ?_
      have := div_le_div_of_nonneg_right d1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
      linarith only [this]
  have hk2 : |val (lh - wc) - (val lh - val wc)| ≤ (C.r + gapS lo hi) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [w1]; refine (rn_err _).trans ?_
    have := div_le_div_of_nonneg_right d1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    linarith only [this]
  -- the sum
  have t : |val (lh - wc) + val ll - (L - c)| ≤ |val (lh - wc) - (val lh - val wc)| + |L| / 2 ^ 61 := by
    rw [show val (lh - wc) + val ll - (L - c) = (val (lh - wc) - (val lh - val wc)) + (val lh + val ll - L) by rw [vc]; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl e1)
  have t2 := abs_le_of_sub t
  obtain ⟨g2, w2⟩ := add_ok g1 f2 (t2.trans (by linarith only [hr, hk2, h4', hL, S0, r0]))
  refine ⟨by rw [← C.r_cast]; exact hr, g2, ?_⟩
  have e := rn_err (val (lh - wc) + val ll)
  rw [← w2] at e
  have e' := abs_add_le (val (lh - wc + ll) - (val (lh - wc) + val ll)) (val (lh - wc) + val ll - (L - c))
  rw [show val (lh - wc + ll) - (val (lh - wc) + val ll) + (val (lh - wc) + val ll - (L - c)) =
    val (lh - wc + ll) - (L - c) by ring] at e'
  refine le_trans ?_ h3'
  linarith only [e', e, t, t2, hr, hk, hk2, hA, AS, S0, r0]

end Mathri.Special.Lambertw0.F64
