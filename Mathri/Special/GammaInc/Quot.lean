/-
Quotients by `a` as pairs, with `ia = 1/a` rounded once, in both forms: `N/a = h + l` with `h = N·ia` and `l` from the exact residual
`N - h·a` (`quot`), and the same for `N` an exact pair (`quot2`). The range is wide: `1 ≤ a ≤ 2^500`, `2^-480·a ≤ |N| ≤ 2^500`.
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.F64.TwoSum
import Mathri.Special.Beta.F64.Ops
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `n - h·a`. -/
def resid (b : Bool) (h a n : Binary64) : Binary64 := if b then ExecFloat.Binary.fma (-h) a n else (n - h * a) - mulE b h a (h * a)

/-- `n/a`, `ia ≈ 1/a`. -/
def quot (b : Bool) (n a ia : Binary64) : Binary64 × Binary64 := (n * ia, resid b (n * ia) a n * ia)

/-- `(n + m)/a`. -/
def quot2 (b : Bool) (n m a ia : Binary64) : Binary64 × Binary64 := (n * ia, (resid b (n * ia) a n + m) * ia)

theorem fma_wide {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h : |val x * val y + val z| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma x y z) ∧
      |val (ExecFloat.Binary.fma x y z) - (val x * val y + val z)| ≤ 1 / 2 ^ 53 * |val x * val y + val z| + 1 / 2 ^ 1000 := by
  have f := fma_fin fx fy fz (h.trans big900)
  exact ⟨f, by rw [fma_val f]; exact rerr _⟩

/-- `1/a`. -/
theorem inv_near {a ia : Binary64} (_fa : Fin64 a) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 500) (hi : val ia = Model.roundAt fmt (1 / val a)) :
    |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400 := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos h1
  have h := rerr (1 / val a)
  rw [← hi, abs_of_pos (by positivity : 0 < 1 / val a)] at h
  have m := mul_le_mul_of_nonneg_right h a0.le
  rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0, sub_mul, div_mul_cancel₀ _ a0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ a0.ne', mul_one] at m
  have n := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
  have k : (1 : ℝ) / 2 ^ 1000 * 2 ^ 500 ≤ 1 / 2 ^ 400 := by norm_num
  linarith only [m, n, k]

/-- What the leading part leaves. -/
theorem quot_hi {n a ia : Binary64} (fn : Fin64 n) (fa : Fin64 a) (fi : Fin64 ia) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 500)
    (hi : val ia = Model.roundAt fmt (1 / val a)) (n1 : 1 / 2 ^ 480 * val a ≤ |val n|) (n2 : |val n| ≤ 2 ^ 501) :
    Fin64 (n * ia) ∧ |val n - val (n * ia) * val a| ≤ 201 / 100 * (1 / 2 ^ 53) * |val n| := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos h1
  have I := inv_near fa h1 h2 hi
  have n0 := abs_nonneg (val n)
  have i1 : |val ia * val a| ≤ 1 + 1 / 2 ^ 50 := by
    have := abs_add_le (val ia * val a - 1) 1
    rw [sub_add_cancel, abs_one] at this
    have k : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 400 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [this, I, k]
  have i2 : |val ia| ≤ 2 := by
    rw [abs_mul, abs_of_pos a0] at i1
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (val ia))
    have k : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [this, i1, k]
  have b : |val n * val ia| ≤ 2 ^ 1000 := by
    rw [abs_mul]; exact (mul_le_mul n2 i2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f, -, e⟩ := op_mul fn fi b
  refine ⟨f, ?_⟩
  have E : val n - val (n * ia) * val a = -(val (n * ia) - val n * val ia) * val a + -(val n * (val ia * val a - 1)) := by ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_neg, abs_mul, abs_of_pos a0]
  have m1 := mul_le_mul_of_nonneg_right e a0.le
  have m2 := mul_le_mul_of_nonneg_left I n0
  have m3 := mul_le_mul_of_nonneg_left i1 n0
  rw [abs_mul (val n) (val ia)] at m1
  rw [abs_mul (val ia), abs_of_pos a0] at m3
  have k1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 480) := by norm_num
  have k2 := mul_le_mul_of_nonneg_right k1 a0.le
  have k3 := mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400)
  have k4 : (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 400 + (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 201 / 100 * (1 / 2 ^ 53) := by norm_num
  have k5 := mul_le_mul_of_nonneg_right k4 n0
  linarith only [m1, m2, m3, k2, k3, k5]

private theorem roundAt_neg' (z : ℝ) : Model.roundAt fmt (-z) = -Model.roundAt fmt z := by
  rw [Model.roundAt_neg]; rfl

/-- The residual, in both forms. -/
theorem resid_near (b : Bool) {h a n : Binary64} (fh : Fin64 h) (fa : Fin64 a) (fn : Fin64 n) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 500)
    (n1 : 1 / 2 ^ 480 * val a ≤ |val n|) (n2 : |val n| ≤ 2 ^ 501) (h3 : |val h| ≤ 2 ^ 500)
    (H : |val n - val h * val a| ≤ 201 / 100 * (1 / 2 ^ 53) * |val n|) :
    Fin64 (resid b h a n) ∧ |val (resid b h a n) - (val n - val h * val a)| ≤ 402 / 100 * (1 / 2 ^ 106) * |val n| := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos h1
  have n0 := abs_nonneg (val n)
  have small : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 300 * |val n| := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 480)
    have k := mul_le_mul_of_nonneg_left (this.trans n1) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300)
    exact le_trans (by norm_num) k
  have small' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
  have big : |val n - val h * val a| ≤ 2 ^ 1000 := by
    refine H.trans (le_trans (mul_le_mul_of_nonneg_left n2 (by positivity)) (by norm_num))
  cases b
  · -- `p = h·a` rounded, `n - p` exact
    have ha : |val h * val a| ≤ (1 + 1 / 2 ^ 51) * |val n| := by
      have := abs_sub_abs_le_abs_sub (val h * val a) (val n)
      rw [abs_sub_comm] at this
      have k := mul_le_mul_of_nonneg_right (by norm_num : (201 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 51) n0
      linarith only [this, H, k]
    have ha' : (1 - 1 / 2 ^ 51) * |val n| ≤ |val h * val a| := by
      have := abs_sub_abs_le_abs_sub (val n) (val h * val a)
      have k := mul_le_mul_of_nonneg_right (by norm_num : (201 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 51) n0
      linarith only [this, H, k]
    have hl : (2 : ℝ) ^ (-484 : ℤ) ≤ |val h| := by
      have e : (1 : ℝ) / 2 ^ 481 * val a ≤ |val h| * val a := by
        rw [abs_mul, abs_of_pos a0] at ha'
        have k : (1 / 2 : ℝ) * |val n| ≤ (1 - 1 / 2 ^ 51) * |val n| := mul_le_mul_of_nonneg_right (by norm_num) n0
        linarith only [ha', k, n1]
      exact le_trans (by norm_num) (le_of_mul_le_mul_right e a0)
    have al : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a| := by
      rw [abs_of_pos a0]; exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) h1
    have e5 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast
    have e9 : (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 := by norm_cast
    obtain ⟨fp, fe, ep, ee⟩ := Mathri.Special.Beta.F64.mulE_wide false fh fa hl (by rw [e5]; exact h3) al (by rw [abs_of_pos a0, e5]; exact h2)
      (by rw [e9]; exact ha.trans ((mul_le_mul_of_nonneg_left n2 (by positivity)).trans (by norm_num)))
    set p := h * a
    have d : |val n - val p| ≤ 1 / 2 ^ 51 * |val n| := by
      have := abs_add_le (val n - val h * val a) (-(val p - val h * val a))
      rw [show val n - val h * val a + -(val p - val h * val a) = val n - val p by ring, abs_neg] at this
      have k := mul_le_mul_of_nonneg_right (by norm_num : (201 : ℝ) / 100 * (1 / 2 ^ 53) + (1 + 1 / 2 ^ 51) / 2 ^ 53 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 51) n0
      linarith only [this, H, ep, ha, k, small, small']
    have st : Model.roundAt fmt (val n - val p) = val n - val p := by
      have g1 := onGrid_val fn
      have g2 := onGrid_val fp
      obtain ⟨d1, d2⟩ := abs_le.1 d
      have k : (1 : ℝ) / 2 ^ 51 * |val n| ≤ 1 / 4 * |val n| := mul_le_mul_of_nonneg_right (by norm_num) n0
      rcases le_total 0 (val n) with s | s
      · rw [abs_of_nonneg s] at *
        exact sterbenz g1 g2 (by linarith only [d1, d2, k, s]) (by linarith only [d1, d2, k, s])
      · rw [abs_of_nonpos s] at *
        have := sterbenz (onGrid_neg g1) (onGrid_neg g2) (by linarith only [d1, d2, k, s]) (by linarith only [d1, d2, k, s])
        rw [show -val n - -val p = -(val n - val p) by ring, roundAt_neg'] at this
        exact neg_injective this
    have fd := sub_fin fn fp (le_trans (d.trans (le_trans (mul_le_mul_of_nonneg_left n2 (by positivity)) (by norm_num : (1 : ℝ) / 2 ^ 51 * 2 ^ 501 ≤ 2 ^ 1000))) big900)
    have vd := (sub_val fd).trans st
    set e := mulE false h a p
    have t : |val (n - p) - val e - (val n - val h * val a)| ≤ |val h * val a| / 2 ^ 105 + 1 / 2 ^ 999 := by
      rw [vd, show val n - val p - val e - (val n - val h * val a) = -(val e - (val h * val a - val p)) by ring, abs_neg]; exact ee
    have t2 : |val (n - p) - val e| ≤ (201 / 100 * (1 / 2 ^ 53) + 1 / 2 ^ 90) * |val n| := by
      have := abs_add_le (val (n - p) - val e - (val n - val h * val a)) (val n - val h * val a)
      rw [sub_add_cancel] at this
      have k := mul_le_mul_of_nonneg_right (by norm_num : (1 + (1 : ℝ) / 2 ^ 51) / 2 ^ 105 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 90) n0
      linarith only [this, t, H, ha, k, small]
    obtain ⟨fr, -, er⟩ := op_sub fd fe (t2.trans (le_trans (mul_le_mul_of_nonneg_left n2 (by positivity)) (by norm_num)))
    refine ⟨fr, ?_⟩
    change |val ((n - p) - e) - (val n - val h * val a)| ≤ _
    have := abs_add_le (val ((n - p) - e) - (val (n - p) - val e)) (val (n - p) - val e - (val n - val h * val a))
    rw [sub_add_sub_cancel] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (201 / 100 * (1 / 2 ^ 53) + 1 / 2 ^ 90) + (1 + 1 / 2 ^ 51) / 2 ^ 105 + 2 * (1 / 2 ^ 300) ≤
      402 / 100 * (1 / 2 ^ 106)) n0
    linarith only [this, er, t2, t, ha, k, small, small']
  · have e : val (-h) * val a + val n = val n - val h * val a := by rw [val_neg fh]; ring
    obtain ⟨f, v⟩ := fma_wide (neg_fin fh) fa fn (by rw [e]; exact big)
    refine ⟨f, ?_⟩
    rw [e] at v
    change |val (ExecFloat.Binary.fma (-h) a n) - (val n - val h * val a)| ≤ _
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (201 / 100 * (1 / 2 ^ 53)) + 1 / 2 ^ 300 ≤ 402 / 100 * (1 / 2 ^ 106)) n0
    linarith only [v, H, k, small, small']

/-- The low part: `m` is what `N` has beyond `n`, at most an ulp or so. -/
private theorem low_real {n m h a ia r w l N δ : ℝ} (h1 : 1 ≤ a) (I : |ia * a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (hN : N = n + m)
    (H : |n - h * a| ≤ 201 / 100 * (1 / 2 ^ 53) * |n|) (hm : |m| ≤ δ * (1 / 2 ^ 53) * |n|) (d0 : 0 ≤ δ) (d1 : δ ≤ 2)
    (hr : |r - (n - h * a)| ≤ 402 / 100 * (1 / 2 ^ 106) * |n|) (hw : |w - (r + m)| ≤ δ * (302 / 100 * (1 / 2 ^ 106)) * |n| + 1 / 2 ^ 300 * |n|)
    (hl : |l - w * ia| ≤ 1 / 2 ^ 53 * |w * ia| + 1 / 2 ^ 300 * |n / a|) :
    |N / a - h| ≤ (201 / 100 + δ) * (1 / 2 ^ 53) * |n / a| ∧
      |l - (N / a - h)| ≤ (804 / 100 + 503 / 100 * δ + 1 / 100) * (1 / 2 ^ 106) * |n / a| ∧ |l| ≤ (202 / 100 + 102 / 100 * δ) * (1 / 2 ^ 53) * |n / a| := by
  have a0 : 0 < a := lt_of_lt_of_le one_pos h1
  have n0 := abs_nonneg n
  have eN : |n / a| = |n| / a := by rw [abs_div, abs_of_pos a0]
  rw [eN] at hl ⊢
  have dn := mul_nonneg d0 n0
  -- everything times `a`
  have A1 : |N - h * a| ≤ (201 / 100 + δ) * (1 / 2 ^ 53) * |n| := by
    rw [hN, show n + m - h * a = (n - h * a) + m by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [H, hm]
  have dn2 : δ * |n| ≤ 2 * |n| := mul_le_mul_of_nonneg_right d1 n0
  have W : |w - (N - h * a)| ≤ (402 / 100 + δ * (302 / 100) + 1 / 1000) * (1 / 2 ^ 106) * |n| := by
    have := abs_add_le (w - (r + m)) (r - (n - h * a))
    rw [show w - (r + m) + (r - (n - h * a)) = w - (N - h * a) by rw [hN]; ring] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 1000 * (1 / 2 ^ 106)) n0
    linarith only [this, hw, hr, k]
  have W2 : |w| ≤ (201 / 100 + δ + 1 / 10000) * (1 / 2 ^ 53) * |n| := by
    have := abs_add_le (w - (N - h * a)) (N - h * a)
    rw [sub_add_cancel] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : ((402 : ℝ) / 100 + 2 * (302 / 100) + 1 / 1000) * (1 / 2 ^ 106) ≤ 1 / 10000 * (1 / 2 ^ 53)) n0
    have k' := mul_le_mul_of_nonneg_right dn2 (by positivity : (0 : ℝ) ≤ 302 / 100 * (1 / 2 ^ 106))
    linarith only [this, W, A1, k, k']
  have B : |w * ia * a - (N - h * a)| ≤ (603 / 100 + δ * (402 / 100) + 2 / 1000) * (1 / 2 ^ 106) * |n| := by
    have := abs_add_le (w - (N - h * a)) (w * (ia * a - 1))
    rw [show w - (N - h * a) + w * (ia * a - 1) = w * ia * a - (N - h * a) by ring, abs_mul] at this
    have k1 := mul_le_mul W2 I (abs_nonneg _) (by positivity)
    have k := mul_le_mul_of_nonneg_right (by norm_num : ((201 : ℝ) / 100 + 2 + 1 / 10000) * (1 / 2 ^ 53) * (1 / 2 ^ 400) + 1 / 10000 * (1 / 2 ^ 106) ≤ 1 / 1000 * (1 / 2 ^ 106)) n0
    have k' := mul_le_mul_of_nonneg_right dn2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 / 2 ^ 400))
    linarith only [this, W, k1, k, k']
  have B2 : |w * ia| * a ≤ (201 / 100 + δ + 2 / 1000) * (1 / 2 ^ 53) * |n| := by
    have := abs_add_le (w * ia * a - (N - h * a)) (N - h * a)
    rw [sub_add_cancel, abs_mul _ a, abs_of_pos a0] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : ((603 : ℝ) / 100 + 2 * (402 / 100) + 2 / 1000) * (1 / 2 ^ 106) ≤ 2 / 1000 * (1 / 2 ^ 53)) n0
    have k' := mul_le_mul_of_nonneg_right dn2 (by positivity : (0 : ℝ) ≤ 402 / 100 * (1 / 2 ^ 106))
    linarith only [this, B, A1, k, k']
  have L := mul_le_mul_of_nonneg_right hl a0.le
  rw [add_mul, mul_assoc (1 / 2 ^ 300 : ℝ), div_mul_cancel₀ _ a0.ne', ← abs_of_pos a0, ← abs_mul, abs_of_pos a0, sub_mul] at L
  have C : |l * a - (N - h * a)| ≤ (804 / 100 + 503 / 100 * δ + 1 / 100) * (1 / 2 ^ 106) * |n| := by
    have := abs_add_le (l * a - w * ia * a) (w * ia * a - (N - h * a))
    rw [sub_add_sub_cancel] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 1000 * (1 / 2 ^ 106)) n0
    linarith only [this, L, B, B2, k, dn]
  have D : |l| * a ≤ (202 / 100 + 102 / 100 * δ) * (1 / 2 ^ 53) * |n| := by
    have := abs_add_le (l * a - (N - h * a)) (N - h * a)
    rw [sub_add_cancel, abs_mul _ a, abs_of_pos a0] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : ((804 : ℝ) / 100 + 503 / 100 * 2 + 1 / 100) * (1 / 2 ^ 106) ≤ 1 / 100 * (1 / 2 ^ 53)) n0
    have k' := mul_le_mul_of_nonneg_right dn2 (by positivity : (0 : ℝ) ≤ 503 / 100 * (1 / 2 ^ 106))
    linarith only [this, C, A1, k, k', mul_nonneg dn (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)]
  have e1 : N / a - h = (N - h * a) / a := by field_simp
  have e2 : l - (N / a - h) = (l * a - (N - h * a)) / a := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, abs_div, abs_of_pos a0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right A1 a0.le
  · rw [e2, abs_div, abs_of_pos a0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right C a0.le
  · rw [← mul_div_assoc, le_div_iff₀ a0]; exact D

/-- What both pairs share. -/
private theorem setup (b : Bool) {n a ia : Binary64} (fn : Fin64 n) (fa : Fin64 a) (fi : Fin64 ia) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 500)
    (hi : val ia = Model.roundAt fmt (1 / val a)) (n1 : 1 / 2 ^ 480 * val a ≤ |val n|) (n2 : |val n| ≤ 2 ^ 499) :
    Fin64 (n * ia) ∧ Fin64 (resid b (n * ia) a n) ∧ |val n - val (n * ia) * val a| ≤ 201 / 100 * (1 / 2 ^ 53) * |val n| ∧
      |val (resid b (n * ia) a n) - (val n - val (n * ia) * val a)| ≤ 402 / 100 * (1 / 2 ^ 106) * |val n| ∧ |val ia| ≤ 2 ∧
      |val (resid b (n * ia) a n)| ≤ 2 ^ 490 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 * |val n / val a| ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 * |val n| := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos h1
  have n0 := abs_nonneg (val n)
  obtain ⟨f, H⟩ := quot_hi fn fa fi h1 h2 hi n1 (n2.trans (by norm_num))
  have h3 : |val (n * ia)| ≤ 2 ^ 500 := by
    have := abs_sub_abs_le_abs_sub (val (n * ia) * val a) (val n)
    rw [abs_sub_comm, abs_mul, abs_of_pos a0] at this
    have k := mul_le_mul_of_nonneg_left h1 (abs_nonneg (val (n * ia)))
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (201 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1) n0
    have k3 : (2 : ℝ) ^ 499 * 2 = 2 ^ 500 := by norm_num
    linarith only [this, k, k2, H, n2, k3]
  obtain ⟨fr, er⟩ := resid_near b f fa fn h1 h2 n1 (n2.trans (by norm_num)) h3 H
  refine ⟨f, fr, H, er, ?_, ?_, ?_, ?_⟩
  · have I := inv_near fa h1 h2 hi
    have := abs_add_le (val ia * val a - 1) 1
    rw [sub_add_cancel, abs_one, abs_mul, abs_of_pos a0] at this
    have m := mul_le_mul_of_nonneg_left h1 (abs_nonneg (val ia))
    have k : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 400 ≤ 1 := by norm_num
    linarith only [this, I, m, k]
  · have := abs_add_le (val (resid b (n * ia) a n) - (val n - val (n * ia) * val a)) (val n - val (n * ia) * val a)
    rw [sub_add_cancel] at this
    have k := mul_le_mul_of_nonneg_left n2 (by norm_num : (0 : ℝ) ≤ 402 / 100 * (1 / 2 ^ 106) + 201 / 100 * (1 / 2 ^ 53))
    have k2 : ((402 : ℝ) / 100 * (1 / 2 ^ 106) + 201 / 100 * (1 / 2 ^ 53)) * 2 ^ 499 ≤ 2 ^ 490 := by norm_num
    linarith only [this, er, H, k, k2]
  · rw [abs_div, abs_of_pos a0]
    have : (1 : ℝ) / 2 ^ 480 ≤ |val n| / val a := by rw [le_div_iff₀ a0]; exact n1
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300))
  · have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 480)
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (this.trans n1) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300))

/-- **`n/a` as a pair.** -/
theorem quot_near (b : Bool) {n a ia : Binary64} (fn : Fin64 n) (fa : Fin64 a) (fi : Fin64 ia) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 500)
    (hi : val ia = Model.roundAt fmt (1 / val a)) (n1 : 1 / 2 ^ 480 * val a ≤ |val n|) (n2 : |val n| ≤ 2 ^ 499) :
    let q := quot b n a ia
    let Q := val n / val a
    Fin64 q.1 ∧ Fin64 q.2 ∧ |Q - val q.1| ≤ 202 / 100 * (1 / 2 ^ 53) * |Q| ∧ |val q.2 - (Q - val q.1)| ≤ 5 / 8 * (1 / 2 ^ 102) * |Q| ∧ |val q.2| ≤ 9 / 2 ^ 55 * |Q| := by
  intro q Q
  obtain ⟨f, fr, H, er, i2, rb, s1, -⟩ := setup b fn fa fi h1 h2 hi n1 n2
  have rb' : |val (resid b (n * ia) a n) * val ia| ≤ 2 ^ 1000 := by
    rw [abs_mul]; exact (mul_le_mul rb i2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fl, -, el⟩ := op_mul fr fi rb'
  have q0 := abs_nonneg Q
  obtain ⟨k1, k2, k3⟩ := low_real (N := val n) (m := 0) (δ := 0) h1 (inv_near fa h1 h2 hi) (add_zero _).symm H (by simp) le_rfl (by norm_num) er
    (by rw [add_zero, sub_self, abs_zero]; positivity) (el.trans (add_le_add_right s1 _))
  exact ⟨f, fl, k1.trans (mul_le_mul_of_nonneg_right (by norm_num) q0), k2.trans (mul_le_mul_of_nonneg_right (by norm_num) q0),
    k3.trans (mul_le_mul_of_nonneg_right (by norm_num) q0)⟩

/-- **`N/a` as a pair**, `N = n + m`. -/
theorem quot2_near (b : Bool) {n m a ia : Binary64} (fn : Fin64 n) (fm : Fin64 m) (fa : Fin64 a) (fi : Fin64 ia) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 500)
    (hi : val ia = Model.roundAt fmt (1 / val a)) (n1 : 1 / 2 ^ 480 * val a ≤ |val n|) (n2 : |val n| ≤ 2 ^ 499) (hm : |val m| ≤ 101 / 100 * (1 / 2 ^ 53) * |val n|) :
    let q := quot2 b n m a ia
    let Q := (val n + val m) / val a
    Fin64 q.1 ∧ Fin64 q.2 ∧ |Q - val q.1| ≤ 302 / 100 * (1 / 2 ^ 53) * |val n / val a| ∧ |val q.2 - (Q - val q.1)| ≤ 7 / 8 * (1 / 2 ^ 102) * |val n / val a| ∧
      |val q.2| ≤ 4 / 2 ^ 53 * |val n / val a| := by
  intro q Q
  obtain ⟨f, fr, H, er, i2, rb, s1, s2⟩ := setup b fn fa fi h1 h2 hi n1 n2
  have n0 := abs_nonneg (val n)
  have hs : |val (resid b (n * ia) a n) + val m| ≤ (302 / 100 + 1 / 1000) * (1 / 2 ^ 53) * |val n| := by
    have := abs_add_three (val (resid b (n * ia) a n) - (val n - val (n * ia) * val a)) (val n - val (n * ia) * val a) (val m)
    rw [sub_add_cancel] at this
    have k := mul_le_mul_of_nonneg_right (by norm_num : (402 : ℝ) / 100 * (1 / 2 ^ 106) ≤ 1 / 1000 * (1 / 2 ^ 53)) n0
    linarith only [this, er, H, hm, k]
  have hs' : |val (resid b (n * ia) a n) + val m| ≤ 2 ^ 499 :=
    hs.trans ((mul_le_mul_of_nonneg_left n2 (by positivity)).trans (by norm_num))
  obtain ⟨fw, -, ew⟩ := op_add fr fm (hs'.trans (by norm_num))
  have wb : |val (resid b (n * ia) a n + m)| ≤ 2 ^ 500 := by
    have := abs_le_of_sub ew
    have k : (1 : ℝ) / 2 ^ 53 * 2 ^ 499 + 1 / 2 ^ 1000 + 2 ^ 499 ≤ 2 ^ 500 := by norm_num
    linarith only [this, hs', k]
  obtain ⟨fl, -, el⟩ := op_mul fw fi (by rw [abs_mul]; exact (mul_le_mul wb i2 (abs_nonneg _) (by positivity)).trans (by norm_num))
  have q0 := abs_nonneg (val n / val a)
  obtain ⟨k1, k2, k3⟩ := low_real (δ := 101 / 100) h1 (inv_near fa h1 h2 hi) rfl H hm (by norm_num) (by norm_num) er
    (ew.trans (by
      have k := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have k' := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * ((302 / 100 + 1 / 1000) * (1 / 2 ^ 53)) ≤ 101 / 100 * (302 / 100 * (1 / 2 ^ 106))) n0
      linarith only [k, k', s2])) (el.trans (add_le_add_right s1 _))
  exact ⟨f, fl, k1.trans (mul_le_mul_of_nonneg_right (by norm_num) q0), k2.trans (mul_le_mul_of_nonneg_right (by norm_num) q0),
    k3.trans (mul_le_mul_of_nonneg_right (by norm_num) q0)⟩

end Mathri.Special.GammaInc
