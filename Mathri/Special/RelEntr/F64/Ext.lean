/-
`rel_entr` and `kl_div` of far apart `x` and `y` (`ext_spec`): `log(x/y)` from the scaled arguments and a
multiple of `log 2`, times `x`.
-/
module

public import Mathri.Special.RelEntr.F64.Fn
import Mathri.Special.RelEntr.F64.Arith
import Mathri.Special.RelEntr.F64.LnAll
import Mathri.Special.RelEntr.F64.Far
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Log.F64.NoFma.Err

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The logarithm of the rounded quotient. -/
private theorem quot_log {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hX1 : 1 / 2 ^ 420 ≤ val x) (hX2 : val x ≤ 2 ^ 420) (hY1 : 1 / 2 ^ 420 ≤ val y) (hY2 : val y ≤ 2 ^ 420) :
    Fin64 (x / y) ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val (x / y) ∧
      |Real.log (val (x / y)) - Real.log (val x / val y)| ≤ 11 / 10 / 2 ^ 53 ∧
      |Real.log (val x / val y)| ≤ 583 := by
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have hY : 0 < val y := lt_of_lt_of_le (by positivity) hY1
  have hR : 0 < val x / val y := div_pos hX hY
  have hr1 : 1 / 2 ^ 840 ≤ val x / val y := by
    rw [le_div_iff₀ hY]
    refine (mul_le_mul_of_nonneg_left hY2 (by positivity)).trans (le_trans (by norm_num) hX1)
  have hr2 : val x / val y ≤ 2 ^ 840 := by
    rw [div_le_iff₀ hY]
    refine hX2.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hY1 (by positivity)))
  have eq0 := rerr (val x / val y)
  rw [abs_of_pos hR] at eq0
  have fq : Fin64 (x / y) := div_fin fx fy hY.ne' (by
    rw [abs_of_pos hR]; exact hr2.trans (le_trans (by norm_num) big900))
  rw [← div_val fy fq] at eq0
  have eq1 : |val (x / y) - val x / val y| ≤ 101 / 100 / 2 ^ 53 * (val x / val y) := by
    refine eq0.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (val x / val y) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left hr1 (by positivity))
    linarith only [this, hR]
  obtain ⟨hq, hrem, hlogq⟩ := log_quot hX hY eq1
  have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
  refine ⟨fq, ?_, ?_, ?_⟩
  · have := (abs_le.1 eq1).1
    have n : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 * (1 / 2 ^ 840) := by norm_num
    rw [e22]; linarith only [this, hr1, n, hR]
  · have h1 : |val x * (Real.log (val (x / y)) - Real.log (val x / val y))| ≤ 11 / 10 / 2 ^ 53 * val x := by
      have t := abs_add_le (val x * Real.log (val (x / y)) - (val (x / y) * val y - val x) -
        val x * Real.log (val x / val y)) (val (x / y) * val y - val x)
      rw [show val x * Real.log (val (x / y)) - (val (x / y) * val y - val x) -
        val x * Real.log (val x / val y) + (val (x / y) * val y - val x) =
        val x * (Real.log (val (x / y)) - Real.log (val x / val y)) by ring] at t
      linarith only [t, hrem, hlogq, hX]
    rw [abs_mul, abs_of_pos hX, mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hX
  · have l1 := Real.log_le_log hR hr2
    have l2 := Real.log_le_log (by positivity) hr1
    rw [one_div, Real.log_inv, Real.log_pow] at l2
    rw [Real.log_pow] at l1
    have := Mathri.Real.log2_lt
    push_cast at l1 l2
    rw [abs_le]; constructor <;> linarith only [l1, l2, this]

/-- **Far apart `x` and `y`.** `M` corrects the scalings; `g` is `log(x/y)` before them, less `1` for
`kl_div`. -/
theorem ext_spec (k b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y m : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (fm : Fin64 m) (hX1 : 1 / 2 ^ 420 ≤ val x) (hX2 : val x ≤ 2 ^ 420) (hY1 : 1 / 2 ^ 420 ≤ val y)
    (hY2 : val y ≤ 2 ^ 420) {M : ℤ} (hM : |M| ≤ 1320) (vm : val m = M) {g : ℝ}
    (hg : g = Real.log (val x / val y) + M * Real.log 2 - if k then 1 else 0) (hg1 : 40 ≤ |g|) :
    Fin64 (ext k b W x y m) ∧ ∃ z, val (ext k b W x y m) = Model.roundAt fmt z ∧
      |z - val x * g| ≤ 1 / 4 / 2 ^ 53 * (val x * |g|) := by
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  obtain ⟨fq, hq1, hΛ, hℓ⟩ := quot_log fx fy hX1 hX2 hY1 hY2
  obtain ⟨fH, fL, el, hL⟩ := lnPair_all b hI fq hq1
  obtain ⟨fa, fb, va, ha1, ha2, hab, hb⟩ := lnSplit_spec
  obtain ⟨-, -, hlog2, -⟩ := lnw64_spec
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hMr : |(M : ℝ)| ≤ 1320 := by rw [← Int.cast_abs]; exact_mod_cast hM
  have hM' := abs_le.1 hM
  set H := (lnPair b W (x / y)).1
  set L := (lnPair b W (x / y)).2
  set Λ := Real.log (val (x / y))
  set ℓ := Real.log (val x / val y)
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have aΛ : |Λ| ≤ 584 := by
    have := abs_sub_abs_le_abs_sub Λ ℓ; linarith only [this, hΛ, hℓ]
  have aH : |val H| ≤ 585 := by
    have t := abs_add_le (val H + val L - Λ) (Λ - val L)
    have t2 := abs_sub Λ (val L)
    rw [show val H + val L - Λ + (Λ - val L) = val H by ring] at t
    linarith only [t, t2, el, hL, aΛ]
  -- the multiple of the high part of `log 2` is exact
  have pA : val m * val (d64 wLnHa) = ((M * 5814539 : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by rw [vm, va]; push_cast; ring
  have bA : |val m * val (d64 wLnHa)| ≤ 1905 := by
    rw [vm]; refine (Mathri.F64.pm hMr (show |val (d64 wLnHa)| ≤ 1443 / 1000 by
      rw [abs_of_pos (by linarith only [ha1])]; exact ha2)).trans (by norm_num)
  obtain ⟨g1, u1⟩ := mul_ok fm fa (bA.trans (by norm_num))
  rw [pA, roundAt_of_onGrid (onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)), ← pA, vm] at u1
  rw [vm] at bA
  rw [← u1] at bA
  obtain ⟨g2, g3, u2, u3⟩ := t2s_spec g1 fH (bA.trans (by norm_num)) (aH.trans (by norm_num))
  have r2 := rerr (val (m * d64 wLnHa) + val H)
  rw [← u2] at r2
  set S := (t2s (m * d64 wLnHa) H).1
  set s := (t2s (m * d64 wLnHa) H).2
  have b0 := abs_add_le (val (m * d64 wLnHa)) (val H)
  have b1 : |val s| ≤ 2500 / 2 ^ 53 := by
    rw [show val s = -(val S - (val (m * d64 wLnHa) + val H)) by linarith only [u3], abs_neg]
    linarith only [r2, b0, bA, aH, T]
  -- the low parts
  have bB : |val m * val (d64 wLnHb)| ≤ 1 / 700 := by
    rw [vm]; exact (Mathri.F64.pm hMr hb).trans (by norm_num)
  obtain ⟨g4, -, e4⟩ := op_mul fm fb (bB.trans (by norm_num))
  have aL : |val L| ≤ 214 / 1000 := by linarith only [hL, aΛ]
  have b4 := abs_sub_abs_le_abs_sub (val (m * d64 wLnHb)) (val m * val (d64 wLnHb))
  have b5 := abs_add_le (val (m * d64 wLnHb)) (val L)
  have c5 : |val (m * d64 wLnHb) + val L| ≤ 22 / 100 := by linarith only [b4, b5, e4, bB, aL, T]
  obtain ⟨g5, -, e5⟩ := op_add g4 fL (c5.trans (by norm_num))
  have b6 := abs_sub_abs_le_abs_sub (val (m * d64 wLnHb + L)) (val (m * d64 wLnHb) + val L)
  have b7 := abs_add_le (val s) (val (m * d64 wLnHb + L))
  have c7 : |val s + val (m * d64 wLnHb + L)| ≤ 23 / 100 := by linarith only [b6, b7, e5, c5, b1, T]
  obtain ⟨g6, -, e6⟩ := op_add g3 g5 (c7.trans (by norm_num))
  set a := m * d64 wLnHb + L
  have b8 := abs_sub_abs_le_abs_sub (val (s + a)) (val s + val a)
  have c8 : |val (s + a)| ≤ 24 / 100 := by linarith only [b8, e6, c7, T]
  -- less `1`
  obtain ⟨t, ht⟩ : ∃ t, t = if k then (s + a) - d64 wOne64 else s + a := ⟨_, rfl⟩
  have e7 : Fin64 t ∧ |val t - (val (s + a) - if k then 1 else 0)| ≤ 125 / 100 / 2 ^ 53 := by
    cases k
    · rw [ht]; simp only [Bool.false_eq_true, ite_false]
      exact ⟨g6, by rw [sub_zero, sub_self, abs_zero]; positivity⟩
    · rw [ht]; simp only [ite_true]
      have t1 := abs_sub (val (s + a)) 1
      rw [abs_one] at t1
      obtain ⟨f, -, e⟩ := op_sub g6 f1 (by rw [v1]; exact (by linarith only [t1, c8] : _ ≤ (2 : ℝ)).trans (by norm_num))
      rw [v1] at e
      exact ⟨f, by linarith only [e, t1, c8, T]⟩
  obtain ⟨g7, e7⟩ := e7
  have κ : |(if k then 1 else 0 : ℝ)| ≤ 1 := by cases k <;> simp
  have c9 : |val t| ≤ 13 / 10 := by
    have t1 := abs_sub_abs_le_abs_sub (val t) (val (s + a) - if k then 1 else 0)
    have t2 := abs_sub (val (s + a)) (if k then 1 else 0 : ℝ)
    linarith only [t1, t2, e7, κ, c8]
  -- the sum against `g`
  have e8 : |(M : ℝ) * (val (d64 wLnHa) + val (d64 wLnHb)) - M * Real.log 2| ≤ 1 / 2 ^ 59 := by
    rw [← mul_sub]
    refine (Mathri.F64.pm hMr (show |val (d64 wLnHa) + val (d64 wLnHb) - Real.log 2| ≤ 1 / 2 ^ 70 + 1 / 2 ^ 108 from ?_)).trans
      (by norm_num)
    have := abs_add_le (val (d64 wLnHb) - (val (d64 wLnH) - val (d64 wLnHa) + val (d64 wLnL)))
      (val (d64 wLnH) + val (d64 wLnL) - Real.log 2)
    rw [show val (d64 wLnHb) - (val (d64 wLnH) - val (d64 wLnHa) + val (d64 wLnL)) +
      (val (d64 wLnH) + val (d64 wLnL) - Real.log 2) = val (d64 wLnHa) + val (d64 wLnHb) - Real.log 2 by ring] at this
    linarith only [this, hab, hlog2]
  have e9 : |val S + val t - g| ≤ 4 / 2 ^ 53 := by
    rw [show val S + val t - g = ((val t - (val (s + a) - if k then 1 else 0)) + (val (s + a) - (val s + val a)) +
        (val a - (val (m * d64 wLnHb) + val L)) + (val (m * d64 wLnHb) - M * val (d64 wLnHb))) +
        ((M * (val (d64 wLnHa) + val (d64 wLnHb)) - M * Real.log 2) + (val H + val L - Λ) + (Λ - ℓ) + 0) by
      rw [hg]; linarith only [u3, u1]]
    refine (abs_add_le _ _).trans ?_
    have t1 := abs_add4 (val t - (val (s + a) - if k then 1 else 0)) (val (s + a) - (val s + val a))
        (val a - (val (m * d64 wLnHb) + val L)) (val (m * d64 wLnHb) - M * val (d64 wLnHb))
    have t2 := abs_add4 (M * (val (d64 wLnHa) + val (d64 wLnHb)) - M * Real.log 2) (val H + val L - Λ) (Λ - ℓ) 0
    rw [abs_zero] at t2
    rw [vm] at e4 bB
    linarith only [t1, t2, e4, e5, e6, e7, e8, el, hΛ, bB, c5, c7, aΛ, T]
  have a1 := abs_sub_abs_le_abs_sub g (val S + val t)
  rw [abs_sub_comm] at a1
  have a2 := abs_add_le (val S) (val t)
  have a3 := abs_sub_abs_le_abs_sub (val S) (val (m * d64 wLnHa) + val H)
  obtain ⟨fP, fs, eP, es, bs⟩ := prod_core b fx g2 g7 (le_trans (by norm_num) hX1) (hX2.trans (by norm_num))
    (by linarith only [a1, a2, e9, hg1, c9]) (by linarith only [a3, r2, b0, bA, aH, T])
    (by linarith only [a1, a2, e9, hg1, c9])
  have eK : ext k b W x y m = x * S + (res b x S (x * S) + x * t) := by rw [ht]; rfl
  rw [eK]
  have aS : |val S| ≤ 2500 := by linarith only [a3, r2, b0, bA, aH, T]
  have XS := mul_le_mul_of_nonneg_left aS hX.le
  have Xt := mul_le_mul_of_nonneg_left c9 hX.le
  have b9 := abs_add_le (val (x * S)) (val (res b x S (x * S) + x * t))
  have b10 := abs_sub_abs_le_abs_sub (val (x * S)) (val x * val S)
  rw [abs_mul (val x), abs_of_pos hX] at b10
  obtain ⟨fr, vr, -⟩ := op_add fP fs (by
    have n1 : (2 : ℝ) ^ 420 * 10000 ≤ 2 ^ 1000 := by norm_num
    linarith only [b9, b10, eP, bs, XS, Xt, hX2, n1, hX])
  refine ⟨fr, _, vr, ?_⟩
  have e10 : |val x * (val S + val t) - val x * g| ≤ 4 / 2 ^ 53 * val x := by
    rw [← mul_sub, abs_mul, abs_of_pos hX]
    have := mul_le_mul_of_nonneg_left e9 hX.le; linarith only [this]
  have t := abs_sub_le (val (x * S) + val (res b x S (x * S) + x * t)) (val x * (val S + val t)) (val x * g)
  have Xg := mul_le_mul_of_nonneg_left hg1 hX.le
  linarith only [t, es, e10, XS, Xt, Xg, hX]

end Mathri.Special.RelEntr.F64
