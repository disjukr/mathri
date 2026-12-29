/-
The last roundings: `(x s₁) s₂` with `x` the rounded pair and two powers of two is within an ulp, also where it is subnormal
(`final_ok`).
-/
module

public import Mathri.Special.CompEllint3.F64.Pair
import Mathri.Special.F64.RootFaithful
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.TwoSum
import Mathri.F64.ModeNear
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RootFaithful (roundAt_sub_le_half_ulp)

set_option exponentiation.threshold 2000

variable {V v x : ℝ} {E : ℤ}

/-- The rounded pair. -/
theorem near_round (hE : -9 ≤ E) (V0 : 2 ^ E ≤ V) (V1 : V < 2 ^ (E + 1)) (hv : |v - V| ≤ 99 / 200 / 2 ^ 53 * V) :
    |Model.roundAt fmt v - V| ≤ 199 / 200 * 2 ^ (E - 52) := by
  have pE : (0 : ℝ) < 2 ^ E := by positivity
  have e1 : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have e2 : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have a := abs_le.1 hv
  rw [e1] at V1
  rw [e2]
  have Vp := pE.trans_le V0
  have v0 : 0 < v := by linarith only [a.1, Vp]
  rcases lt_or_ge v (2 ^ (E + 1)) with h | h
  · have r := roundAt_sub_le_half_ulp v0.ne' (E := E + 1) (by omega) (by rwa [abs_of_pos v0])
    rw [show E + 1 - 54 = E - 53 by ring, zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num] at r
    have b := abs_le.1 r
    exact abs_le.2 ⟨by linarith only [a.1, b.1, V1], by linarith only [a.2, b.2, V1]⟩
  · have g : OnGrid ((2 : ℝ) ^ (E + 1)) := by simpa using onGrid_of_int 1 (E + 1) (by norm_num) (by omega)
    have r := round_nearest g v
    rw [abs_sub_comm, abs_sub_comm _ v, abs_of_nonneg (sub_nonneg.2 h), e1] at r
    have b := abs_le.1 r
    exact abs_le.2 ⟨by linarith only [a.1, a.2, b.1, b.2, V1], by linarith only [a.1, a.2, b.1, b.2, V1]⟩

/-- The same where a multiple by `2^t` is subnormal. -/
theorem near_round_sub {t : ℤ} (V0 : 1 / 2 ^ 8 ≤ V) (hv : |v - V| ≤ 99 / 200 / 2 ^ 53 * V) (h : Model.roundAt fmt v * 2 ^ t < 2 ^ (-1022 : ℤ)) :
    |Model.roundAt fmt v - V| * 2 ^ t ≤ 1244 / 2500 * 2 ^ (-1074 : ℤ) := by
  have pt : (0 : ℝ) < 2 ^ t := by positivity
  have a := abs_le.1 hv
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have v0 : 0 < v := by linarith only [a.1, Vp]
  have eF : (2 : ℝ) ^ (-1022 - t) * 2 ^ t = 2 ^ (-1022 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have x1 : Model.roundAt fmt v < 2 ^ (-1022 - t) := lt_of_mul_lt_mul_right (h.trans_eq eF.symm) pt.le
  have hF : -9 < -1022 - t := by
    have g : OnGrid ((2 : ℝ) ^ (-9 : ℤ)) := by simpa using onGrid_of_int 1 (-9) (by norm_num) (by norm_num)
    have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-9 : ℤ) ≤ v by norm_num at V0 a ⊢; linarith only [V0, a.1])
    rw [roundAt_of_onGrid g] at this
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (this.trans_lt x1)
  have v1 : v < 2 ^ (-1022 - t) := by
    by_contra c
    have g : OnGrid ((2 : ℝ) ^ (-1022 - t)) := by simpa using onGrid_of_int 1 (-1022 - t) (by norm_num) (by omega)
    have := Model.roundAt_mono fmt (not_lt.1 c)
    rw [roundAt_of_onGrid g] at this
    exact absurd x1 (not_lt.2 this)
  have r := roundAt_sub_le_half_ulp v0.ne' (E := -1022 - t) (by omega) (by rwa [abs_of_pos v0])
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0) _ 54, show (2 : ℝ) ^ (54 : ℤ) = 2 ^ 54 by norm_num] at r
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) / 2 ^ 52 := by
    rw [show (-1074 : ℤ) = -1022 - 52 by norm_num, zpow_sub₀ (by norm_num)]; rfl
  rw [e74, ← eF]
  have F0 : (0 : ℝ) < 2 ^ (-1022 - t) := by positivity
  generalize (2 : ℝ) ^ (-1022 - t) = F at *
  have b := abs_le.1 r
  have c : |Model.roundAt fmt v - V| ≤ 1244 / 2500 / 2 ^ 52 * F := abs_le.2 ⟨by linarith only [a.1, a.2, b.1, v1, F0], by linarith only [a.1, a.2, b.2, v1, F0]⟩
  have := mul_le_mul_of_nonneg_right c pt.le
  linarith only [this]

/-- **Two scalings.** -/
theorem final_real {i j : ℤ} (V0 : 1 / 2 ^ 8 ≤ V) (hv : |v - V| ≤ 99 / 200 / 2 ^ 53 * V) (hj : j ≤ 0) :
    |Model.roundAt fmt (Model.roundAt fmt (Model.roundAt fmt v * 2 ^ i) * 2 ^ j) - V * 2 ^ i * 2 ^ j| ≤ ulp (V * 2 ^ i * 2 ^ j) := by
  have a := abs_le.1 hv
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have v0 : 1 / 2 ^ 9 ≤ v := by norm_num at V0 a ⊢; linarith only [V0, a.1]
  have x0 : 1 / 2 ^ 9 ≤ Model.roundAt fmt v := by
    have g : OnGrid ((2 : ℝ) ^ (-9 : ℤ)) := by simpa using onGrid_of_int 1 (-9) (by norm_num) (by norm_num)
    have := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-9 : ℤ) ≤ v by norm_num at v0 ⊢; exact v0)
    rw [roundAt_of_onGrid g] at this; norm_num at this ⊢; exact this
  have xg : Model.roundAt fmt (Model.roundAt fmt v) = Model.roundAt fmt v := roundAt_of_onGrid (onGrid_roundAt v)
  have pi : (0 : ℝ) < 2 ^ i := by positivity
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  have m0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have um := ulp64_ge_min (V * 2 ^ i * 2 ^ j)
  have half : ∀ y : ℝ, 0 ≤ y → y < 2 ^ (-1021 : ℤ) → |Model.roundAt fmt y - y| ≤ 1 / 2 * 2 ^ (-1074 : ℤ) := fun y y0 y1 => by
    rcases eq_or_lt_of_le y0 with h | h
    · rw [← h, roundAt_of_onGrid onGrid_zero, sub_zero, abs_zero]; positivity
    · have := roundAt_sub_le_half_ulp h.ne' (E := -1021) le_rfl (by rwa [abs_of_pos h])
      refine this.trans (le_of_eq ?_)
      rw [show (-1021 - 54 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]; ring
  have e21 : (2 : ℝ) ^ (-1021 : ℤ) = 2 * 2 ^ (-1022 : ℤ) := by
    rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have p22 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
  have x9 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Model.roundAt fmt v| := by
    rw [abs_of_nonneg (le_trans (by positivity) x0)]
    refine le_trans ?_ x0
    rw [show (1 : ℝ) / 2 ^ 9 = 2 ^ (-9 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have sub1 := fun t => near_round_sub (t := t) V0 hv
  obtain ⟨E, E1, E2⟩ := exists_mem_Ico_zpow Vp (by norm_num : (1 : ℝ) < 2)
  have hE : -9 ≤ E := by
    have : (2 : ℝ) ^ (-9 : ℤ) < 2 ^ (E + 1) := lt_of_lt_of_le (by norm_num) V0 |>.trans E2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  have nr := near_round hE E1 E2 hv
  generalize Model.roundAt fmt v = X at *
  generalize (2 : ℝ) ^ (-1074 : ℤ) = m at *
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) x0
  have pt : (2 : ℝ) ^ (i + j) = 2 ^ i * 2 ^ j := zpow_add₀ (by norm_num) _ _
  rcases le_or_gt (2 ^ (-1022 : ℤ)) (X * 2 ^ i) with h1 | h1
  · rw [roundAt_mul_two_zpow i x9 (by rwa [abs_of_pos (mul_pos X0 pi)]), xg]
    have e : X * 2 ^ i * 2 ^ j - V * 2 ^ i * 2 ^ j = (X - V) * 2 ^ (i + j) := by rw [pt]; ring
    rcases le_or_gt (2 ^ (-1022 : ℤ)) (X * 2 ^ i * 2 ^ j) with h2 | h2
    · rw [mul_assoc X, ← pt, roundAt_mul_two_zpow (i + j) x9 (by rwa [pt, ← mul_assoc, abs_of_pos (mul_pos (mul_pos X0 pi) pj)]), xg, pt, ← mul_assoc, e, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (i + j))]
      have u := ulp_ge_pow (v := V * 2 ^ i * 2 ^ j) (E := E + (i + j)) (by
        rw [abs_of_pos (by positivity), mul_assoc, ← pt, zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right E1 (by positivity))
      refine le_trans ?_ u
      rw [show E + (i + j) - 52 = (E - 52) + (i + j) by ring, zpow_add₀ (by norm_num) (E - 52)]
      refine mul_le_mul_of_nonneg_right (nr.trans ?_) (by positivity)
      linarith only [(by positivity : (0 : ℝ) < 2 ^ (E - 52))]
    · have h := half _ (by positivity) (h2.trans (by rw [e21]; linarith only [p22]))
      have s := sub1 (i + j) (by rwa [pt, ← mul_assoc])
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (i + j)), ← abs_mul, ← e] at s
      refine (abs_sub_le _ (X * 2 ^ i * 2 ^ j) _).trans ?_
      linarith only [h, s, um, m0]
  · have h := half _ (by positivity) (h1.trans (by rw [e21]; linarith only [p22]))
    have s := sub1 i h1
    rw [← abs_of_pos pi, ← abs_mul, sub_mul] at s
    have Y0 : 0 ≤ Model.roundAt fmt (X * 2 ^ i) := by
      have := Model.roundAt_mono fmt (show 0 ≤ X * 2 ^ i by positivity); rwa [roundAt_of_onGrid onGrid_zero] at this
    have Y1 : Model.roundAt fmt (X * 2 ^ i) ≤ 2 ^ (-1022 : ℤ) := by
      have g : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
      have := Model.roundAt_mono fmt h1.le; rwa [roundAt_of_onGrid g] at this
    have Yg : OnGrid (Model.roundAt fmt (X * 2 ^ i)) := onGrid_roundAt _
    generalize Model.roundAt fmt (X * 2 ^ i) = Y at *
    have d : |Y - V * 2 ^ i| ≤ 1 / 2 * m + 1244 / 2500 * m := by
      refine (abs_sub_le _ (X * 2 ^ i) _).trans ?_; linarith only [h, s]
    rcases eq_or_lt_of_le hj with j0 | j0
    · rw [j0, zpow_zero, mul_one, mul_one, roundAt_of_onGrid Yg]
      rw [j0, zpow_zero, mul_one] at um
      linarith only [d, um, m0]
    · have hj2 : (2 : ℝ) ^ j ≤ 1 / 2 := by
        calc (2 : ℝ) ^ j ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      have h2 := half (Y * 2 ^ j) (by positivity) (by
        have := mul_le_mul Y1 hj2 pj.le p22.le
        rw [e21]; exact this.trans_lt (by rw [mul_comm]; exact mul_lt_mul_of_pos_right (by norm_num) p22))
      have d2 : |Y * 2 ^ j - V * 2 ^ i * 2 ^ j| ≤ (1 / 2 * m + 1244 / 2500 * m) * (1 / 2) := by
        rw [← sub_mul, abs_mul, abs_of_pos pj]; exact mul_le_mul d hj2 pj.le (by positivity)
      refine (abs_sub_le _ (Y * 2 ^ j) _).trans ?_
      linarith only [h2, d2, um, m0]

/-- **The result from the pair and its scales.** -/
theorem final_ok {f : Binary64 → Binary64 → Scaled} (h : PairOk (99 / 200 / 2 ^ 53) f) {k n : Binary64} (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1)
    (fn : Fin64 n) (n1 : val n ≠ 1) (hp : 1 < val n → 1 / 2 ^ 537 ≤ val k) :
    Fin64 ((((f k n).v.1 + (f k n).v.2) * (f k n).s1) * (f k n).s2) ∧
      |val ((((f k n).v.1 + (f k n).v.2) * (f k n).s1) * (f k n).s2) - Mathri.Real.incP (val n) (val k ^ 2) (Real.pi / 2)| ≤
        ulp (Mathri.Real.incP (val n) (val k ^ 2) (Real.pi / 2)) := by
  obtain ⟨V, i, j, f1, f2, g1, g2, -, i1, -, j1, v1, v2, V0, V1, -, er, hP⟩ := h k n fk k0 k1 fn n1 hp
  rw [hP]
  generalize f k n = s at *
  obtain ⟨⟨a, c⟩, s1, s2⟩ := s
  dsimp only at *
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have e' := abs_le.1 er
  have big : (2 : ℝ) ^ 70 * 16 ≤ 2 ^ 1000 := by norm_num
  have pi2 : (2 : ℝ) ^ i ≤ 2 := by
    calc (2 : ℝ) ^ i ≤ 2 ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) i1
      _ = 2 := by norm_num
  have pj1 : (2 : ℝ) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) j1
  have pi : (0 : ℝ) < 2 ^ i := by positivity
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨fx, vx, ex⟩ := op_add f1 f2 (abs_le.2 ⟨by linarith only [e'.1, Vp, V1, big], by linarith only [e'.2, Vp, V1, big]⟩)
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have bx : |val (a + c)| ≤ 2 ^ 70 * 4 := by
    rw [abs_of_pos (by linarith only [e'.1, V0, Vp] : 0 < val a + val c)] at ex
    have w := abs_le.1 ex
    exact abs_le.2 ⟨by linarith only [w.1, e'.1, e'.2, V1, Vp, t0], by linarith only [w.2, e'.2, V1, Vp, t0]⟩
  have b1 : |val (a + c) * val s1| ≤ 2 ^ 70 * 8 := by
    rw [abs_mul, v1]; have := mul_le_mul bx pi2 pi.le (by positivity); linarith only [this]
  obtain ⟨fy, vy, ey⟩ := op_mul fx g1 (by linarith only [b1, big])
  have b2 : |val ((a + c) * s1) * val s2| ≤ 2 ^ 70 * 16 := by
    have w := abs_sub_abs_le_abs_sub (val ((a + c) * s1)) (val (a + c) * val s1)
    rw [abs_mul, v2, abs_of_pos pj]
    have := mul_le_mul (by linarith only [w, ey, b1, t0] : |val ((a + c) * s1)| ≤ 2 ^ 70 * 16) pj1 pj.le (by positivity)
    linarith only [this]
  obtain ⟨fz, vz, -⟩ := op_mul fy g2 (b2.trans big)
  refine ⟨fz, ?_⟩
  have R := final_real (i := i) (j := j) V0 er j1
  rw [vz, vy, vx, v2]
  rcases abs_choice (val s1) with h | h <;> rw [v1] at h
  · rw [← h]; exact R
  · have h' : val s1 = -2 ^ i := by linarith only [h]
    rw [h', mul_neg, Model.roundAt_neg_nearest, neg_mul, Model.roundAt_neg_nearest, mul_neg, neg_mul, ulp_neg, ← neg_sub', abs_neg]
    exact R

end Mathri.Special.CompEllint3.F64
