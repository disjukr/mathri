/-
The scaled paths of `cathetus` and `hypot3`, and their exact differences:

- `diff_exact`: `(a - s) - b` with `s = RN(a - b)` is the rest `a - b - s`, for `0 ≤ b ≤ a`;
- `pow_le_sqrt`: the faithful root does not go below a power of two that the exact root reaches;
- `scale_back`: a faithful root of the scaled sum, scaled back with one rounding, is faithful: also
  where the result is subnormal, and it is `+∞` only where `+∞` is within the bound.
-/
module

public import Mathri.Special.F64.RootFaithful
public import Mathri.F64.Ovf
public import Mathri.F64.Interval
public import Mathri.F64.Abs
import Mathri.F64.FastSum
import Mathri.F64.Next

@[expose] public section

namespace Mathri.Special.RootFaithful

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **The error of a difference**: `(P - s) - Q = P - Q - s` for `s = RN(P - Q)`. -/
theorem diff_exact {P Q : Binary64} (fP : Fin64 P) (fQ : Fin64 Q) (hQ : 0 ≤ val Q)
    (hQP : val Q ≤ val P) (hP : val P ≤ 2 ^ (1000 : ℤ)) (gP2 : OnGrid (val P / 2)) :
    Fin64 (P - Q) ∧ val (P - Q) = Model.roundAt fmt (val P - val Q) ∧ Fin64 ((P - (P - Q)) - Q) ∧
      val ((P - (P - Q)) - Q) = val P - val Q - val (P - Q) := by
  have e2 : (8 : ℝ) * 2 ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have T0 := two_zpow_pos (1000 : ℤ)
  have big : ∀ v : ℝ, |v| ≤ 4 * 2 ^ (1000 : ℤ) → |v| ≤ 2 ^ (1023 : ℤ) := fun v hv => by
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at e2 T0 hv
    linarith only [hv, e2, T0]
  have hP0 : 0 ≤ val P := hQ.trans hQP
  have fs : Fin64 (P - Q) := sub_fin fP fQ (big _ (by
    rw [abs_of_nonneg (by linarith only [hQP])]
    linarith only [hQ, hP, T0]))
  have vs := sub_val fs
  have s0 : 0 ≤ val (P - Q) := vs ▸ roundAt_nonneg (by linarith only [hQP])
  have sP : val (P - Q) ≤ val P := by
    rw [vs]
    conv_rhs => rw [← roundAt_of_onGrid (onGrid_val fP)]
    exact Model.roundAt_mono fmt (by linarith only [hQ])
  -- `P - s` is exact
  have ex : Model.roundAt fmt (val P - val (P - Q)) = val P - val (P - Q) := by
    by_cases hh : 2 * val Q ≤ val P
    · have h2 : val P / 2 ≤ val (P - Q) := by
        rw [vs, ← roundAt_of_onGrid gP2]
        exact Model.roundAt_mono fmt (by linarith only [hh])
      exact sterbenz (onGrid_val fP) (onGrid_val fs) (by linarith only [h2]) (by linarith only [sP, hP0])
    · have e : Model.roundAt fmt (val P - val Q) = val P - val Q :=
        sterbenz (onGrid_val fP) (onGrid_val fQ) (by linarith only [hh, hQ]) (by linarith only [hQP, hP0])
      rw [vs, e, show val P - (val P - val Q) = val Q by ring, roundAt_of_onGrid (onGrid_val fQ)]
  have f1 : Fin64 (P - (P - Q)) := sub_fin fP fs (big _ (by
    rw [abs_of_nonneg (by linarith only [sP])]; linarith only [s0, hP, T0]))
  have v1 : val (P - (P - Q)) = val P - val (P - Q) := by rw [sub_val f1, ex]
  have gerr : OnGrid (val P - val Q - val (P - Q)) := by
    have := add_err_onGrid (onGrid_val fP) (onGrid_neg (onGrid_val fQ))
    rwa [← sub_eq_add_neg, ← vs] at this
  have eq : val (P - (P - Q)) - val Q = val P - val Q - val (P - Q) := by rw [v1]; ring
  have hsl : |val P - val (P - Q) - val Q| ≤ 4 * 2 ^ (1000 : ℤ) := by
    rw [abs_le]; constructor <;> linarith only [s0, sP, hQ, hQP, hP, T0]
  have f2 : Fin64 ((P - (P - Q)) - Q) := sub_fin f1 fQ (big _ (v1 ▸ hsl))
  exact ⟨fs, vs, f2, by rw [sub_val f2, eq, roundAt_of_onGrid gerr]⟩

/-- **The root does not go below a power of two.** -/
theorem pow_le_sqrt {w : Binary64} {v S : ℝ} {e : ℤ} (vw : val w = Model.roundAt fmt v)
    (bre : |v - S| ≤ S / 2 ^ 100) (vsq : val (ExecFloat.Binary.sqrt w) = Model.roundAt fmt (Real.sqrt (val w)))
    (he : -511 ≤ e) (he' : e ≤ 1000) (hS : (2 : ℝ) ^ e ≤ Real.sqrt S) (hS0 : 0 < S) :
    (2 : ℝ) ^ e ≤ val (ExecFloat.Binary.sqrt w) := by
  have h2e : (2 : ℝ) ^ (2 * e) = 2 ^ e * 2 ^ e := by
    rw [two_mul, zpow_add₀ (by norm_num)]
  have hS' : (2 : ℝ) ^ (2 * e) ≤ S := by
    have := mul_self_le_mul_self (two_zpow_pos e).le hS
    rwa [← h2e, Real.mul_self_sqrt hS0.le] at this
  have hw : (2 : ℝ) ^ (2 * e) ≤ val w := by
    rw [vw]
    refine roundAt_ge_pow (by omega) ?_
    have h1 := abs_le.1 bre
    have hp := two_zpow_pos (2 * e)
    generalize (2 : ℝ) ^ (2 * e) = q at hS' hp ⊢
    nlinarith only [h1.1, hS', hp]
  rw [vsq, ← roundAt_of_onGrid (show OnGrid ((2 : ℝ) ^ e) by
    simpa using onGrid_of_int 1 e (by norm_num) (by omega))]
  refine Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le ?_)
  rw [sq, ← h2e]; exact hw

set_option maxRecDepth 8000 in
/-- **Scaling back** with one rounding. -/
theorem scale_back {Z K : Binary64} {h : ℝ} {m : ℤ} (fZ : Fin64 Z) (fK : Fin64 K)
    (vK : val K = 2 ^ (-m)) (h0 : 0 < h) (hZ : (2 : ℝ) ^ (-470 : ℤ) ≤ val Z) (hm : -800 ≤ m) (hm' : m ≤ 800)
    (hhm : (2 : ℝ) ^ (-470 : ℤ) ≤ h * 2 ^ m)
    (hz : |val Z - h * 2 ^ m| ≤ ulp (h * 2 ^ m))
    (hp : (2 : ℝ) ^ (-1022 + m) ≤ h * 2 ^ m → (2 : ℝ) ^ (-1022 + m) ≤ val Z) :
    (Fin64 (Z * K) ∧ val (Z * K) = Model.roundAt fmt (val Z * 2 ^ (-m)) ∧ |val (Z * K) - h| ≤ ulp h) ∨
      (Z * K = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        (Model.posMaxFinite fmt).toReal < val Z * 2 ^ (-m) ∧
        (Model.posMaxFinite fmt).toReal < h + ulp h) := by
  have pm := two_zpow_pos m
  have pn := two_zpow_pos (-m)
  have e1 : (2 : ℝ) ^ m * 2 ^ (-m) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have Z0 : 0 < val Z := (two_zpow_pos _).trans_le hZ
  have hy0 : 0 < val Z * 2 ^ (-m) := mul_pos Z0 pn
  have eh : h * 2 ^ m * 2 ^ (-m) = h := by rw [mul_assoc, e1, mul_one]
  have hhm0 : 0 < h * 2 ^ m := mul_pos h0 pm
  -- `|Z/2^m - h| ≤ ulp (h 2^m) / 2^m`
  have hz' : |val Z * 2 ^ (-m) - h| ≤ ulp (h * 2 ^ m) * 2 ^ (-m) := by
    have := mul_le_mul_of_nonneg_right hz pn.le
    rwa [← abs_of_pos pn, ← abs_mul, sub_mul, eh, abs_of_pos pn] at this
  obtain ⟨c, hc, huc, hlt, -⟩ := ulp_spec h
  rw [abs_of_pos h0] at hlt
  have key : |Model.roundAt fmt (val Z * 2 ^ (-m)) - h| ≤ ulp h ∧ val Z * 2 ^ (-m) ≤ h + ulp h := by
    by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ h
    · have hn' : (2 : ℝ) ^ (-1022 + m) ≤ h * 2 ^ m := by
        rw [zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right hn pm.le
      have hZm : (2 : ℝ) ^ (-1022 : ℤ) ≤ val Z * 2 ^ (-m) := by
        have := mul_le_mul_of_nonneg_right (hp hn') pn.le
        rwa [← zpow_add₀ (by norm_num), add_neg_cancel_right] at this
      have hZn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val Z :=
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hZ
      have ex : Model.roundAt fmt (val Z * 2 ^ (-m)) = val Z * 2 ^ (-m) := by
        rw [roundAt_mul_two_zpow (-m) (by rwa [abs_of_pos Z0]) (by rwa [abs_of_pos hy0]),
          roundAt_of_onGrid (onGrid_val fZ)]
      have hE : -1021 ≤ c + 53 + m := by
        have h1 : h * 2 ^ m < 2 ^ (c + 53 + m) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (c + 53) m]; exact mul_lt_mul_of_pos_right hlt pm
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hhm.trans_lt h1)
        omega
      have hu : ulp (h * 2 ^ m) ≤ 2 ^ (c + m) := by
        have := ulp_le_of_lt (v := h * 2 ^ m) (E := c + 53 + m) hhm0.ne' hE (by
          rw [abs_of_pos hhm0, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (c + 53) m]
          exact mul_lt_mul_of_pos_right hlt pm)
        rwa [show c + 53 + m - 53 = c + m by ring] at this
      have hu' : ulp (h * 2 ^ m) * 2 ^ (-m) ≤ ulp h := by
        have := mul_le_mul_of_nonneg_right hu pn.le
        rwa [← zpow_add₀ (by norm_num), add_neg_cancel_right, ← huc] at this
      rw [ex]
      have := hz'.trans hu'
      exact ⟨this, by linarith only [(abs_le.1 this).2]⟩
    · push Not at hn
      have hu : ulp (h * 2 ^ m) ≤ 2 ^ (-1075 + m) := by
        have hE : -1021 ≤ -1022 + m := by
          have h1 : h * 2 ^ m < 2 ^ (-1022 + m) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-1022) m]; exact mul_lt_mul_of_pos_right hn pm
          have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hhm.trans_lt h1)
          omega
        have := ulp_le_of_lt (v := h * 2 ^ m) (E := -1022 + m) hhm0.ne' hE (by
          rw [abs_of_pos hhm0, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-1022) m]
          exact mul_lt_mul_of_pos_right hn pm)
        rwa [show -1022 + m - 53 = -1075 + m by ring] at this
      have hu' : ulp (h * 2 ^ m) * 2 ^ (-m) ≤ 2 ^ (-1075 : ℤ) := by
        have := mul_le_mul_of_nonneg_right hu pn.le
        rwa [← zpow_add₀ (by norm_num), add_neg_cancel_right] at this
      have hc' : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp h := huc ▸ zpow_le_zpow_right₀ (by norm_num) hc
      have h74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
        rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      have d := hz'.trans hu'
      have h22 : (2 : ℝ) ^ (-1022 : ℤ) + 2 ^ (-1075 : ℤ) ≤ 2 ^ (-1021 : ℤ) := by
        rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
        have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith only [this]
      have r := roundAt_sub_le_half_ulp hy0.ne' (E := -1021) le_rfl (by
        rw [abs_of_pos hy0]; linarith only [(abs_le.1 d).2, hn, h22])
      rw [show (-1021 : ℤ) - 54 = -1075 by norm_num] at r
      refine ⟨?_, by linarith only [(abs_le.1 d).2, hc', h74, two_zpow_pos (-1075 : ℤ)]⟩
      have := abs_sub_le (Model.roundAt fmt (val Z * 2 ^ (-m))) (val Z * 2 ^ (-m)) h
      linarith only [this, r, d, hc', h74]
  rcases mul_ovf fZ fK (by rw [vK]; exact hy0) with ⟨f, v⟩ | ⟨e, big⟩
  · rw [vK] at v
    exact .inl ⟨f, v, v ▸ key.1⟩
  · rw [vK] at big
    exact .inr ⟨e, big, big.trans_le key.2⟩

/-- A grid number at least `2^k` is a multiple of `2^(k-52)`. -/
theorem grid_mult {v : ℝ} {k : ℤ} (hv : OnGrid v) (h : (2 : ℝ) ^ k ≤ |v|) :
    ∃ n : ℤ, v = n * 2 ^ (k - 52) := by
  obtain ⟨m, e, hm, hm', he⟩ := hv
  have pe := two_zpow_pos e
  have hm53 : |(m : ℝ)| < 2 ^ (53 : ℤ) := by
    rw [← Int.cast_abs]; exact_mod_cast hm'
  have h1 : (2 : ℝ) ^ k < 2 ^ (53 + e) := by
    refine h.trans_lt ?_
    rw [hm, abs_mul, abs_of_pos pe, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) 53 e]
    exact mul_lt_mul_of_pos_right hm53 pe
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  refine ⟨m * 2 ^ (e - (k - 52)).toNat, ?_⟩
  push_cast
  rw [hm, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- **An exact scaling** by a power of two. -/
theorem scale_exact {x K : Binary64} {m : ℤ} (fx : Fin64 x) (fK : Fin64 K) (vK : val K = 2 ^ m)
    (g : OnGrid (val x * 2 ^ m)) (hb : |val x * 2 ^ m| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (x * K) ∧ val (x * K) = val x * 2 ^ m := by
  have f : Fin64 (x * K) := mul_fin fx fK (by
    rw [vK]; exact hb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨f, by rw [mul_val f, vK, roundAt_of_onGrid g]⟩

/-- Scaling up stays on the grid. -/
theorem onGrid_scale_up {v : ℝ} {m : ℤ} (hv : OnGrid v) (hm : 0 ≤ m) : OnGrid (v * 2 ^ m) := by
  obtain ⟨a, e, h, h', he⟩ := hv
  refine ⟨a, e + m, ?_, h', by omega⟩
  rw [h, mul_assoc, ← zpow_add₀ (by norm_num)]

/-- Scaling down stays on the grid above `2^k`, `k + m ≥ -1022`. -/
theorem onGrid_scale_down {v : ℝ} {k m : ℤ} (hv : OnGrid v) (h : (2 : ℝ) ^ k ≤ |v|)
    (hk : -1022 ≤ k + m) : OnGrid (v * 2 ^ m) := by
  obtain ⟨n, hn⟩ := grid_mult hv h
  obtain ⟨a, e, ha, ha', he⟩ := hv
  by_cases hm : 0 ≤ m
  · exact onGrid_scale_up ⟨a, e, ha, ha', he⟩ hm
  have pe := two_zpow_pos e
  have hm53 : |(a : ℝ)| < 2 ^ (53 : ℤ) := by rw [← Int.cast_abs]; exact_mod_cast ha'
  by_cases hem : -1074 ≤ e + m
  · exact ⟨a, e + m, by rw [ha, mul_assoc, ← zpow_add₀ (by norm_num)], ha', hem⟩
  -- `a = n·2^(k-52-e)`: a smaller mantissa
  have hke : e ≤ k - 52 := by omega
  have e1 : (a : ℝ) = n * 2 ^ (k - 52 - e).toNat := by
    have : (a : ℝ) * 2 ^ e = n * 2 ^ (k - 52 - e).toNat * 2 ^ e := by
      rw [← ha, hn, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 2; omega
    exact mul_right_cancel₀ pe.ne' this
  have e2 : a = n * 2 ^ (k - 52 - e).toNat := by exact_mod_cast e1
  refine ⟨n, k - 52 + m, ?_, ?_, by omega⟩
  · rw [hn, mul_assoc, ← zpow_add₀ (by norm_num)]
  · have : |n| ≤ |a| := by
      rw [e2, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (by
        rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ (by norm_num))
    omega

/-- **The root of a perturbed square** does not exceed the number. -/
theorem sqrt_le_of_sq {c v : ℝ} (hc : OnGrid c) (hc0 : (2 : ℝ) ^ (-400 : ℤ) ≤ c)
    (hc1 : c ≤ 2 ^ (500 : ℤ)) (hv0 : 0 < v) (hv : v ≤ c ^ 2 * (1 + 1 / 2 ^ 100)) :
    Model.roundAt fmt (Real.sqrt (Model.roundAt fmt v)) ≤ c := by
  have c0 : 0 < c := (two_zpow_pos _).trans_le hc0
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow c0 (one_lt_two (α := ℝ))
  have hEl : -400 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hc0.trans_lt hE2)
    omega
  have hEu : E ≤ 500 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE1.trans hc1)
  have pE := two_zpow_pos (E - 53)
  refine rn_le_of_lt hc hE1 ?_
  rw [Real.sqrt_lt' (by linarith only [c0, pE])]
  -- `T = 2^(E-53)`; everything in units of `T`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ (E - 53) := ⟨_, rfl⟩
  rw [← hT]
  have T0 : 0 < T := hT ▸ pE
  have pw : ∀ j : ℤ, (2 : ℝ) ^ (E + j) = 2 ^ (j + 53) * T := fun j => by
    rw [hT, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have e0 : (2 : ℝ) ^ E = 2 ^ 53 * T := by
    have := pw 0
    rwa [add_zero, zero_add, show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num] at this
  have e1 : (2 : ℝ) ^ (E + 1) = 2 ^ 54 * T := by
    rw [pw 1]; norm_num
  have cl : 2 ^ 53 * T ≤ c := e0 ▸ hE1
  have cu : c ≤ 2 ^ 54 * T - 2 * T := by
    obtain ⟨n, hn⟩ := grid_mult hc (k := E) (by rwa [abs_of_pos c0])
    have eg : (2 : ℝ) ^ (E - 52) = 2 * T := by
      rw [hT, show E - 52 = E - 53 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
    rw [eg] at hn
    have h2 : c < 2 ^ 54 * T := e1 ▸ hE2
    have : (n : ℝ) < 2 ^ 53 := by
      have : (n : ℝ) * (2 * T) < 2 ^ 53 * (2 * T) := by
        rw [← hn]; linarith only [h2]
      exact lt_of_mul_lt_mul_right this (by linarith only [T0])
    have : n ≤ 2 ^ 53 - 1 := by
      have : n < 2 ^ 53 := by exact_mod_cast this
      omega
    have : (n : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 * T by linarith only [T0])
    rw [← hn] at this
    linarith only [this]
  have e2 : (2 : ℝ) ^ (2 * E + 1) = 2 ^ 107 * T ^ 2 := by
    have : (2 : ℝ) ^ (2 * E + 1) = (2 ^ E) ^ 2 * 2 := by
      rw [zpow_add_one₀ (by norm_num), sq, ← zpow_add₀ (by norm_num), two_mul]
    rw [this, e0]; ring
  have e3 : (2 : ℝ) ^ (2 * E + 2) = 2 ^ 108 * T ^ 2 := by
    rw [show 2 * E + 2 = 2 * E + 1 + 1 by ring, zpow_add_one₀ (by norm_num), e2]; ring
  have T2 : 0 < T ^ 2 := pow_pos T0 2
  have c2u : c ^ 2 ≤ (2 ^ 54 * T - 2 * T) ^ 2 := pow_le_pow_left₀ c0.le cu 2
  have c2u' : c ^ 2 ≤ 2 ^ 108 * T ^ 2 - 2 ^ 55 * T ^ 2 := by
    refine c2u.trans ?_
    linarith only [T2]
  have err : ∀ (j : ℤ), v < 2 ^ j → -1021 ≤ j → Model.roundAt fmt v ≤ v + 2 ^ (j - 54) := fun j h hj => by
    have := roundAt_sub_le_half_ulp hv0.ne' hj (by rwa [abs_of_pos hv0])
    linarith only [(abs_le.1 this).2]
  by_cases h1 : v < 2 ^ (2 * E + 1)
  · have := err _ h1 (by omega)
    have e4 : (2 : ℝ) ^ (2 * E + 1 - 54) = T ^ 2 * 2 ^ 53 := by
      rw [zpow_sub₀ (by norm_num), e2]; norm_num; ring
    have cc : 2 ^ 53 * T * T ≤ c * T := mul_le_mul_of_nonneg_right cl T0.le
    have c2 : c ^ 2 ≤ 2 ^ 108 * T ^ 2 := by linarith only [c2u', T2]
    rw [e4] at this
    have : (c + T) ^ 2 = c ^ 2 + 2 * (c * T) + T ^ 2 := by ring
    linarith only [‹(c + T) ^ 2 = _›, ‹Model.roundAt fmt v ≤ v + T ^ 2 * 2 ^ 53›, hv, c2, cc, T2]
  · have h2 : v < 2 ^ (2 * E + 2) := by
      rw [e3]; linarith only [hv, c2u', T2]
    have := err _ h2 (by omega)
    have e4 : (2 : ℝ) ^ (2 * E + 2 - 54) = T ^ 2 * 2 ^ 54 := by
      rw [zpow_sub₀ (by norm_num), e3]; norm_num; ring
    rw [e4] at this
    have cl' : 11 * 2 ^ 50 * T ≤ c := by
      by_contra h
      have := pow_le_pow_left₀ c0.le (not_le.1 h).le 2
      rw [e2] at h1
      linarith only [this, not_lt.1 h1, hv, T2]
    have cc : 11 * 2 ^ 50 * T * T ≤ c * T := mul_le_mul_of_nonneg_right cl' T0.le
    have c2 : c ^ 2 ≤ 2 ^ 108 * T ^ 2 := by linarith only [c2u', T2]
    have : (c + T) ^ 2 = c ^ 2 + 2 * (c * T) + T ^ 2 := by ring
    linarith only [‹(c + T) ^ 2 = _›, ‹Model.roundAt fmt v ≤ v + T ^ 2 * 2 ^ 54›, hv, c2, cc, T2]

/-- `|x|` of a finite `x` is the value of its word without the sign. -/
theorem abs_eq_wordVal {x : Binary64} (hx : Fin64 x) :
    |val x| = wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  rw [← val_abs hx, ← toNatBits_abs64]
  exact val_eq_wordVal (abs_fin hx) (by rw [toNatBits_abs64]; exact Nat.mod_lt _ (by norm_num))

/-- The word of a power of two. -/
theorem wordVal_pow {j : ℕ} (hj : 1 ≤ j) : wordVal (j * 2 ^ 52) = 2 ^ ((j : ℤ) - 1023) := by
  have h : ¬ j * 2 ^ 52 < 2 ^ 52 := by
    have := Nat.mul_le_mul_right (2 ^ 52) hj
    omega
  unfold wordVal wordAbs
  rw [ite_eq_right h, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero,
    show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- A word `60` binades below another is a magnitude below `2^-59` times it. -/
theorem wordVal_gap {a b : ℕ} (h : b + 60 * 2 ^ 52 < a) : wordVal b ≤ wordVal a / 2 ^ 59 := by
  have hE : b / 2 ^ 52 + 60 ≤ a / 2 ^ 52 := by
    have := Nat.div_le_div_right (c := 2 ^ 52) h.le
    rwa [Nat.add_mul_div_right _ _ (by norm_num)] at this
  have ha : ¬ a < 2 ^ 52 := by omega
  have hb : wordVal b < 2 ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1022) := by
    unfold wordVal
    split_ifs with hs
    · rw [Nat.div_eq_of_lt hs]
      have : (b : ℝ) < 2 ^ 52 := by exact_mod_cast hs
      refine (mul_lt_mul_of_pos_right this (two_zpow_pos (-1074))).trans_le ?_
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact le_of_eq (by norm_num)
    · exact (wordAbs_bounds b).2
  have h1 : (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ wordVal a := by
    unfold wordVal; rw [ite_eq_right ha]; exact (wordAbs_bounds a).1
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right hb.le (by positivity)) (le_trans ?_ h1)
  rw [show (2 : ℝ) ^ 59 = 2 ^ (59 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- A word no more than `60` binades below another is a magnitude at least `2^-62` times it. -/
theorem wordVal_close {a b : ℕ} (h : a ≤ b + 60 * 2 ^ 52) (ha : 62 * 2 ^ 52 ≤ a) :
    wordVal a ≤ wordVal b * 2 ^ 62 := by
  have na : ¬ a < 2 ^ 52 := by omega
  have nb : ¬ b < 2 ^ 52 := by omega
  have hE : a / 2 ^ 52 ≤ b / 2 ^ 52 + 60 := by
    have := Nat.div_le_div_right (c := 2 ^ 52) h
    rwa [Nat.add_mul_div_right _ _ (by norm_num)] at this
  unfold wordVal
  rw [ite_eq_right na, ite_eq_right nb]
  refine (wordAbs_bounds a).2.le.trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (wordAbs_bounds b).1 (by positivity)))
  rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

end Mathri.Special.RootFaithful
