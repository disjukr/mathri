/-
The series of `logit` next to `1/2` and its roundings.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogitFn
public import Mathri.Special.Logistic.Spec
import Mathri.Log.F64.AnyMode.NoFma.Sizes
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.FastData
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Main
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Ends
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Exprel.F64.AnyMode Mathri.Log
  Mathri.Log.LFN Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000


theorem big1 {a : ℝ} (h : a ≤ 2 ^ 200) : a ≤ 2 ^ (1023 : ℤ) :=
  h.trans ((zpow_natCast (2 : ℝ) 200).symm.le.trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

theorem tn {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- `u = 2x - 1`: exact when the test finds it small, and else `|2x - 1| ≥ 2^-14`. -/
theorem lg_u (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    let u := ExecFloat.Binary.sub (ExecFloat.Binary.add x x m) (ExecFloat.Binary.ofNatBits wOne) m
    let au := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat
    (au < wLgNear.toNat → Fin64 u ∧ val u = 2 * val x - 1 ∧ |val u| < 1 / 2 ^ 14) ∧
      (¬ au < wLgNear.toNat → 1 / 2 ^ 14 ≤ |2 * val x - 1|) ∧
      (val x = 1 / 2 → au < wLgNear.toNat ∧ au < 1) := by
  intro u au
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at v1
  have gx := onGrid_val fx
  obtain ⟨f2, v2⟩ := addM_exact m fx fx
    (by rw [abs_of_pos (by linarith only [h0] : 0 < val x + val x)]
        exact big1 (by linarith only [h1, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 199),
          (show (2 : ℝ) ^ 200 = 2 ^ 199 * 2 by rw [← pow_succ])]))
    (by rw [← two_mul]; exact onGrid_two_mul gx)
  obtain ⟨s, hs⟩ : ∃ v, v = ExecFloat.Binary.add x x m := ⟨_, rfl⟩
  rw [← hs] at f2 v2
  have us : u = ExecFloat.Binary.sub s (ExecFloat.Binary.ofNatBits wOne) m := by rw [hs]
  have b200 : (2 : ℝ) ≤ 2 ^ 200 := le_self_pow₀ (by norm_num) (by norm_num)
  have bsub : |val s - val (ExecFloat.Binary.ofNatBits wOne : Binary64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, v2]
    refine big1 ?_
    rw [abs_le]; exact ⟨by linarith only [h0, b200], by linarith only [h1, b200]⟩
  obtain ⟨fu, vu⟩ := subM_spec m f2 f1 bsub
  rw [← us] at fu vu
  rw [v1, v2] at vu
  have W := word_cmp fu (c := wLgNear.toNat) (by decide)
  rw [wa wLgNear.toNat (-14) (by decide) (by decide),
    show (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 by rw [zpow_neg, one_div]; norm_cast,
    ← word64_abs_toNat] at W
  have exact' : 1 / 4 ≤ val x → val u = 2 * val x - 1 := by
    intro h
    rw [vu, ← two_mul]
    have g : Model.roundAt fmt (2 * val x - 1) = 2 * val x - 1 :=
      sterbenz (onGrid_two_mul gx) onGrid_one (by linarith only [h1]) (by linarith only [h])
    have og : OnGrid (2 * val x - 1) := by rw [← g]; exact onGrid_roundAt _
    exact roundAtM_of_onGrid m og
  have low : val x < 1 / 4 → val u ≤ -(1 / 2) := by
    intro h
    have g : OnGrid (-(1 / 2) : ℝ) := by
      have := onGrid_neg (by
        simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num) : OnGrid ((2 : ℝ) ^ (-1 : ℤ)))
      rwa [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
    have := Model.roundAt_mono fmt (show val x + val x - 1 ≤ -(1 / 2) by linarith only [h]) m
    rwa [roundAtM_of_onGrid m g, ← vu] at this
  have key : au < wLgNear.toNat → |val u| < 1 / 2 ^ 14 := by
    intro h
    exact W.1 h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have k := key h
    have x4 : 1 / 4 ≤ val x := by
      by_contra c
      have := low (not_le.1 c)
      rw [abs_of_neg (by linarith only [this])] at k
      have c14 : (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 := by norm_num
      linarith only [k, this, c14]
    exact ⟨fu, exact' x4, k⟩
  · by_cases x4 : 1 / 4 ≤ val x
    · rw [← exact' x4]
      rcases (not_lt.1 h).eq_or_lt with c | c
      · exact (W.2.1 c.symm).ge
      · exact (W.2.2 c).le
    · have := not_le.1 x4
      have c14 : (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 := by norm_num
      rw [abs_of_neg (by linarith only [this])]
      linarith only [this, c14]
  · have u0 : val u = 0 := by rw [exact' (by rw [h]; norm_num), h]; norm_num
    have z : au < 1 := by
      show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat < 1
      rw [word64_abs_toNat]
      by_contra c
      exact val_ne_zero_of_word fu (by omega) u0
    exact ⟨lt_of_lt_of_le z (by decide), z⟩

/-- `|u| ≤ |log((1 + u)/(1 - u))|`, and the series of it to `u^3`. -/
theorem logit_u {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    |2 * x - 1| ≤ |logit x| := by
  have h1' : 0 < 1 - x := by linarith only [h1]
  have half : ∀ y : ℝ, 0 < y → y < 1 → 1 / 2 ≤ y → 2 * y - 1 ≤ Real.log (y / (1 - y)) := by
    intro y y0 y1 yh
    have y1' : 0 < 1 - y := by linarith only [y1]
    have q : 0 < y / (1 - y) := div_pos y0 y1'
    have := Real.one_sub_inv_le_log_of_pos q
    rw [inv_div] at this
    refine le_trans ?_ this
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ y0]
    have := mul_nonneg y0.le (show 0 ≤ 1 - y by linarith only [y1])
    have p : 0 ≤ (2 * y - 1) * (1 - y) := mul_nonneg (by linarith only [yh]) y1'.le
    linarith only [p, yh]
  unfold logit
  by_cases h : 1 / 2 ≤ x
  · have := half x h0 h1 h
    rw [abs_of_nonneg (by linarith only [h] : 0 ≤ 2 * x - 1), abs_of_nonneg (by linarith only [h, this])]
    exact this
  · have c := not_le.1 h
    have := half (1 - x) h1' (by linarith only [h0]) (by linarith only [c])
    rw [show 1 - (1 - x) = x by ring] at this
    have e : Real.log ((1 - x) / x) = -Real.log (x / (1 - x)) := by
      rw [← Real.log_inv, inv_div]
    rw [e] at this
    rw [abs_of_neg (by linarith only [c] : 2 * x - 1 < 0),
      abs_of_neg (by linarith only [c, this])]
    linarith only [this]

theorem atanh_series {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - Real.log (1 - u) - (2 * u + 2 * u ^ 3 / 3)| ≤ 4 * |u| ^ 5 := by
  have u1 : |u| < 1 := lt_of_le_of_lt hu (by norm_num)
  have a := Real.abs_log_sub_add_sum_range_le u1 4
  have b := Real.abs_log_sub_add_sum_range_le (x := -u) (by rwa [abs_neg]) 4
  rw [abs_neg, sub_neg_eq_add] at b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a b
  have bd : |u| ^ 5 / (1 - |u|) ≤ 2 * |u| ^ 5 := by
    rw [div_le_iff₀ (by linarith only [u1])]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |u|) by linarith only [hu])
      (pow_nonneg (abs_nonneg u) 5)
    linarith only [this]
  norm_num at a b
  have a' := abs_le.1 (a.trans bd)
  have b' := abs_le.1 (b.trans bd)
  rw [abs_le]
  constructor <;> nlinarith only [a'.1, a'.2, b'.1, b'.2]

/-- The last rounding: `V` within `2^-52 |v|` of `v` rounds within 4 ulp. -/
theorem round4 (m : Mode) {V v : ℝ} (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|)
    (h : |V - v| ≤ |v| / 2 ^ 52) : |Model.roundAt fmt V m - v| ≤ 4 * ulp v := by
  have v0 : 0 < |v| := lt_of_lt_of_le (two_zpow_pos _) hv
  have r := abs_round_le_ulp m V
  have small : |v| / 2 ^ 52 ≤ |v| := div_le_self v0.le (one_le_pow₀ (by norm_num))
  have Vb : |V| ≤ |v| * 2 := by
    have a := abs_sub_abs_le_abs_sub V v
    linarith only [a, h, small]
  have u1 : ulp V ≤ 2 * ulp v := by
    have a : ulp V ≤ ulp (v * 2 ^ (1 : ℤ)) := by
      refine Model.ulpAt_mono fmt ?_
      rw [zpow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Vb
    have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hv
    have low2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (1 : ℤ)| := by
      rw [zpow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [low, v0]
    rw [ulp_mul_two_zpow 1 low low2, zpow_one] at a
    linarith only [a]
  have u2 : |v| / 2 ^ 52 ≤ 2 * ulp v := by
    have := ulp_low' v
    have e : (1 : ℝ) / 2 ^ 53 * |v| * 2 = |v| / 2 ^ 52 := by ring
    linarith only [this, e]
  have a := abs_sub_le (Model.roundAt fmt V m) V v
  linarith only [a, r, u1, u2, h]

end Mathri.Special.Logistic.F64.AnyMode
