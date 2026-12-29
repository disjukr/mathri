/-
Where `P` or `Q` vanishes in binary64: both are at most `e^(-W)` beyond `x = a` (`P_le_exp`, `Q_le_exp`; `Q_small` for `a ≤ 1`), and
`0` and `1` are then within 8 ulp (`near0`). Two different doubles beyond `2^498` are always that far apart (`W_wide`).
-/
module

public import Mathri.Special.GammaInc.Cmp
public import Mathri.F64.Result
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Low
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.SmallK
import Mathri.Special.GammaInc.ExpReal
import Mathri.Real.Stirling
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Filter Topology Set

set_option exponentiation.threshold 2000

private theorem lnG_ge {a : ℝ} (ha : 1 ≤ a) : Real.exp (-lnG a) ≤ 102 / 100 := by
  have a0 : 0 < a := by linarith only [ha]
  have h := (abs_le.1 (abs_stirE_le a0)).1
  have hD : stirD ≤ 1 / 60 := by
    unfold stirD
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 8
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have p : ∀ n : ℕ, 1 ≤ a ^ n := fun n => one_le_pow₀ ha
  have h2 : stirD / (7 * a ^ 7) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hD, p 7]
  have h3 : 0 ≤ 1 / (12 * a) := by positivity
  have h4 : 0 ≤ 1 / (1260 * a ^ 5) := by positivity
  have h5 : 1 / (1680 * a ^ 7) ≤ 1 / 1680 := one_div_le_one_div_of_le (by norm_num) (by linarith only [p 7])
  have h6 : 1 / (360 * a ^ 3) ≤ 1 / 360 := one_div_le_one_div_of_le (by norm_num) (by linarith only [p 3])
  have e : lnG a = stirCorr a + stirE a := by unfold lnG stirE; ring
  have u : -(1 / 100) ≤ lnG a := by rw [e]; unfold stirCorr; linarith only [h, h2, h3, h4, h5, h6]
  have k : Real.exp (-lnG a) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (by linarith only [u])
  have q := Real.add_one_le_exp (-(1 / 100 : ℝ))
  have m : Real.exp (1 / 100) * Real.exp (-(1 / 100)) = 1 := by rw [← Real.exp_add]; simp
  have E0 := Real.exp_pos (1 / 100 : ℝ)
  have := mul_le_mul_of_nonneg_left q E0.le
  linarith only [k, this, m, E0]

/-- `x·p(x)/|x - a| ≤ e^(-W)` for `W ≥ 1`. -/
private theorem xdens_le_exp {a x : ℝ} (ha : 1 ≤ a) (x0 : 0 < x) (hW : 1 ≤ a * phi (x / a)) : x * dens a x ≤ |x - a| * Real.exp (-(a * phi (x / a))) := by
  have a0 : 0 < a := by linarith only [ha]
  have l0 : 0 < x / a := div_pos x0 a0
  have hx : a * (x / a) = x := mul_div_cancel₀ _ a0.ne'
  have d := dens_eq a0 l0
  rw [hx] at d
  have r0 : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have e : x * dens a x = a * (Real.exp (-(a * phi (x / a))) * Real.exp (-lnG a)) / √(2 * Real.pi * a) := by
    rw [d]; unfold ee; field_simp
  have hd : |x - a| = a * |x / a - 1| := by
    rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0, mul_sub, hx, mul_one]
  generalize x / a = l at *
  have E0 := Real.exp_pos (-(a * phi l))
  -- the main inequality
  have key : 102 / 100 ≤ |l - 1| * √(2 * Real.pi * a) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by have := Real.pi_pos; positivity)]
    have s : 1 / 2 ≤ a * (l - 1) ^ 2 ∨ l ≤ 1 / 2 := by
      rcases le_or_gt l (1 / 2) with h | h
      · exact .inr h
      · refine .inl ?_
        have g : phi l ≤ 2 * (l - 1) ^ 2 := by
          have k := Real.one_sub_inv_le_log_of_pos l0
          have j : l + l⁻¹ - 2 = (l - 1) ^ 2 * l⁻¹ := by field_simp; ring
          have i : l⁻¹ ≤ 2 := by rw [inv_le_comm₀ l0 two_pos]; linarith only [h]
          have := mul_le_mul_of_nonneg_left i (sq_nonneg (l - 1))
          unfold phi; linarith only [k, j, this]
        have := mul_le_mul_of_nonneg_left g a0.le
        linarith only [this, hW]
    have P := Real.pi_gt_three
    rcases s with s | s
    · have := mul_le_mul P.le s (by norm_num) Real.pi_pos.le
      linarith only [this]
    · have q : 1 / 4 ≤ (l - 1) ^ 2 := by nlinarith only [s]
      have := mul_le_mul q (mul_le_mul P.le ha zero_le_one Real.pi_pos.le) (by norm_num) (sq_nonneg _)
      linarith only [this]
  rw [e, hd, div_le_iff₀ r0]
  have m := mul_le_mul_of_nonneg_left (lnG_ge ha) E0.le
  have n := mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left key E0.le)) a0.le
  linarith only [n]

/-- **`P ≤ e^(-W)` below `a`.** -/
theorem P_le_exp {a x : ℝ} (ha : 1 ≤ a) (x0 : 0 < x) (hx : x < a) (hW : 1 ≤ a * phi (x / a)) : igamma a x ≤ Real.exp (-(a * phi (x / a))) := by
  have d0 : 0 < a - x := by linarith only [hx]
  have h := xdens_le_exp ha x0 hW
  rw [abs_sub_comm, abs_of_pos d0] at h
  refine (P_le_xdens x0 hx).trans ?_
  rw [div_le_iff₀ d0]; linarith only [h]

/-- **`Q ≤ e^(-W)` above `a`.** -/
theorem Q_le_exp {a x : ℝ} (ha : 1 ≤ a) (hx : a < x) (hW : 1 ≤ a * phi (x / a)) : igammac a x ≤ Real.exp (-(a * phi (x / a))) := by
  have d0 : 0 < x - a := by linarith only [hx]
  have x0 : 0 < x := by linarith only [hx, ha]
  have h := xdens_le_exp ha x0 hW
  rw [abs_of_pos d0] at h
  refine (Q_le_dens ha x0 (c := x / (x - a)) (by positivity) ?_).trans ?_
  · rw [show x / (x - a) * (1 - (a - 1) / x) = (x - a + 1) / (x - a) by field_simp; ring, le_div_iff₀ d0]; linarith only []
  · rw [div_mul_eq_mul_div, div_le_iff₀ d0]; linarith only [h]

/-- `Q ≤ p` for `a ≤ 1`. -/
theorem Q_le_dens1 {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (hx : 0 < x) : igammac a x ≤ dens a x := by
  have h := ge_top a0 hx (F := fun t => 1 - dens a t) (F' := fun t => -(((a - 1) / t - 1) * dens a t))
    (fun t ht => ((hasDerivAt_dens (hx.trans_le ht)).const_sub 1)) (fun t ht => by
      have t0 := hx.trans_le ht
      have h1 : 0 ≤ (1 - a) / t * dens a t := mul_nonneg (div_nonneg (by linarith only [a1]) t0.le) (dens_pos a0 t0).le
      have e : (a - 1) / t = -((1 - a) / t) := by ring
      rw [e]; linarith only [h1]) (by simpa using (tendsto_dens a).const_sub 1)
  unfold igammac
  linarith only [h]

/-- `1/Γ(a) ≤ 2.72·a`. -/
theorem inv_Gamma_le {a : ℝ} (a0 : 0 < a) : 1 / Real.Gamma a ≤ 272 / 100 * a := by
  have h := (xdens_le_P a0 one_pos).trans (igamma_le_one a0 zero_le_one)
  rw [div_le_one a0, one_mul] at h
  unfold dens at h
  rw [Real.one_rpow, one_mul] at h
  have e : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have G := Real.Gamma_pos_of_pos a0
  rw [div_le_iff₀ G] at h ⊢
  have k := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
  have j := mul_le_mul_of_nonneg_left (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 272 / 100)) (mul_pos a0 G).le
  rw [e] at k; linarith only [k, j]

/-- **`Q` for `a ≤ 1 ≤ x`**, `W = x - a·ln x`. -/
theorem Q_small {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x1 : 1 ≤ x) : igammac a x ≤ 272 / 100 * a * Real.exp (-(x - a * Real.log x)) := by
  have x0 : 0 < x := by linarith only [x1]
  refine (Q_le_dens1 a0 a1 x0).trans ?_
  have e : Real.exp (-(x - a * Real.log x)) = x ^ a * Real.exp (-x) := by
    rw [Real.rpow_def_of_pos x0, ← Real.exp_add]; ring_nf
  have r : x ^ (a - 1) ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le x1 (by linarith only [])
  have E0 := Real.exp_pos (-x)
  unfold dens
  rw [e, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul (inv_Gamma_le a0) (mul_le_mul_of_nonneg_right r E0.le) (by positivity) (by positivity)

theorem exp_744 {W : ℝ} (h : 744 ≤ W) : 3 * Real.exp (-W) ≤ 1 / 2 ^ 1071 := by
  have k : Real.exp (-W) ≤ Real.exp (-(1073 * Real.log 2)) := Real.exp_le_exp.2 (by linarith only [h, Real.log_two_lt_d9])
  have e : Real.exp (-(1073 * Real.log 2)) = 1 / 2 ^ 1073 := by
    rw [Real.exp_neg, show (1073 : ℝ) * Real.log 2 = ((1073 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
  have n : (3 : ℝ) * (1 / 2 ^ 1073) ≤ 1 / 2 ^ 1071 := by norm_num
  linarith only [k, e, n]

/-- **0 and 1 where the function vanishes.** -/
theorem near0 {z o : Binary64} (hz : Fin64 z ∧ val z = 0) (ho : Fin64 o ∧ val o = 1) {v : ℝ} (v0 : 0 ≤ v) (h : v ≤ 1 / 2 ^ 1071) :
    Close64 z v 3 ∧ Close64 o (1 - v) 3 := by
  have u : ∀ r : ℝ, (1 : ℝ) / 2 ^ 1074 ≤ ulp r := fun r => by
    obtain ⟨c, hc, e, -⟩ := ulp_spec r
    rw [e]
    refine le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two hc)
    rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have n : (2 : ℝ) ^ (3 : ℤ) * (1 / 2 ^ 1074) = 1 / 2 ^ 1071 := by norm_num
  have w : ∀ r : ℝ, v ≤ 2 ^ (3 : ℤ) * ulp r := fun r => (h.trans n.ge).trans (mul_le_mul_of_nonneg_left (u r) (by positivity))
  refine ⟨.inl ⟨hz.1, ?_⟩, .inl ⟨ho.1, ?_⟩⟩
  · rw [hz.2, zero_sub, abs_neg, abs_of_nonneg v0]; exact w _
  · rw [ho.2, sub_sub_cancel, abs_of_nonneg v0]; exact w _

/-- **Different doubles beyond `2^498`.** -/
theorem W_wide {a x : ℝ} (ga : OnGrid a) (gx : OnGrid x) (a1 : 1 ≤ a) (x0 : 0 < x) (h : 2 ^ 498 < a ∨ 2 ^ 498 < x) (hne : x ≠ a) : 744 ≤ a * phi (x / a) := by
  have a0 : 0 < a := by linarith only [a1]
  have l0 : 0 < x / a := div_pos x0 a0
  change 744 ≤ a * expT (x / a)
  rcases le_or_gt (2 ^ 490) a with ha | ha
  · have key : 1 / 2 ^ 112 ≤ expT (x / a) := by
      by_cases hf : x / a ≤ 72 / 100 ∨ 138 / 100 ≤ x / a
      · exact le_trans (by norm_num) (expT_far l0 hf)
      · rw [not_or, not_le, not_le] at hf
        have s := sep ga gx a1 (by have := (lt_div_iff₀ a0).1 hf.1; linarith only [this, a0]) hne
        obtain ⟨d, hd⟩ : ∃ d, d = x / a - 1 := ⟨_, rfl⟩
        have e : x - a = d * a := by rw [hd]; field_simp
        rw [e, abs_mul, abs_of_pos a0] at s
        have s' := le_of_mul_le_mul_right s a0
        have t := expT_ge (d := d) (by linarith only [hf.1, hd]) (by linarith only [hf.2, hd])
        rw [show 1 + d = x / a by rw [hd]; ring] at t
        have q : (1 / 2 ^ 54) ^ 2 ≤ d ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (by positivity) s' 2
        have m := mul_le_mul q (show (1 : ℝ) / 4 ≤ 1 / 2 - d / 3 by linarith only [hf.2, hd]) (by norm_num) (sq_nonneg _)
        exact le_trans (by norm_num) (m.trans t)
    exact le_trans (by norm_num) (mul_le_mul ha key (by positivity) a0.le)
  · have hx : 2 ^ 498 < x := h.resolve_left (not_lt.2 (ha.le.trans (by norm_num)))
    have l : 64 ≤ x / a := by
      rw [le_div_iff₀ a0]
      have n : (64 : ℝ) * 2 ^ 490 ≤ 2 ^ 498 := by norm_num
      linarith only [n, hx, ha]
    have := mul_le_mul_of_nonneg_left (expT_large l) a0.le
    rw [show a * (x / a / 2) = x / 2 by field_simp] at this
    have n : (1488 : ℝ) ≤ 2 ^ 498 := by norm_num
    linarith only [this, hx, n]

/-- `W` for a tiny `x`. -/
theorem W_tiny {a x : ℝ} (a3 : 3 ≤ a) (x0 : 0 < x) (h : x ≤ 1 / 2 ^ 460) : 744 ≤ a * phi (x / a) := by
  have a0 : 0 < a := by linarith only [a3]
  have l0 : 0 < x / a := div_pos x0 a0
  have k : Real.log (x / a) ≤ -(460 * Real.log 2) := by
    rw [← show Real.log (1 / 2 ^ 460) = -(460 * Real.log 2) by rw [one_div, Real.log_inv, Real.log_pow]; norm_num]
    exact Real.log_le_log l0 ((div_le_self x0.le (by linarith only [a3])).trans h)
  have := Real.log_two_gt_d9
  have p : 300 ≤ phi (x / a) := by unfold phi; linarith only [k, this, l0]
  exact le_trans (by norm_num) (mul_le_mul a3 p (by norm_num) a0.le)

end Mathri.Special.GammaInc
