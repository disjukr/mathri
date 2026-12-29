/-
The binary64 `Ei` and `E₁` where the main paths of the programs end: `γ + log|x|` for subnormal `x` (`sub_spec`),
`E₁(x) < 2^-1074` from 740 on (`e1_tiny`), and `Ei(x) > 2^1024` from 717 on (`ei_big`).
-/
module

public import Mathri.Special.Expint.F64.Near
import Mathri.Special.Expint.F64.Cert.Ser
import Mathri.Special.F64.RootScale
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `E₁` below the subnormal numbers. -/
theorem e1_tiny {x : ℝ} (hx : 740 ≤ x) : 0 ≤ ExpintE1.expintE1R x ∧ ExpintE1.expintE1R x ≤ 2 ^ (-1074 : ℤ) := by
  have h0 : 0 < x := by linarith only [hx]
  refine ⟨ExpintE1.expintE1R_nonneg h0, (ExpintE1.expintE1R_le h0).trans ?_⟩
  have h1 : Real.exp (-x) ≤ 2 ^ (-1067 : ℤ) := by
    rw [← Real.le_log_iff_exp_le (two_zpow_pos _), Real.log_zpow]
    have := Mathri.Real.log2_lt
    push_cast; linarith only [this, hx]
  rw [div_le_iff₀ h0]
  calc Real.exp (-x) ≤ 2 ^ (-1067 : ℤ) := h1
    _ = 2 ^ (-1074 : ℤ) * 128 := by rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx]) (two_zpow_pos _).le

/-- `Ei` beyond the finite numbers. -/
theorem ei_big {x : ℝ} (hx : 717 ≤ x) : 2 ^ 1024 ≤ expintR x := by
  have m1 := expintR_sub_ge (by norm_num) hx
  have m2 := expintR_sub_ge (x := 1) (y := 716) (by norm_num) (by norm_num)
  have e1 := Real.exp_one_lt_d9
  -- `Ei(1) ≥ -7`
  have m3 : -7 ≤ expintR 1 := by
    have h := expintR_eq (x := 1) one_ne_zero
    have c := cR_eq (x := 1) one_pos
    have b1 := abs_bin_sub_le (n := 0) (σ := 1) (.inl rfl) (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) zero_le_one le_rfl
    have b2 := abs_bin_sub_le (n := 0) (σ := -1) (.inr rfl) (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) zero_le_one le_rfl
    have b3 := ExpintE1.expintE1R_le (x := 1) one_pos
    have b4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [Finset.sum_range_zero, sub_zero, one_mul] at b1
    rw [Finset.sum_range_zero, sub_zero, neg_one_mul] at b2
    have b1 := abs_le.1 b1
    have b2 := abs_le.1 b2
    rw [div_one] at b3
    rw [h, ← c]
    norm_num at b1 b2 ⊢; linarith only [b1.1, b2.2, b3, b4]
  -- `Ei(717) - Ei(716) ≥ (e^717 - e^716)/717`
  have m4 : Real.exp 717 / 717 - Real.exp 716 / 717 ≤ expintR 717 - expintR 716 := by
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => expintR t - Real.exp t / 717) (Real.exp t / t - Real.exp t / 717) t := fun t ht =>
      (hasDerivAt_expintR ht).sub ((Real.hasDerivAt_exp t).div_const 717)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc (716 : ℝ) 717)
      (fun t ht => (hd t (by linarith only [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (by linarith only [(interior_subset ht).1])).differentiableAt.differentiableWithinAt) (fun t ht => by
        have h0 : 0 < t := by linarith only [(interior_subset ht).1]
        rw [(hd t h0).deriv, sub_nonneg]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le h0 (interior_subset ht).2)
      (Set.left_mem_Icc.2 (by norm_num)) (Set.right_mem_Icc.2 (by norm_num)) (by norm_num : (716 : ℝ) ≤ 717)
    dsimp only at hm; linarith only [hm]
  have e2 : Real.exp 716 * 2.718 ≤ Real.exp 717 := by
    rw [show (717 : ℝ) = 716 + 1 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]) (Real.exp_pos _).le
  have e3 : 2 ^ 1034 * 1.28 ≤ Real.exp 717 := by
    have hl := Real.log_two_lt_d9
    rw [show (717 : ℝ) = 1034 * Real.log 2 + (717 - 1034 * Real.log 2) by ring, Real.exp_add]
    refine mul_le_mul ?_ ?_ (by norm_num) (Real.exp_pos _).le
    · rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 1034 by positivity), Real.log_pow]; norm_num
    · have := Real.add_one_le_exp (717 - 1034 * Real.log 2)
      norm_num at hl ⊢; linarith only [this, hl]
  have p : (2 : ℝ) ^ 1034 = 2 ^ 1024 * 1024 := by rw [show 1034 = 1024 + 10 by norm_num, pow_add]; norm_num
  rw [p] at e3
  have p0 : (0 : ℝ) < 2 ^ 1024 := by positivity
  generalize (2 : ℝ) ^ 1024 = q at *
  norm_num at m1 m2 m4 e2 e3 ⊢
  linarith only [m1, m2, m3, m4, e2, e3, p0, hx]

private theorem sub_const : |val (d64 wSh) + val (d64 wSl) + cR + 54 * Real.log 2| ≤ 1 / 2 ^ 90 := by
  obtain ⟨-, v1⟩ := of_decodes (w := wSh) (q := -5186560952721929 / 140737488355328) (by decide +kernel)
  obtain ⟨-, v2⟩ := of_decodes (w := wSl) (q := -3986263377586429 / 1267650600228229401496703205376) (by decide +kernel)
  rw [show val (d64 wSh) = _ from v1, show val (d64 wSl) = _ from v2]
  have h := abs_le.1 Cert.Ser.hC
  have k := (Rat.cast_le (K := ℝ)).2 (show |(-5186560952721929 / 140737488355328 + -3986263377586429 / 1267650600228229401496703205376 : ℚ) +
    Cert.Ser.C / 2 ^ 384 + 54 * (Mathri.Real.ln2N256 / 2 ^ 256)| ≤ 1 / 2 ^ 92 by decide +kernel)
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_256
  push_cast at k h
  have k := abs_le.1 k
  generalize (Cert.Ser.C : ℝ) / 2 ^ 384 = C at *
  have l1' : (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 ≤ Real.log 2 := by rw [div_le_iff₀ (by positivity)]; exact l1
  have l2' : Real.log 2 ≤ (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 + 1 / 2 ^ 255 := by
    rw [show (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 + 1 / 2 ^ 255 = (Mathri.Real.ln2N256 + 2) / 2 ^ 256 by ring, le_div_iff₀ (by positivity)]
    exact l2.le
  generalize (Mathri.Real.ln2N256 : ℝ) / 2 ^ 256 = N at *
  rw [abs_le]
  norm_num at h k l2' ⊢
  constructor <;> linarith only [h.1, h.2, k.1, k.2, l1', l2']

/-- **`γ + log a` for a subnormal `a`**, and a tiny `t0` more. -/
theorem sub_gen (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a : Binary64} (fa : Fin64 a) {t0 : ℝ} (hbin : |t0| ≤ 1 / 2 ^ 90)
    (h0 : 0 < val a) (h1 : val a ≤ 2 ^ (-1022 : ℤ)) :
    Fin64 (subF b W a) ∧ |val (subF b W a) - (t0 + Real.log (val a) - cR)| ≤ ulp (t0 + Real.log (val a) - cR) := by
  obtain ⟨fK, vK⟩ := of_decodes (w := 0x4350000000000000) (q := 2 ^ 54) (by decide +kernel)
  have vK : val (d64 0x4350000000000000) = 2 ^ (54 : ℤ) := by
    rw [show val (d64 0x4350000000000000) = _ from vK]; push_cast; norm_num
  have h53 : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (54 : ℤ) = 2 ^ (-968 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have hs : val a * 2 ^ (54 : ℤ) ≤ 2 ^ (-968 : ℤ) := by
    rw [← h53]; exact mul_le_mul_of_nonneg_right h1 (two_zpow_pos _).le
  have p54 := two_zpow_pos (54 : ℤ)
  obtain ⟨fX, vX⟩ := RootFaithful.scale_exact fa fK vK (RootFaithful.onGrid_scale_up (onGrid_val fa) (by norm_num))
    (by rw [abs_of_pos (mul_pos h0 p54)]; exact hs.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ val a := by
    obtain ⟨m, e, hm, -, he⟩ := onGrid_val fa
    have hm0 : 0 < m := by
      by_contra hc
      have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      have := mul_nonpos_of_nonpos_of_nonneg this (two_zpow_pos e).le
      rw [hm] at h0; linarith only [this, h0]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    rw [hm]
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
      _ ≤ _ := le_mul_of_one_le_left (two_zpow_pos e).le this
  have hlo : (2 : ℝ) ^ (-1020 : ℤ) ≤ val a * 2 ^ (54 : ℤ) := by
    rw [show (2 : ℝ) ^ (-1020 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ (54 : ℤ) by rw [← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right hmin p54.le
  have l2 := Mathri.Real.log2_lt
  have l2' := Mathri.Real.log2_gt
  have hL := Real.log_mul h0.ne' p54.ne'
  rw [Real.log_zpow] at hL
  have L1 := Real.log_le_log (two_zpow_pos _) hlo
  have L2 := Real.log_le_log (mul_pos h0 p54) hs
  rw [Real.log_zpow] at L1 L2
  push_cast at hL L1 L2
  set ℓ := Real.log (val a) with hℓ
  have hab : |Real.log (val (a * d64 0x4350000000000000))| = -(ℓ + 54 * Real.log 2) := by
    rw [vX, ← hL]; exact abs_of_nonpos (by linarith only [L2, l2'])
  obtain ⟨g1, g2, p, pd⟩ := lnPair_spec b hI fX (by rw [vX]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo)
    (by rw [hab]; norm_num; linarith only [L2, l2', hL])
  rw [hab] at p pd
  rw [vX, hL] at p
  obtain ⟨fh, vh⟩ := of_decodes (w := wSh) (q := -5186560952721929 / 140737488355328) (by decide +kernel)
  obtain ⟨fl, vl⟩ := of_decodes (w := wSl) (q := -3986263377586429 / 1267650600228229401496703205376) (by decide +kernel)
  have kS : |val (d64 wSh)| ≤ 37 := by rw [show val (d64 wSh) = _ from vh]; push_cast; rw [abs_of_nonpos (by norm_num)]; norm_num
  have kL : |val (d64 wSl)| ≤ 1 / 2 ^ 40 := by rw [show val (d64 wSl) = _ from vl]; push_cast; rw [abs_of_nonpos (by norm_num)]; norm_num
  have hc := sub_const
  have q1 := abs_le_of_sub p
  set rh := val (lnPair b W (a * d64 0x4350000000000000)).1
  set d := val (lnPair b W (a * d64 0x4350000000000000)).2
  have q2 : |rh| ≤ 712 := by
    have t2 := abs_sub (rh + d) d
    rw [add_sub_cancel_right] at t2
    rw [abs_of_nonpos (by linarith only [L2, l2', hL] : ℓ + 54 * Real.log 2 ≤ 0)] at q1
    norm_num at q1 t2 pd ⊢; linarith only [q1, t2, pd, L1, hL, l2]
  have q3 : |d| ≤ 1 / 2 := by norm_num at pd ⊢; linarith only [pd, L1, hL, l2]
  obtain ⟨f, w, vw, ew⟩ := pairSum_spec g1 g2 fh fl (by norm_num; linarith only [q2, kS]) (by norm_num at kL ⊢; linarith only [q3, kL])
  refine ⟨f, ?_⟩
  unfold subF
  rw [vw]
  have t := abs_add_le rh (val (d64 wSh))
  obtain ⟨V, hV⟩ : ∃ V, V = t0 + ℓ - cR := ⟨_, rfl⟩
  rw [← hV]
  have cc := abs_le.1 hc
  have bb := abs_le.1 hbin
  have kS1 := abs_le.1 kS
  have kL1 := abs_le.1 kL
  have vS : val (d64 wSh) ≤ -36 := by rw [show val (d64 wSh) = _ from vh]; push_cast; norm_num
  have hV1 : 512 ≤ |V| := by
    rw [hV, abs_of_nonpos]
    all_goals norm_num at cc bb kL1; linarith only [cc.1, cc.2, bb.1, bb.2, kL1.1, kL1.2, L1, L2, hL, l2, l2', kS1.1, kS1.2, vS]
  have hu := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  refine faithful ?_
  rw [show w - V = (w - (rh + d + val (d64 wSh) + val (d64 wSl))) + (rh + d - (ℓ + 54 * Real.log 2)) +
    (val (d64 wSh) + val (d64 wSl) + cR + 54 * Real.log 2) + -t0 by rw [hV]; ring]
  have t1 := abs_add_le ((w - (rh + d + val (d64 wSh) + val (d64 wSl))) + (rh + d - (ℓ + 54 * Real.log 2)) +
    (val (d64 wSh) + val (d64 wSl) + cR + 54 * Real.log 2)) (-t0)
  have t2 := abs_add_le ((w - (rh + d + val (d64 wSh) + val (d64 wSl))) + (rh + d - (ℓ + 54 * Real.log 2)))
    (val (d64 wSh) + val (d64 wSl) + cR + 54 * Real.log 2)
  have t3 := abs_add_le (w - (rh + d + val (d64 wSh) + val (d64 wSl))) (rh + d - (ℓ + 54 * Real.log 2))
  rw [abs_neg] at t1
  norm_num at t t1 t2 t3 ew p q2 q3 kS kL hc hbin hu ⊢
  linarith only [t, t1, t2, t3, ew, p, q2, q3, kS, kL, hc, hbin, hu, hV1, L1, hL, l2]

/-- **`Ei` at a subnormal `x`**, `a = |x|`. -/
theorem sub_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a : Binary64} (fa : Fin64 a) {x : ℝ} (hx : |x| = val a)
    (h0 : 0 < val a) (h1 : val a ≤ 2 ^ (-1022 : ℤ)) :
    Fin64 (subF b W a) ∧ |val (subF b W a) - (binR x + Real.log (val a) - cR)| ≤ ulp (binR x + Real.log (val a) - cR) := by
  have hbin : |binR x| ≤ 1 / 2 ^ 90 := by
    have h2 : |x| ≤ 1 / 2 ^ 100 := by
      rw [hx]
      refine h1.trans ?_
      rw [show (1 / 2 ^ 100 : ℝ) = 2 ^ (-100 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e1 := Real.exp_one_lt_d9
    have bb : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ t, 0 ≤ t → t ≤ 1 → |binR (σ * t)| ≤ 2.72 * t := fun σ hσ t t0 t1 => by
      have := abs_bin_sub_le (n := 0) hσ (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) t0 t1
      rwa [Finset.sum_range_zero, sub_zero] at this
    have hx1 : |x| ≤ 1 := h2.trans (by norm_num)
    have := (show |binR x| ≤ 2.72 * |x| from by
      rcases le_total 0 x with h | h
      · have := bb 1 (.inl rfl) x h (by rwa [abs_of_nonneg h] at hx1)
        rw [abs_of_nonneg h]; rwa [one_mul] at this
      · have := bb (-1) (.inr rfl) (-x) (by linarith only [h]) (by rwa [abs_of_nonpos h] at hx1)
        rw [abs_of_nonpos h]; rwa [neg_one_mul, neg_neg] at this)
    norm_num at h2 this ⊢; linarith only [h2, this]
  exact sub_gen b hI fa hbin h0 h1

end Mathri.Special.Expint.F64
