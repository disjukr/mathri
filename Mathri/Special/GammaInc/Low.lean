/-
Lower bounds of the one of `P` and `Q` that a program gets by a subtraction from 1, and upper bounds where a program returns 0
or 1 for them: for `a < 8` around `x = max(4, a)` (`Q_low8`, `Q_low1`, `P_low8`), next to the density (`Q_le_two`, `P_le_two`), and for
`a ≥ 8` where `aφ(x/a)` is large (`P_far`, `Q_far`).
-/
module

public import Mathri.Special.GammaInc.Top
public import Mathri.Special.GammaInc.Ser
import Mathri.Real.Stirling
import Mathri.Real.GammaBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real

theorem igamma_mono {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x ≤ y) : igamma a x ≤ igamma a y := by
  have := cmp ha hx hxy (F := fun _ => 0) (F' := fun _ => 0) (ε := 1) continuousOn_const
    (fun t _ => hasDerivAt_const t 0) (fun t ht => by
      rw [zero_sub, abs_neg, abs_of_pos (dens_pos ha (hx.trans ht.1)), one_mul])
  simp only [sub_zero, one_mul] at this
  linarith only [this, abs_nonneg (igamma a y - igamma a x)]

theorem igammac_anti {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x ≤ y) : igammac a y ≤ igammac a x := by
  have := igamma_mono ha hx hxy
  unfold igammac; linarith only [this]

/-- A chord of the convex `log Γ` above it, as a power. -/
private theorem gamma_chord {p q c a : ℝ} (hp : 0 < p) (h1 : p ≤ a) (h2 : a ≤ q) (hpq : p < q) (gp : Real.Gamma p ≤ 1) (hc : 1 ≤ c)
    (gq : Real.Gamma q ≤ c ^ (q - p)) : Real.Gamma a ≤ c ^ (a - p) := by
  have c0 : 0 < c := by linarith only [hc]
  have a0 : 0 < a := by linarith only [hp, h1]
  have q0 : 0 < q := by linarith only [hp, hpq]
  have d : 0 < q - p := by linarith only [hpq]
  have u1 : 0 ≤ (q - a) / (q - p) := div_nonneg (by linarith only [h2]) d.le
  have u2 : 0 ≤ (a - p) / (q - p) := div_nonneg (by linarith only [h1]) d.le
  have u3 : (q - a) / (q - p) + (a - p) / (q - p) = 1 := by rw [← add_div, div_eq_one_iff_eq d.ne']; ring
  have h := Real.convexOn_log_Gamma.2 (mem_Ioi.2 hp) (mem_Ioi.2 q0) u1 u2 u3
  have e : ((q - a) / (q - p)) • p + ((a - p) / (q - p)) • q = a := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [Function.comp_apply, smul_eq_mul] at h
  have l1 : Real.log (Real.Gamma p) ≤ 0 := Real.log_nonpos (Real.Gamma_pos_of_pos hp).le gp
  have l2 : Real.log (Real.Gamma q) ≤ (q - p) * Real.log c := by
    rw [← Real.log_rpow c0]; exact Real.log_le_log (Real.Gamma_pos_of_pos q0) gq
  have h3 := mul_le_mul_of_nonneg_left l1 (div_nonneg (by linarith only [h2] : 0 ≤ q - a) d.le)
  have h4 := mul_le_mul_of_nonneg_left l2 (div_nonneg (by linarith only [h1] : 0 ≤ a - p) d.le)
  have e4 : (a - p) / (q - p) * ((q - p) * Real.log c) = (a - p) * Real.log c := by field_simp
  rw [← Real.log_le_log_iff (Real.Gamma_pos_of_pos a0) (Real.rpow_pos_of_pos c0 _), Real.log_rpow c0]
  rw [e4] at h4
  linarith only [h, h3, h4]

theorem gamma_le_one {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 2) : Real.Gamma a ≤ 1 := by
  have := gamma_chord (c := 1) one_pos h1 h2 (by norm_num) (by rw [Real.Gamma_one]) le_rfl (by rw [Real.Gamma_two, Real.one_rpow])
  rwa [Real.one_rpow] at this

private theorem gnat (n : ℕ) : Real.Gamma (n + 1) = n.factorial := Real.Gamma_nat_eq_factorial n

theorem gamma_le_four {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 8) : Real.Gamma a ≤ 4 ^ (a - 1) := by
  refine gamma_chord one_pos h1 h2 (by norm_num) (by rw [Real.Gamma_one]) (by norm_num) ?_
  have := gnat 7
  norm_num [Nat.factorial] at this ⊢

/-- `Γ(a + 1) ≤ 4^(a-1)` for `1 ≤ a ≤ 4`. -/
private theorem gamma_succ {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 4) : Real.Gamma (a + 1) ≤ 4 ^ (a - 1) := by
  have := gamma_chord (p := 2) (q := 5) (c := 4) (a := a + 1) two_pos (by linarith only [h1]) (by linarith only [h2]) (by norm_num)
    (by rw [Real.Gamma_two]) (by norm_num) (by
      have := gnat 4
      norm_num [Nat.factorial] at this ⊢)
  rwa [show a + 1 - 2 = a - 1 by ring] at this

private theorem exp8 : (1 : ℝ) / 4096 ≤ Real.exp (-8) := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
  have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
  rw [← Real.exp_nat_mul] at this
  norm_num at this ⊢; linarith only [this]

private theorem exp4 : (18 : ℝ) / 1000 ≤ Real.exp (-4) := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
  have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  rw [← Real.exp_nat_mul] at this
  norm_num at this ⊢; linarith only [this]

/-- `Q` for `1 ≤ a ≤ 8`, up to `x = max(4, a)`. -/
theorem Q_low8 {a x : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 8) (hx : 0 < x) (h : x ≤ 4 ∨ 4 ≤ a ∧ x ≤ a) : 1 / 512 ≤ igammac a x := by
  have a0 : 0 < a := by linarith only [h1]
  have g0 := Real.Gamma_pos_of_pos a0
  have h5 := gamma_le_four h1 h2
  have p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (a - 1)
  rcases h with h | ⟨h4, h⟩
  · refine le_trans ?_ ((dens_le_Q h1 (by norm_num : (0 : ℝ) < 4)).trans (igammac_anti a0 hx h))
    unfold dens
    rw [le_div_iff₀ g0]
    have h6 := mul_le_mul_of_nonneg_left exp4 p.le
    linarith only [h5, h6, p]
  · refine le_trans ?_ ((dens_le_Q h1 (by norm_num : (0 : ℝ) < 8)).trans (igammac_anti a0 hx (h.trans h2)))
    unfold dens
    rw [le_div_iff₀ g0]
    have e : (8 : ℝ) ^ (a - 1) = 4 ^ (a - 1) * 2 ^ (a - 1) := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 : (8 : ℝ) ≤ 2 ^ (a - 1) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [h4] : (3 : ℝ) ≤ a - 1)
      norm_num at this ⊢; exact this
    rw [e]
    have h6 := mul_le_mul (mul_le_mul_of_nonneg_left h3 p.le) exp8 (by norm_num) (by positivity)
    linarith only [h5, h6]

/-- `Q` for `a < 1`, up to `x = 4`. -/
theorem Q_low1 {a x : ℝ} (ha : 0 < a) (h1 : a < 1) (hx : 0 < x) (hx4 : x ≤ 4) : 9 / 2500 * (4 ^ a * a) ≤ igammac a x := by
  refine le_trans ?_ (igammac_anti ha hx hx4)
  have c0 : (0 : ℝ) < 5 - a := by linarith only [h1]
  have c1 : (4 : ℝ) / 5 ≤ 4 / (5 - a) := div_le_div_of_nonneg_left (by norm_num) c0 (by linarith only [ha])
  have h : igamma a 4 ≤ 1 - 4 / (5 - a) * dens a 4 := by
    refine le_top (F := fun t => 1 - 4 / (5 - a) * dens a t) (F' := fun t => -(4 / (5 - a) * (((a - 1) / t - 1) * dens a t))) ha
      (by norm_num) (fun t ht => ?_) (fun t ht => ?_) ?_
    · have t0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
      exact (((hasDerivAt_dens t0).const_mul _).const_sub 1)
    · have ht4 : (4 : ℝ) ≤ t := ht
      have t0 : 0 < t := by linarith only [ht4]
      have d0 := dens_pos ha t0
      have k : 4 / (5 - a) * (1 - (a - 1) / t) ≤ 1 := by
        have : (1 - a) / t ≤ (1 - a) / 4 := div_le_div_of_nonneg_left (by linarith only [h1]) (by norm_num) ht4
        have e : (a - 1) / t = -((1 - a) / t) := by rw [← neg_div]; ring
        rw [div_mul_eq_mul_div, div_le_one c0, e]
        linarith only [this]
      have := mul_le_mul_of_nonneg_right k d0.le
      linarith only [this]
    · have := ((tendsto_dens a).const_mul (4 / (5 - a))).const_sub 1
      simpa using this
  have p4 : 0 < (4 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have hd : 18 / 4000 * (4 ^ a * a) ≤ dens a 4 := by
    have g1 := gamma_le_one (a := a + 1) (by linarith only [ha]) (by linarith only [h1])
    rw [Real.Gamma_add_one ha.ne'] at g1
    have g0 := Real.Gamma_pos_of_pos ha
    unfold dens
    rw [le_div_iff₀ g0, Real.rpow_sub (by norm_num), Real.rpow_one]
    have h6 := mul_le_mul_of_nonneg_left exp4 p4.le
    have h7 := mul_le_mul_of_nonneg_left g1 p4.le
    linarith only [h6, h7]
  have h7 := mul_le_mul c1 hd (by positivity) (by positivity)
  unfold igammac
  linarith only [h, h7]

/-- `P ≤ x^a/Γ(a+1)`. -/
theorem P_le_pow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : igamma a x ≤ x ^ a / Real.Gamma (a + 1) := by
  have g0 := Real.Gamma_pos_of_pos ha
  have h := le_zero (s := -1) ha hx (F := fun t => t ^ a / Real.Gamma (a + 1)) (F' := fun t => a * t ^ (a - 1) / Real.Gamma (a + 1))
    (fun t ht => ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).div_const _)) (fun t ht => ?_) ?_
  · linarith only [h]
  · have e : a * t ^ (a - 1) / Real.Gamma (a + 1) = t ^ (a - 1) * 1 / Real.Gamma a := by
      rw [Real.Gamma_add_one ha.ne']; field_simp
    have k : dens a t ≤ t ^ (a - 1) * 1 / Real.Gamma a := by
      unfold dens
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht.1 _).le) g0.le
      exact Real.exp_le_one_iff.2 (by linarith only [ht.1])
    rw [e]; linarith only [k]
  · have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at this
    have := (this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div_const (Real.Gamma (a + 1))
    simpa using this

private theorem ris_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∀ n, ris a n ≤ ris b n
  | 0 => le_rfl
  | n + 1 => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_le_mul (ris_le ha hab n) (by linarith only [hab]) (by linarith only [ha, n0]) (ris_pos (ha.trans_le hab) n).le

private theorem ser_ge {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (N : ℕ) (hN : x < a + N + 1) :
    x ^ a * Real.exp (-x) / Real.Gamma (a + 1) * serT a x N ≤ igamma a x := by
  have h := (ser_near ha hx N hN).1
  rw [xdens_eq hx] at h
  rw [Real.Gamma_add_one ha.ne']
  have g0 := Real.Gamma_pos_of_pos ha
  refine le_trans (le_of_eq ?_) h
  field_simp

private theorem P4 {a b c s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (h : c * Real.Gamma (a + 1) ≤ 4 ^ a)
    (hs : s ≤ ∑ k ∈ Finset.range (8 + 1), 4 ^ k / ris b k) (h5 : 1 / 5 ≤ c * (18 / 1000) * s) : 1 / 5 ≤ igamma a 4 := by
  refine le_trans ?_ (ser_ge ha (by norm_num) 8 (by push_cast; linarith only [ha]))
  have g0 := Real.Gamma_pos_of_pos (by linarith only [ha] : 0 < a + 1)
  have k1 : c * (18 / 1000) ≤ 4 ^ a * Real.exp (-4) / Real.Gamma (a + 1) := by
    rw [le_div_iff₀ g0]
    have := mul_le_mul h exp4 (by norm_num) (by positivity)
    linarith only [this]
  have k2 : s ≤ serT a 4 8 := by
    refine hs.trans (Finset.sum_le_sum fun k _ => ?_)
    exact div_le_div_of_nonneg_left (by positivity) (ris_pos ha k) (ris_le ha hab k)
  have s0 : 0 ≤ s := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (by positivity : 0 < c * (18 / 1000)) (not_le.1 hn)
    linarith only [this, h5]
  exact h5.trans (mul_le_mul k1 k2 s0 ((by positivity : 0 ≤ c * (18 / 1000)).trans k1))

private theorem lnG_le {a : ℝ} (ha : 4 ≤ a) : lnG a ≤ 1 / 40 := by
  have a0 : 0 < a := by linarith only [ha]
  have h := (abs_le.1 (abs_stirE_le a0)).2
  have hD : stirD ≤ 1 / 60 := by
    unfold stirD
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 8
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have h7 := pow_le_pow_left₀ (by norm_num) ha 7
  have h2 : stirD / (7 * a ^ 7) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]; norm_num at h7 ⊢; linarith only [hD, h7]
  have h3 : 1 / (12 * a) ≤ 1 / 48 := one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])
  have h4 : 1 / (1260 * a ^ 5) ≤ 1 / (360 * a ^ 3) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : 0 < a ^ 3 := by positivity
    have h16 := pow_le_pow_left₀ (by norm_num) ha 2
    nlinarith only [mul_le_mul_of_nonneg_left h16 this.le, this]
  have h5 : 0 ≤ 1 / (1680 * a ^ 7) := by positivity
  have e : lnG a = stirCorr a + stirE a := by unfold lnG stirE; ring
  rw [e]; unfold stirCorr
  linarith only [h, h2, h3, h4, h5]

/-- `P` for `a ≤ 8` from `x = max(4, a)` on. -/
theorem P_low8 {a x : ℝ} (ha : 0 < a) (h8 : a ≤ 8) (hx4 : 4 ≤ x) (hxa : a ≤ x) : 1 / 5 ≤ igamma a x := by
  have x0 : 0 < x := by linarith only [hx4]
  rcases le_or_gt a 1 with h1 | h1
  · refine le_trans ?_ (igamma_mono ha (by norm_num) hx4)
    refine P4 (b := 1) (c := 1) (s := 11.5) ha h1 one_pos ?_ ?_ (by norm_num)
    · rw [one_mul]
      exact (gamma_le_one (by linarith only [ha]) (by linarith only [h1])).trans (Real.one_le_rpow (by norm_num) ha.le)
    · norm_num [Finset.sum_range_succ, ris]
  · rcases le_or_gt a 4 with h4 | h4
    · refine le_trans ?_ (igamma_mono ha (by norm_num) hx4)
      refine P4 (b := 4) (c := 4) (s := 2.85) ha h4 (by norm_num) ?_ ?_ (by norm_num)
      · have := gamma_succ h1.le h4
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, le_div_iff₀ (by norm_num)] at this
        linarith only [this]
      · norm_num [Finset.sum_range_succ, ris]
    · refine le_trans ?_ (igamma_mono ha ha hxa)
      refine le_trans ?_ (ser_near ha ha 1 (by push_cast; linarith only [])).1
      have hs : (9 : ℝ) / 5 ≤ serT a a 1 := by
        unfold serT
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, ris, pow_zero, pow_one, zero_add, div_one, one_mul, Nat.cast_zero, add_zero]
        have : (4 : ℝ) / 5 ≤ a / (a + 1) := by rw [div_le_div_iff₀ (by norm_num) (by linarith only [ha])]; linarith only [h4]
        linarith only [this]
      have hd : (1 : ℝ) / 8 ≤ a * dens a a / a := by
        have e := dens_eq (l := 1) ha one_pos
        rw [mul_one] at e
        rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ ha.ne', e]
        have p : phi 1 = 0 := by unfold phi; rw [Real.log_one]; ring
        unfold ee
        rw [p, mul_zero, neg_zero, Real.exp_zero, div_one]
        have q0 : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by positivity)
        have q1 : √(2 * Real.pi * a) ≤ 7.1 := by
          rw [Real.sqrt_le_left (by norm_num)]
          nlinarith only [Real.pi_lt_d2, h8, Real.pi_pos, ha]
        have g : (39 : ℝ) / 40 ≤ Real.exp (-lnG a) := by
          have := Real.add_one_le_exp (-lnG a)
          linarith only [this, lnG_le h4.le]
        have r : 1 / 7.1 ≤ 1 / √(2 * Real.pi * a) := one_div_le_one_div_of_le q0 q1
        have := mul_le_mul r g (by norm_num) (by positivity)
        norm_num at this ⊢; linarith only [this]
      have := mul_le_mul hd hs (by norm_num) (le_trans (by norm_num) hd)
      norm_num at this ⊢; linarith only [this]

/-- `Q ≤ 2·x^(a-1)·e^-x/Γ(a)` for `a ≤ 8`, `x ≥ 16`. -/
theorem Q_le_two {a x : ℝ} (ha : 0 < a) (h8 : a ≤ 8) (hx : 16 ≤ x) : igammac a x ≤ 2 * dens a x := by
  have x0 : 0 < x := by linarith only [hx]
  rcases le_or_gt 1 a with h | h
  · refine Q_le_dens h x0 (by norm_num) ?_
    have : (a - 1) / x ≤ 1 / 2 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [h8, hx]
    linarith only [this]
  · have : 1 - dens a x ≤ igamma a x := by
      refine ge_top (F := fun t => 1 - dens a t) (F' := fun t => -(((a - 1) / t - 1) * dens a t)) ha x0 (fun t ht => ?_) (fun t ht => ?_) ?_
      · exact (hasDerivAt_dens (x0.trans_le ht)).const_sub 1
      · have t0 : 0 < t := x0.trans_le ht
        have := mul_nonneg (div_nonneg (by linarith only [h] : 0 ≤ 1 - a) t0.le) (dens_pos ha t0).le
        have e : (a - 1) / t = -((1 - a) / t) := by rw [← neg_div]; ring
        rw [e]; linarith only [this]
      · simpa using (tendsto_dens a).const_sub 1
    unfold igammac
    linarith only [this, (dens_pos ha x0).le]

/-- `P ≤ 2·x^a·e^-x/Γ(a+1)` for `x ≤ a/2`. -/
theorem P_le_two {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ a / 2) : igamma a x ≤ 2 * (x * dens a x / a) := by
  refine (P_le_xdens hx (by linarith only [h, ha])).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith only [h, ha]) ha]
  have := mul_nonneg (mul_nonneg hx.le (dens_pos ha hx).le) (by linarith only [h] : 0 ≤ a - 2 * x)
  linarith only [this]

private theorem phi_sq {l : ℝ} (hl : 0 < l) : phi l * l ≤ (l - 1) ^ 2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hl)
  rw [Real.log_inv] at h
  have h2 := mul_le_mul_of_nonneg_right h hl.le
  rw [sub_mul, inv_mul_cancel₀ hl.ne'] at h2
  unfold phi
  linarith only [h2]

private theorem ee_far {a d f : ℝ} (ha : 8 ≤ a) (hd : 0 < d) (h : 1 ≤ 6 * a * d ^ 2) (hf : 129 ≤ f) (l : ℝ) (e : f = a * phi l)
    (hG : Real.exp (-lnG a) ≤ 102 / 100) : ee a l * Real.exp (-lnG a) / d ≤ 1 / 2 ^ 180 := by
  have a0 : 0 < a := by linarith only [ha]
  have q0 : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by positivity)
  have q1 : 1 ≤ √(2 * Real.pi * a) * d := by
    rw [← Real.sqrt_sq hd.le, ← Real.sqrt_mul (by positivity), Real.one_le_sqrt]
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity : 0 ≤ a * d ^ 2)
    linarith only [h, this]
  have k : Real.exp (-f) ≤ 1 / 2 ^ 181 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 129
    rw [← Real.exp_nat_mul] at this
    have h3 := Real.exp_le_exp.2 hf
    norm_num at this ⊢; linarith only [this, h3]
  unfold ee
  rw [← e, div_mul_eq_mul_div, div_div]
  have h5 := mul_le_mul k hG (Real.exp_pos _).le (by positivity)
  refine (div_le_self (by positivity) q1).trans (h5.trans ?_)
  norm_num

/-- `P` where `aφ` is large. -/
theorem P_far {a l : ℝ} (ha : 8 ≤ a) (hl : 0 < l) (h1 : l < 1) (hf : 129 ≤ a * phi l) (hG : Real.exp (-lnG a) ≤ 102 / 100) :
    igamma a (a * l) ≤ 1 / 2 ^ 180 := by
  have a0 : 0 < a := by linarith only [ha]
  have d0 : 0 < 1 - l := by linarith only [h1]
  have h := P_le_xdens (a := a) (mul_pos a0 hl) (by nlinarith only [a0, h1])
  rw [dens_eq a0 hl] at h
  refine h.trans (le_trans (le_of_eq ?_) (ee_far ha d0 ?_ hf l rfl hG))
  · rw [show a - a * l = a * (1 - l) by ring]; field_simp
  · rcases le_or_gt l (1 / 2) with h2 | h2
    · nlinarith only [ha, h2, mul_nonneg a0.le (sq_nonneg (1 - l)), sq_nonneg (1 / 2 - l)]
    · have h3 := mul_le_mul_of_nonneg_left (phi_sq hl) a0.le
      have h4 := phi_nonneg hl
      nlinarith only [h3, hf, mul_nonneg (mul_nonneg a0.le h4) (by linarith only [h2] : 0 ≤ l - 1 / 2)]

/-- `Q` where `aφ` is large. -/
theorem Q_far {a l : ℝ} (ha : 8 ≤ a) (h1 : 1 < l) (hf : 129 ≤ a * phi l) (hG : Real.exp (-lnG a) ≤ 102 / 100) :
    igammac a (a * l) ≤ 1 / 2 ^ 180 := by
  have a0 : 0 < a := by linarith only [ha]
  have hl : 0 < l := by linarith only [h1]
  have d0 : 0 < l - 1 := by linarith only [h1]
  have h := Q_le_dens (a := a) (c := l / (l - 1)) (by linarith only [ha]) (mul_pos a0 hl) (div_pos hl d0).le (by
    have : (a - 1) / (a * l) ≤ 1 / l := by
      rw [div_le_div_iff₀ (mul_pos a0 hl) hl]; linarith only [hl]
    have h2 := mul_le_mul_of_nonneg_left this (div_pos hl d0).le
    have e : l / (l - 1) * (1 / l) = l / (l - 1) - 1 := by field_simp; ring
    linarith only [h2, e])
  rw [dens_eq a0 hl] at h
  refine h.trans (le_trans (le_of_eq ?_) (ee_far ha d0 ?_ hf l rfl hG))
  · field_simp
  · have h3 := mul_le_mul_of_nonneg_left (phi_sq hl) a0.le
    have h4 := phi_nonneg hl
    nlinarith only [h3, hf, mul_nonneg (mul_nonneg a0.le h4) d0.le]

end Mathri.Special.GammaInc
