/-
`x^a·e^-x/Γ(a+1)` for `0 < a < 8` with `z = a + 16`, where Stirling's form of `Γ(z+1)` is good (`xdens_shift`):

    x^a·e^-x/Γ(a+1) = e^-E'·(a+1)…(a+16)/(√(2πz)·G(z)),   E' = z·log z - 16 + (x - a - a·log x)

and what `E'` says of `x` and of `P` and `Q` (`shE_x`, `P_sh`, `Q_sh`).
-/
module

public import Mathri.Special.GammaInc.Cmp
public import Mathri.Special.GammaInc.Ser
import Mathri.Special.GammaInc.GStar
import Mathri.Special.GammaInc.Low
import Mathri.Special.GammaInc.Top
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics

/-- `E'`. -/
noncomputable def shE (a x : ℝ) : ℝ := (a + 16) * Real.log (a + 16) - 16 + (x - a - a * Real.log x)

theorem gamma_ris {a : ℝ} (ha : 0 < a) : ∀ n : ℕ, Real.Gamma (a + n + 1) = ris a n * Real.Gamma (a + 1)
  | 0 => by simp [ris]
  | n + 1 => by
    have : 0 < a + n + 1 := by positivity
    rw [ris, show a + ((n + 1 : ℕ) : ℝ) + 1 = a + n + 1 + 1 by push_cast; ring, Real.Gamma_add_one this.ne', gamma_ris ha n]; ring

theorem xdens_shift {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * dens a x / a = Real.exp (-shE a x) * (1 / √(2 * Real.pi * (a + 16))) * Real.exp (-lnG (a + 16)) * ris a 16 := by
  have z0 : 0 < a + 16 := by linarith only [ha]
  have h := dens_eq (l := 1) z0 one_pos
  rw [mul_one, div_one] at h
  have p1 : phi 1 = 0 := by unfold phi; rw [Real.log_one]; ring
  have hz := xdens_eq (a := a + 16) z0
  rw [h, ee, p1, mul_zero, neg_zero, Real.exp_zero, eq_div_iff (Real.Gamma_pos_of_pos z0).ne'] at hz
  have g := gamma_ris ha 16
  push_cast at g
  rw [Real.Gamma_add_one z0.ne'] at g
  have G0 := Real.Gamma_pos_of_pos (by linarith only [ha] : 0 < a + 1)
  have k : 1 / √(2 * Real.pi * (a + 16)) * Real.exp (-lnG (a + 16)) * ris a 16 * Real.Gamma (a + 1) =
      (a + 16) ^ (a + 16) * Real.exp (-(a + 16)) := by
    rw [← hz, mul_assoc _ (ris a 16), ← g]; ring
  rw [xdens_eq hx, div_div, mul_comm (Real.Gamma a), ← Real.Gamma_add_one ha.ne', div_eq_iff G0.ne',
    show ∀ A B C D E : ℝ, A * B * C * D * E = A * (B * C * D * E) by intros; ring, k, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos z0,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold shE; ring

/-- `z·log z - 16`, `z = a + 16`. -/
theorem zlog_mem {a : ℝ} (ha : 0 < a) (h8 : a < 8) : 0 ≤ (a + 16) * Real.log (a + 16) - 16 ∧ (a + 16) * Real.log (a + 16) - 16 ≤ 64 := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have l3 : Real.log (24 : ℝ) ≤ 10 / 3 := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (24 : ℝ) ≤ 2 ^ 5 * (3 / 4))
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    push_cast at h1; linarith only [h1, h2, l2']
  have k1 : 1 ≤ Real.log (a + 16) := by
    have h1 := Real.log_le_log (by norm_num) (by linarith only [ha] : (2 : ℝ) ^ 4 ≤ a + 16)
    rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, l2]
  have k2 := (Real.log_le_log (by linarith only [ha]) (by linarith only [h8] : a + 16 ≤ 24)).trans l3
  constructor
  · have := mul_le_mul_of_nonneg_left k1 (by linarith only [ha] : 0 ≤ a + 16); linarith only [this, ha]
  · have := mul_le_mul (by linarith only [h8] : a + 16 ≤ 24) k2 (by linarith only [k1]) (by norm_num); linarith only [this]

/-- `a·log x ≤ x/4 + 20`. -/
theorem alog_le {a x : ℝ} (ha : 0 < a) (h8 : a < 8) (hx : 0 < x) : a * Real.log x ≤ x / 4 + 20 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 32)
  rw [Real.log_div hx.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h1
  push_cast at h1
  have h2 : Real.log x ≤ x / 32 + 5 / 2 := by linarith only [h1, Real.log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2 ha.le
  have h4 := mul_le_mul_of_nonneg_right h8.le (by linarith only [hx] : 0 ≤ x / 32 + 5 / 2)
  linarith only [h3, h4]

/-- `E'` grows like `x`. -/
theorem shE_x {a x : ℝ} (ha : 0 < a) (h8 : a < 8) (hx : 0 < x) : 3 / 4 * x - 28 ≤ shE a x := by
  have h1 := (zlog_mem ha h8).1
  have h2 := alog_le ha h8 hx
  unfold shE; linarith only [h1, h2, h8]

theorem shE_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 ≤ shE a x := by
  have l := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at l
  have l1 := mul_le_mul_of_nonneg_left l ha.le
  have l2 : a * (x / a - 1) = x - a := by field_simp
  rw [l2] at l1
  have k1 := mul_le_mul_of_nonneg_left (Real.log_le_log ha (by linarith only : a ≤ a + 16)) ha.le
  have k2 : 1 ≤ Real.log (a + 16) := by
    have h1 := Real.log_le_log (by norm_num) (by linarith only [ha] : (2 : ℝ) ^ 4 ≤ a + 16)
    rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, Real.log_two_gt_d9]
  unfold shE; linarith only [l1, k1, k2]

theorem ris16_mem {a : ℝ} (ha : 0 < a) (h8 : a < 8) : 1 ≤ ris a 16 ∧ ris a 16 ≤ 2 ^ 64 := by
  have h1 : ∀ n, 1 ≤ ris a n ∧ ris a n ≤ ris 8 n := fun n => by
    induction n with
    | zero => simp [ris]
    | succ n ih =>
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨one_le_mul_of_one_le_of_one_le ih.1 (by linarith only [ha, n0]),
        mul_le_mul ih.2 (by linarith only [h8]) (by linarith only [ha, n0]) (zero_le_one.trans (ih.1.trans ih.2))⟩
  exact ⟨(h1 16).1, (h1 16).2.trans (by norm_num [ris])⟩

/-- The density where `E'` is large. -/
private theorem dens_sh {a x : ℝ} (ha : 0 < a) (h8 : a < 8) (hx : 0 < x) (h : 149 ≤ shE a x) : x * dens a x / a ≤ 1 / 2 ^ 151 := by
  obtain ⟨-, -, g3⟩ := gOK (by linarith only [ha] : 8 ≤ a + 16)
  obtain ⟨r1, r2⟩ := ris16_mem ha h8
  have q : 1 / √(2 * Real.pi * (a + 16)) ≤ 1 / 10 := by
    refine one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le ?_)
    have := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (by linarith only [ha] : 0 ≤ a + 16)
    linarith only [this, ha]
  have e : Real.exp (-shE a x) ≤ 1 / 2 ^ 212 := by
    refine (Real.exp_le_exp.2 (neg_le_neg h)).trans ?_
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 149
    rw [← Real.exp_nat_mul] at this
    norm_num at this ⊢; linarith only [this]
  rw [xdens_shift ha hx]
  refine (mul_le_mul (mul_le_mul (mul_le_mul e q (by positivity) (by positivity)) g3 (Real.exp_pos _).le (by positivity)) r2
    (by linarith only [r1]) (by positivity)).trans (by norm_num)

/-- **`P` for a large `E'`.** -/
theorem P_sh {a x : ℝ} (ha : 0 < a) (h8 : a < 8) (hx : 1 / 2 ^ 150 ≤ x) (hxa : x < a) (h : 149 ≤ shE a x) : igamma a x ≤ 1 / 2 ^ 150 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have d := dens_sh ha h8 x0 h
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have z := (zlog_mem ha h8).2
  have k : 85 ≤ a * -Real.log x := by unfold shE at h; linarith only [h, z, hxa]
  have m : -Real.log x ≤ 104 := by
    have := Real.log_le_log (by positivity) hx
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l2']
  have lp : 0 < -Real.log x := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 hc)
    linarith only [this, k]
  have a1 : 4 / 5 ≤ a := by
    have := mul_le_mul_of_nonneg_left m ha.le; linarith only [this, k]
  have x1 : x ≤ 1 / 4 := by
    by_contra hc
    have := Real.log_le_log (by norm_num) (not_le.1 hc).le
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
    push_cast at this
    have := mul_le_mul h8.le (by linarith only [this, l2'] : -Real.log x ≤ 2) lp.le (by norm_num)
    linarith only [this, k]
  refine (P_le_two ha x0 (by linarith only [a1, x1])).trans ((mul_le_mul_of_nonneg_left d (by norm_num)).trans (by norm_num))

/-- **`Q` for a large `E'`.** -/
theorem Q_sh {a x : ℝ} (ha : 0 < a) (h8 : a < 8) (hxa : a ≤ x) (h : 149 ≤ shE a x) : igammac a x ≤ 1 / 2 ^ 150 := by
  have x0 : 0 < x := ha.trans_le hxa
  have d := dens_sh ha h8 x0 h
  have z := (zlog_mem ha h8).2
  have x16 : 16 ≤ x := by
    by_contra hc
    have k1 := Real.one_sub_inv_le_log_of_pos x0
    have k2 := mul_le_mul_of_nonneg_left k1 ha.le
    have k3 : a * x⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one x0]; exact hxa
    unfold shE at h
    linarith only [h, z, k2, k3, not_le.1 hc, ha, h8]
  refine (Q_le_two ha h8.le x16).trans ?_
  have e : dens a x = a / x * (x * dens a x / a) := by field_simp
  have p : 0 ≤ x * dens a x / a := div_nonneg (mul_nonneg x0.le (dens_pos ha x0).le) ha.le
  have q : a / x ≤ 1 := (div_le_one x0).2 hxa
  rw [e]
  have := mul_le_mul q d p zero_le_one
  norm_num at this ⊢; linarith only [this]

end Mathri.Special.GammaInc
