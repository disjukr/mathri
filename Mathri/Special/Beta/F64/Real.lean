/-
The real functions behind the binary64 `beta` and `lbeta` (docs/beta64.md): `lB a b = log B(a, b)`, Stirling's series
(`lG_stir`), `log B` by it for `a ≥ 16` (`lB_far`), the series of `log(1 + ρ)` (`log1p_ser`) and the size of `log B`
(`lB_le`).
-/
module

public import Mathri.Special.Beta.Real
import Mathri.Real.StirlingK
import Mathri.Real.Log2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import FloatLib.Numerics.Enclosure.Special.Bernoulli
import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.Beta

open Mathri.Real

/-- `log B`. -/
noncomputable def lB (a b : ℝ) : ℝ := lG a + lG b - lG (a + b)

theorem log_betaR {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log (betaR a b) = lB a b := by
  have h1 := (Real.Gamma_pos_of_pos ha).ne'
  have h2 := (Real.Gamma_pos_of_pos hb).ne'
  have h3 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  unfold betaR lB lG
  rw [Real.log_div (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2]

theorem betaR_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : betaR a b = Real.exp (lB a b) := by
  rw [← log_betaR ha hb, Real.exp_log (betaR_pos ha hb)]

theorem lG_step {x : ℝ} (hx : 0 < x) : lG (1 + x) = Real.log x + lG x := by
  unfold lG
  rw [add_comm, Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

/-- `Γ(1 + b)` for `Γ(b)`. -/
theorem lB_one {a b : ℝ} (hb : 0 < b) : lB a b = lG a + lG (1 + b) - lG (a + b) - Real.log b := by
  rw [lG_step hb]; unfold lB; ring

/-- `Γ(1 + a)Γ(1 + b)/Γ(1 + a + b)`. -/
theorem lB_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lB a b = lG (1 + a) + lG (1 + b) - lG (1 + (a + b)) + Real.log (1 / a + 1 / b) := by
  have hs := add_pos ha hb
  rw [lG_step hb, lG_step ha, lG_step hs, show 1 / a + 1 / b = (a + b) / (a * b) by field_simp; ring,
    Real.log_div hs.ne' (mul_pos ha hb).ne', Real.log_mul ha.ne' hb.ne']
  unfold lB; ring

/-- Stirling's corrections by `q = 1/x`. -/
noncomputable def mu (q : ℝ) : ℝ :=
  q * (1 / 12 + q * q * (-1 / 360 + q * q * (1 / 1260 + q * q * (-1 / 1680 + q * q * (1 / 1188 + q * q *
    (-691 / 360360 + q * q * (1 / 156 + q * q * (-3617 / 122400))))))))

/-- `log(2π)/2`. -/
noncomputable def cS : ℝ := Real.log (2 * Real.pi) / 2

private theorem bern_val {j : ℕ} (hj : j < 17) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 17).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 17) =
    [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730, 0, 7 / 6, 0, -3617 / 510] := by
  decide +kernel

private theorem corr_mu (x : ℝ) : stirCorrK 8 x = mu (1 / x) := by
  unfold stirCorrK stirA
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add]
  rw [bern_val (j := 2) (by norm_num) (by norm_num), bern_val (j := 4) (by norm_num) (by norm_num),
    bern_val (j := 6) (by norm_num) (by norm_num), bern_val (j := 8) (by norm_num) (by norm_num),
    bern_val (j := 10) (by norm_num) (by norm_num), bern_val (j := 12) (by norm_num) (by norm_num),
    bern_val (j := 14) (by norm_num) (by norm_num), bern_val (j := 16) (by norm_num) (by norm_num), bvals]
  unfold mu
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have hq : ∀ (y : ℝ) (k : ℕ), y / x ^ k = y * (1 / x) ^ k := fun y k => by
    rw [one_div, inv_pow, div_eq_mul_inv]
  simp only [hq]
  generalize 1 / x = q
  push_cast
  ring

/-- **Stirling's series**. -/
theorem lG_stir {x : ℝ} (hx : 16 ≤ x) :
    |lG x - ((x - 1 / 2) * Real.log x - x + cS + mu (1 / x))| ≤ 1 / 2 ^ 63 := by
  have x0 : 0 < x := by linarith only [hx]
  have h := abs_stirEK_le (K := 8) (by norm_num) x0
  have e : stirEK 8 x = lG x - ((x - 1 / 2) * Real.log x - x + cS + mu (1 / x)) := by
    unfold stirEK stirMain cS lG; rw [corr_mu]; ring
  rw [e] at h
  refine h.trans ?_
  have hp : (3141 / 1000 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have h1 : stirDK 8 ≤ 1 := by
    unfold stirDK
    rw [div_le_one (by positivity)]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (show (6282 / 1000 : ℝ) ≤ 2 * Real.pi by linarith only [hp]) _)
    norm_num [Nat.factorial]
  have h2 : (16 : ℝ) ^ 15 ≤ x ^ 15 := pow_le_pow_left₀ (by norm_num) hx 15
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
  refine one_div_le_one_div_of_le (by positivity) ?_
  norm_num at h2 ⊢
  linarith only [h2]

/-- **`log B` for a large `a`**. -/
theorem lB_far {a b : ℝ} (ha : 16 ≤ a) (hb : 0 < b) :
    |lB a b - (lG b - b * Real.log (a + b) + (b + (a - 1 / 2) * Real.log (a / (a + b))) + (mu (1 / a) - mu (1 / (a + b))))| ≤
      1 / 2 ^ 62 := by
  have h1 := lG_stir ha
  have h2 := lG_stir (x := a + b) (by linarith only [ha, hb])
  have a0 : 0 < a := by linarith only [ha]
  rw [Real.log_div a0.ne' (add_pos a0 hb).ne']
  unfold lB
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- `(log(1 + ρ) - ρ + ρ²/2)/ρ³`. -/
noncomputable def serL (r : ℝ) : ℝ :=
  1 / 3 + r * (-1 / 4 + r * (1 / 5 + r * (-1 / 6 + r * (1 / 7 + r * (-1 / 8 + r * (1 / 9 + r * (-1 / 10 + r * (1 / 11 +
    r * (-1 / 12)))))))))

theorem log1p_ser {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 128) :
    |Real.log (1 + r) - (r - r * r / 2 + r * r * r * serL r)| ≤ r * r * r / 2 ^ 57 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -r) (by rw [abs_neg, abs_of_nonneg h0]; linarith only [h1]) 13
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have r3 : 0 ≤ r * r * r := by positivity
  have h3 : r ^ 10 ≤ (3 / 128) ^ 10 := pow_le_pow_left₀ h0 h1 10
  have h4 := mul_le_mul_of_nonneg_left h3 r3
  have h5 : r ^ (13 + 1) / (1 - r) ≤ r * r * r * (3 / 128) ^ 10 * (3 / 125) := by
    rw [div_le_iff₀ (by linarith only [h1])]
    have a1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r * r * r * r ^ 10 by positivity)
    have a2 : 0 ≤ r * r * r * (3 / 128) ^ 10 := by positivity
    have a3 := mul_le_mul_of_nonneg_left (show (125 / 128 : ℝ) ≤ 1 - r by linarith only [h1]) a2
    rw [show r ^ (13 + 1) = r * r * r * r ^ 10 * r by ring]
    linarith only [a1, a3, h4]
  have h6 : 0 ≤ r * r * r * r ^ 10 := by positivity
  have e : Real.log (1 + r) - (r - r * r / 2 + r * r * r * serL r) = (0 + (-r) ^ (0 + 1) / ((0 : ℕ) + 1) + (-r) ^ (1 + 1) / ((1 : ℕ) + 1) +
      (-r) ^ (2 + 1) / ((2 : ℕ) + 1) + (-r) ^ (3 + 1) / ((3 : ℕ) + 1) + (-r) ^ (4 + 1) / ((4 : ℕ) + 1) +
      (-r) ^ (5 + 1) / ((5 : ℕ) + 1) + (-r) ^ (6 + 1) / ((6 : ℕ) + 1) + (-r) ^ (7 + 1) / ((7 : ℕ) + 1) +
      (-r) ^ (8 + 1) / ((8 : ℕ) + 1) + (-r) ^ (9 + 1) / ((9 : ℕ) + 1) + (-r) ^ (10 + 1) / ((10 : ℕ) + 1) +
      (-r) ^ (11 + 1) / ((11 : ℕ) + 1) + (-r) ^ (12 + 1) / ((12 : ℕ) + 1) + Real.log (1 + r)) + r * r * r * r ^ 10 / 13 := by
    unfold serL; push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ r * r * r * r ^ 10 / 13 by positivity)]
  norm_num at h4 h5
  linarith only [h, h4, h5, r3]

/-- The size of the corrections. -/
theorem mu_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 16) : 0 ≤ mu q ∧ mu q ≤ q / 11 := by
  have hw : |q * q| ≤ ((1 / 256 : ℚ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [h0, h1]
  have h := Mathri.Real.abs_pv_le hw [0, -1 / 360, 1 / 1260, -1 / 1680, 1 / 1188, -691 / 360360, 1 / 156, -3617 / 122400]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 1000 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have e : mu q = q * (1 / 12) + q * (0 + q * q * (-1 / 360 + q * q * (1 / 1260 + q * q * (-1 / 1680 + q * q * (1 / 1188 + q * q *
    (-691 / 360360 + q * q * (1 / 156 + q * q * (-3617 / 122400 + q * q * 0)))))))) := by unfold mu; ring
  rw [e]
  have b1 := mul_le_mul_of_nonneg_left a1 h0
  have b2 := mul_le_mul_of_nonneg_left a2 h0
  constructor <;> linarith only [b1, b2, h0]

theorem cS_le : 1 / 2 ≤ cS ∧ cS ≤ 933 / 1000 := by
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_d4
  have hL := Mathri.Real.log2_lt
  have e : Real.log (2 * Real.pi) = 3 * Real.log 2 + Real.log (Real.pi / 4) := by
    rw [show 2 * Real.pi = 2 ^ 3 * (Real.pi / 4) by ring, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.pi / 4 by positivity)
  unfold cS
  constructor
  · have h4 : Real.log (2 ^ 2) ≤ Real.log (2 * Real.pi) := Real.log_le_log (by norm_num) (by linarith only [p1])
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith only [h4, Mathri.Real.log2_gt]
  · rw [e]; linarith only [h, hL, p2]

/-- The size of `log B`. -/
theorem lB_le {a b : ℝ} (hb : 16 ≤ b) (hab : b ≤ a) :
    b * Real.log ((a + b) / b) + (a - 1 / 2) * Real.log ((a + b) / a) + 11 / 25 ≤ -lB a b ∧
      -lB a b ≤ b * Real.log ((a + b) / b) + (a - 1 / 2) * Real.log ((a + b) / a) + Real.log b / 2 := by
  have b0 : 0 < b := by linarith only [hb]
  have a0 : 0 < a := by linarith only [b0, hab]
  have h1 := abs_le.1 (lB_far (hb.trans hab) b0)
  have h2 := abs_le.1 (lG_stir hb)
  have hq : ∀ {x : ℝ}, 16 ≤ x → 0 ≤ 1 / x ∧ 1 / x ≤ 1 / 16 := fun {x} hx =>
    ⟨by have : 0 < x := by linarith only [hx]
        positivity, one_div_le_one_div_of_le (by norm_num) hx⟩
  have ma := mu_le (hq (hb.trans hab)).1 (hq (hb.trans hab)).2
  have mb := mu_le (hq hb).1 (hq hb).2
  have ms := mu_le (hq (x := a + b) (by linarith only [hb, hab, b0])).1 (hq (x := a + b) (by linarith only [hb, hab, b0])).2
  have qa := (hq (hb.trans hab)).2
  have qb := (hq hb).2
  have hc := cS_le
  have hl : 4 * Real.log 2 ≤ Real.log b := by
    rw [show 4 * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by linarith only [hb])
  have hL := Mathri.Real.log2_gt
  rw [Real.log_div (add_pos a0 b0).ne' b0.ne', Real.log_div (add_pos a0 b0).ne' a0.ne']
  rw [Real.log_div a0.ne' (add_pos a0 b0).ne'] at h1
  constructor
  · linarith only [h1.2, h2.2, ma.2, mb.2, ms.1, qa, qb, hc.2, hl, hL]
  · linarith only [h1.1, h2.1, ma.1, mb.1, ms.2, hc.1, qa, qb, (hq (x := a + b) (by linarith only [hb, hab, b0])).2, hl, hL]

end Mathri.Special.Beta
