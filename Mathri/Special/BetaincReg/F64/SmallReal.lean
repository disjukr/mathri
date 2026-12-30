/-
The small form of the binary64 `betainc_reg` over the reals. For `A ≥ 8`, `0 < B ≤ 1` and `R ≤ 1/2` (`Sm`), with
`T = y^B/(B·B(B, A))` and `H = Σ_{1 ≤ k ≤ 16} c_k·y^k/(B+k)` in Horner's form (`smH`),

    I_y(B, A) = T·(1 + B·H)     within `T·B/2^62`     (`sm_ser`).

`T·B ≤ 13/5·(1 - I)` (`sm_T`) carries every error over to `1 - I`. `log T ≤ -B/40` (`sm_E`): both terms of
`1 - I = -(expm1(log T) + T·B·H)` have one sign.
-/
module

public import Mathri.Special.BetaincReg.Small
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathri.Special.BetaincReg.SmallLow
import Mathri.Real.Log2
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.Special.BetaincReg Set

/-- The region of the small form; the slack is for the rounded comparison. -/
structure Sm (A B y : ℝ) : Prop where
  a8 : 8 ≤ A
  b0 : 0 < B
  b1 : B ≤ 1
  y0 : 0 < y
  r : (2 * A + B - 1) * y ≤ (1 / 2 + 1 / 2 ^ 40) * (2 - y)

/-- `Σ_{16-j < k ≤ 16}` of the series, over the terms before it. -/
noncomputable def smH (A B y : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 / (B + (16 - j : ℕ)) + smH A B y j) * (((16 - j : ℕ) - A) * y / (16 - j : ℕ))

variable {A B y : ℝ}

theorem Sm.y1 (h : Sm A B y) : y ≤ 65 / 1000 := by
  have p := mul_le_mul_of_nonneg_right (by linarith only [h.a8, h.b0] : 15 ≤ 2 * A + B - 1) h.y0.le
  linarith only [p, h.r, h.y0]

theorem Sm.Ay (h : Sm A B y) : A * y ≤ 1 / 2 + y / 4 + 1 / 2 ^ 39 := by
  have p := mul_pos h.b0 h.y0
  linarith only [p, h.r, h.y0]

private theorem exp_537 : Real.exp (537 / 1000) ≤ 50 / 29 := by
  have := Real.exp_bound' (x := 537 / 1000) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine this.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `(1 - y)^A`. -/
theorem Sm.pow (h : Sm A B y) : 29 / 50 ≤ (1 - y) ^ A := by
  have y1 := h.y1
  have y0 := h.y0
  have A0 : 0 < A := by linarith only [h.a8]
  have x0 : 0 < 1 - y := by linarith only [y1]
  have s := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_pos y0]; linarith only [y1]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [abs_of_pos y0] at s
  have s1 := (abs_le.1 s).1
  have y2 := mul_le_mul_of_nonneg_left y1 y0.le
  have q : y ^ (2 + 1) / (1 - y) ≤ 11 / 2000 * y := by
    rw [show 2 + 1 = 3 from rfl, div_le_iff₀ x0]
    have := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ y ^ 2)
    linarith only [this, y2, y1, y0]
  have l : -(y * (1038 / 1000)) ≤ Real.log (1 - y) := by norm_num at s1; linarith only [s1, q, y2]
  have k : -(537 / 1000) ≤ A * Real.log (1 - y) := by
    have := mul_le_mul_of_nonneg_left l A0.le
    linarith only [this, h.Ay, y1, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  rw [Real.rpow_def_of_pos x0, mul_comm]
  refine le_trans ?_ (Real.exp_le_exp.2 k)
  rw [Real.exp_neg, show (29 / 50 : ℝ) = (50 / 29)⁻¹ by norm_num]
  exact inv_anti₀ (Real.exp_pos _) exp_537

/-- Every error of the form carries `T·B`; the value is not smaller than this. -/
theorem sm_T (h : Sm A B y) : B * tT B A y ≤ 13 / 5 * (1 - betainc B A y) := by
  have y1 := h.y1
  have y0 := h.y0
  have A0 : 0 < A := by linarith only [h.a8]
  have h1 : y < 1 := by linarith only [y1]
  have T0 : 0 < B * tT B A y := mul_pos h.b0 (div_pos (Real.rpow_pos_of_pos y0 B) (mul_pos h.b0 (ProbabilityTheory.beta_pos h.b0 A0)))
  have k := co_low1 h.b0 h.b1 A0 y0 h1
  have p := mul_le_mul_of_nonneg_left h.pow T0.le
  have dp : 0 < A * y + (1 - B) * (1 - y) :=
    add_pos_of_pos_of_nonneg (mul_pos A0 y0) (mul_nonneg (by linarith only [h.b1]) (by linarith only [h1]))
  rw [dn_tT h.b0 A0, div_le_iff₀ dp] at k
  have d1 : A * y + (1 - B) * (1 - y) ≤ 13 / 5 * (29 / 50) := by
    have := mul_nonneg h.b0.le (by linarith only [h1] : 0 ≤ 1 - y)
    linarith only [this, h.Ay, y0, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  have J0 : 0 ≤ 1 - betainc B A y := by linarith only [betainc_le_one h.b0 A0 y0.le h1.le]
  have := mul_le_mul_of_nonneg_left d1 J0
  linarith only [k, p, this]

private theorem gam_up (hA : 0 < A) (b0 : 0 < B) (b1 : B ≤ 1) :
    Real.log (Real.Gamma (B + A)) - Real.log (Real.Gamma A) ≤ B * Real.log A := by
  have c := Real.convexOn_log_Gamma.2 (mem_Ioi.2 hA) (mem_Ioi.2 (by linarith only [hA] : 0 < A + 1)) (by linarith only [b1] : 0 ≤ 1 - B) b0.le (by ring)
  simp only [smul_eq_mul, Function.comp] at c
  rw [show (1 - B) * A + B * (A + 1) = B + A by ring, Real.Gamma_add_one hA.ne', Real.log_mul hA.ne' (Real.Gamma_pos_of_pos hA).ne'] at c
  linarith only [c]

private theorem gam_one (b0 : 0 < B) : -(Real.eulerMascheroniConstant * B) ≤ Real.log (Real.Gamma (1 + B)) := by
  have d : HasDerivAt (Real.log ∘ Real.Gamma) (-Real.eulerMascheroniConstant) 1 := by
    have := Real.hasDerivAt_Gamma_one.log (by rw [Real.Gamma_one]; norm_num)
    rwa [Real.Gamma_one, div_one] at this
  have k := ConvexOn.le_slope_of_hasDerivAt Real.convexOn_log_Gamma (mem_Ioi.2 one_pos) (mem_Ioi.2 (by linarith only [b0] : 0 < 1 + B)) (by linarith only [b0]) d
  rw [slope_def_field, le_div_iff₀ (by linarith only [b0])] at k
  simp only [Function.comp, Real.Gamma_one, Real.log_one] at k
  linarith only [k]

private theorem eul : Real.eulerMascheroniConstant ≤ 609 / 1000 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16
  have l := Mathri.Real.log2_gt
  have e : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [Real.eulerMascheroniSeq', ite_eq_right (by norm_num), e] at h
  have H : ((harmonic 16 : ℚ) : ℝ) ≤ 33808 / 10000 := by
    have : harmonic 16 ≤ 33808 / 10000 := by norm_num [harmonic, Finset.sum_range_succ]
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this ⊢; exact this
  linarith only [h, l, H]

/-- The exponent is negative, and of the size of `B`. -/
theorem sm_E (h : Sm A B y) : Real.log (tT B A y) ≤ -(B / 40) := by
  have A0 : 0 < A := by linarith only [h.a8]
  have g1 := gam_up A0 h.b0 h.b1
  have g2 := gam_one h.b0
  have g3 := mul_le_mul_of_nonneg_right eul h.b0.le
  rw [tT_eq h.b0 A0 h.y0, Real.log_exp]
  have z0 := mul_pos A0 h.y0
  have l : Real.log (A * y) ≤ 33 / 1000 - Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (A * y))
    rw [Real.log_mul (by norm_num) z0.ne'] at this
    linarith only [this, h.Ay, h.y1, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  have l2 := Mathri.Real.log2_gt
  have m := mul_le_mul_of_nonneg_left (by linarith only [l, l2] : Real.log (A * y) ≤ -(66 / 100)) h.b0.le
  rw [Real.log_mul A0.ne' h.y0.ne'] at m
  linarith only [g1, g2, g3, m, h.b0]

/-- `log2 T/B - log2(l·y)`, `l = A + (B-1)/2`: a function of `A` and `B`, small and smooth. -/
noncomputable def smL (A B : ℝ) : ℝ :=
  ((Real.log (Real.Gamma (B + A)) - Real.log (Real.Gamma A) - Real.log (Real.Gamma (1 + B))) / B - Real.log (A + (B - 1) / 2)) / Real.log 2

/-- The exponent as the program has it. -/
theorem sm_T2 (h : Sm A B y) : (2 : ℝ) ^ (B * (Real.logb 2 ((A + (B - 1) / 2) * y) + smL A B)) = tT B A y := by
  have A0 : 0 < A := by linarith only [h.a8]
  have l0 : 0 < A + (B - 1) / 2 := by linarith only [h.a8, h.b0]
  have L0 := Mathri.Real.log2_pos.ne'
  have B0 := h.b0.ne'
  rw [tT_eq h.b0 A0 h.y0, Real.rpow_def_of_pos two_pos, Real.logb, Real.log_mul l0.ne' h.y0.ne', smL]
  congr 1
  field_simp
  ring

/-- The first coefficient, `(1-A)·y`, from `S = l·y`. -/
theorem sm_g (h : Sm A B y) : (1 - A) * y = -((A + (B - 1) / 2) * y) + y * (1 / 2 + B / 2) ∧ (A + (B - 1) / 2) * y ≤ 1 / 2 + 1 / 2 ^ 39 ∧
    y ≤ 2 / 15 * ((A + (B - 1) / 2) * y) := by
  have a := mul_nonneg (by linarith only [h.a8, h.b0] : 0 ≤ A + (B - 1) / 2 - 15 / 2) h.y0.le
  have b := mul_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2 ^ 40) h.y0
  refine ⟨by ring, by linarith only [h.r, b], by linarith only [a]⟩

/-- The terms of the series. -/
theorem sm_d2 (h : Sm A B y) {k : ℕ} (k1 : 2 ≤ k) (k2 : k ≤ 16) : |((k : ℝ) - A) * y| ≤ 13 / 25 := by
  have y0 := h.y0
  have k1' : (2 : ℝ) ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ 16 := by exact_mod_cast k2
  have a := mul_le_mul_of_nonneg_right k1' y0.le
  have b := mul_le_mul_of_nonneg_right (by linarith only [k2', h.a8] : (k : ℝ) - A ≤ 8) y0.le
  rw [abs_le]
  constructor
  · linarith only [a, h.Ay, y0, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  · linarith only [b, h.y1]

theorem sm_d (h : Sm A B y) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 17) : |((k : ℝ) - A) * y| ≤ 3 / 5 := by
  have y0 := h.y0
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ 17 := by exact_mod_cast k2
  have a := mul_le_mul_of_nonneg_right k1' y0.le
  have b := mul_le_mul_of_nonneg_right (by linarith only [k2', h.a8] : (k : ℝ) - A ≤ 9) y0.le
  rw [abs_le]
  constructor
  · linarith only [a, h.Ay, y0, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  · linarith only [b, h.y1]

/-- The sum without its first term. -/
theorem smH_le (h : Sm A B y) : ∀ j : ℕ, j ≤ 14 → |smH A B y j| ≤ 8 / 100
  | 0, _ => by norm_num [smH]
  | j + 1, hj => by
    obtain ⟨k, hk⟩ : ∃ k, k = 16 - j := ⟨_, rfl⟩
    have k3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
    have kp : (0 : ℝ) < k := by linarith only [k3]
    have i := smH_le h j (by omega)
    have d := sm_d2 h (k := k) (by omega) (by omega)
    have b0 := h.b0
    rw [smH, ← hk, abs_mul, abs_div, abs_of_pos kp]
    have a : |1 / (B + k) + smH A B y j| ≤ 1 / 3 + 8 / 100 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ i)
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [k3, b0])
    have c : |((k : ℝ) - A) * y| / k ≤ 13 / 25 / 3 := by
      rw [div_le_iff₀ kp]; linarith only [d, k3]
    exact (mul_le_mul a c (by positivity) (by norm_num)).trans (by norm_num)

/-- `1 + B·H` is positive and at most 1. -/
theorem smH_16 (h : Sm A B y) : -(3 / 5) ≤ smH A B y 16 ∧ smH A B y 16 ≤ 0 := by
  have b0 := h.b0
  have b1 := h.b1
  have i := smH_le h 14 le_rfl
  have d := sm_d2 h (k := 2) le_rfl (by norm_num)
  have H15 : |smH A B y 15| ≤ 16 / 100 := by
    rw [show smH A B y 15 = (1 / (B + (16 - 14 : ℕ)) + smH A B y 14) * (((16 - 14 : ℕ) - A) * y / (16 - 14 : ℕ)) from rfl, abs_mul, abs_div]
    norm_num only at d ⊢
    have a : |1 / (B + 2) + smH A B y 14| ≤ 1 / 2 + 8 / 100 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ i)
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [b0])
    norm_num only [abs_two] at a ⊢
    exact (mul_le_mul a (div_le_div_of_nonneg_right d (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)
  have e : smH A B y 16 = -((1 / (B + 1) + smH A B y 15) * ((A - 1) * y)) := by
    rw [show smH A B y 16 = (1 / (B + (16 - 15 : ℕ)) + smH A B y 15) * (((16 - 15 : ℕ) - A) * y / (16 - 15 : ℕ)) from rfl]
    norm_num; ring
  have z0 : 1 / 2 ≤ 1 / (B + 1) := one_div_le_one_div_of_le (by linarith only [b0]) (by linarith only [b1])
  have z1 : 1 / (B + 1) ≤ 1 := (div_le_one (by linarith only [b0])).2 (by linarith only [b0])
  have g0 : 0 ≤ (A - 1) * y := mul_nonneg (by linarith only [h.a8]) h.y0.le
  have g1 : (A - 1) * y ≤ 501 / 1000 := by linarith only [h.Ay, h.y0, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  obtain ⟨u, v⟩ := abs_le.1 H15
  rw [e]
  constructor
  · have := mul_le_mul (by linarith only [z1, v] : 1 / (B + 1) + smH A B y 15 ≤ 116 / 100) g1 g0 (by norm_num)
    linarith only [this]
  · have := mul_nonneg (by linarith only [z0, u] : 0 ≤ 1 / (B + 1) + smH A B y 15) g0
    linarith only [this]

/-- `H` is of the size of its first coefficient. -/
theorem smH_small (h : Sm A B y) : |smH A B y 16| ≤ 2 * (A * y) := by
  have b0 := h.b0
  have b1 := h.b1
  have i := smH_le h 14 le_rfl
  have d := sm_d2 h (k := 2) le_rfl (by norm_num)
  have H15 : |smH A B y 15| ≤ 16 / 100 := by
    rw [show smH A B y 15 = (1 / (B + (16 - 14 : ℕ)) + smH A B y 14) * (((16 - 14 : ℕ) - A) * y / (16 - 14 : ℕ)) from rfl, abs_mul, abs_div]
    norm_num only at d ⊢
    have a : |1 / (B + 2) + smH A B y 14| ≤ 1 / 2 + 8 / 100 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ i)
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [b0])
    norm_num only [abs_two] at a ⊢
    exact (mul_le_mul a (div_le_div_of_nonneg_right d (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)
  have e : smH A B y 16 = -((1 / (B + 1) + smH A B y 15) * ((A - 1) * y)) := by
    rw [show smH A B y 16 = (1 / (B + (16 - 15 : ℕ)) + smH A B y 15) * (((16 - 15 : ℕ) - A) * y / (16 - 15 : ℕ)) from rfl]
    norm_num; ring
  have z0 : 1 / 2 ≤ 1 / (B + 1) := one_div_le_one_div_of_le (by linarith only [b0]) (by linarith only [b1])
  have z1 : 1 / (B + 1) ≤ 1 := (div_le_one (by linarith only [b0])).2 (by linarith only [b0])
  have g0 : 0 ≤ (A - 1) * y := mul_nonneg (by linarith only [h.a8]) h.y0.le
  obtain ⟨u, v⟩ := abs_le.1 H15
  have a := mul_le_mul_of_nonneg_right (by linarith only [z1, v] : 1 / (B + 1) + smH A B y 15 ≤ 2) g0
  have c := mul_nonneg (by linarith only [z0, u] : 0 ≤ 1 / (B + 1) + smH A B y 15) g0
  rw [e, abs_neg, abs_of_nonneg c]
  linarith only [a, h.y0]

private theorem cb_le (h : Sm A B y) : ∀ n : ℕ, n ≤ 17 → |cb A n| * y ^ n ≤ (3 / 5) ^ n / n.factorial
  | 0, _ => by simp [cb]
  | n + 1, hn => by
    have i := cb_le h n (by omega)
    have d := sm_d h (k := n + 1) (by omega) hn
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have e : |cb A (n + 1)| * y ^ (n + 1) = |cb A n| * y ^ n * (|(((n + 1 : ℕ) : ℝ) - A) * y| / (n + 1)) := by
      rw [cb, abs_mul, abs_div, abs_of_pos n0, abs_mul, abs_of_pos h.y0, pow_succ]; push_cast; ring
    rw [e, Nat.factorial_succ]
    refine (mul_le_mul i (div_le_div_of_nonneg_right d n0.le) (by positivity) (by positivity)).trans (le_of_eq ?_)
    push_cast; rw [pow_succ]; field_simp

private theorem ib_smH (b0 : 0 < B) (y0 : 0 < y) : ∀ j : ℕ, j ≤ 16 →
    ib B A y 17 = ib B A y (17 - j) + cb A (16 - j) * y ^ (16 - j) * smH A B y j
  | 0, _ => by simp [smH]
  | j + 1, hj => by
    rw [ib_smH b0 y0 j (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, 16 - j = m + 1 := ⟨15 - j, by omega⟩
    rw [show 17 - j = (m + 1) + 1 by omega, show 17 - (j + 1) = m + 1 by omega, show 16 - (j + 1) = m by omega, smH, hm, ib, cb]
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **The series**, cut after 16 terms. -/
theorem sm_ser (h : Sm A B y) : |betainc B A y - tT B A y * (1 + B * smH A B y 16)| ≤ B * tT B A y / 2 ^ 62 := by
  have y0 := h.y0
  have y1 := h.y1
  have A0 : 0 < A := by linarith only [h.a8]
  have x0 : 0 < 1 - y := by linarith only [y1]
  have T0 : 0 < tT B A y := div_pos (Real.rpow_pos_of_pos y0 B) (mul_pos h.b0 (ProbabilityTheory.beta_pos h.b0 A0))
  have s := ser_near h.b0 A0 y0 (by linarith only [y1]) (n := 17) (by norm_num) (M := 2) (fun t ht => by
    have t1 : (1 - t) ^ (A - 1) ≤ 1 := Real.rpow_le_one (by linarith only [ht.2, y1]) (by linarith only [ht.1]) (by linarith only [h.a8])
    have t2 : (1 - y) ^ (-A) ≤ 2 := by
      rw [Real.rpow_neg x0.le, show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith only [h.pow])
    exact (mul_le_mul t1 t2 (Real.rpow_nonneg x0.le _) zero_le_one).trans (by norm_num))
  have e : B * ib B A y 17 = 1 + B * smH A B y 16 := by
    rw [ib_smH h.b0 y0 16 le_rfl]
    have := h.b0.ne'
    simp [ib, cb]; field_simp
  rw [e] at s
  refine s.trans ?_
  have c := cb_le h 17 le_rfl
  have c0 : 0 ≤ |cb A 17| * y ^ 17 := by positivity
  have d : |cb A 17| * y ^ 17 * 2 / (B + (17 : ℕ)) ≤ 1 / 2 ^ 62 := by
    rw [div_le_iff₀ (by have := h.b0; positivity)]
    have f : (3 / 5 : ℝ) ^ 17 / (17 : ℕ).factorial * 2 ≤ 1 / 2 ^ 62 * 17 := by norm_num [Nat.factorial]
    have := h.b0
    push_cast
    linarith only [c, f, this]
  have := mul_le_mul_of_nonneg_left d (mul_pos T0 h.b0).le
  linarith only [this]

end Mathri.Special.BetaincReg.F64
