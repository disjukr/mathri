/-
The asymptotic series of the modified Bessel functions from `a = 31` on, to the accuracy of the binary64 programs, with
their factors `(2π)^(-1/2)` and `(π/2)^(1/2)` to 138 bits: `serI` for `2^16·√a·e^(-a)·I_n(a)` and `serK` for
`2^(-64)·√a·e^a·K_n(a)`, as `Mathri.Special.BesselI.F64.farV_spec` takes them.
-/
module

public import Mathri.Special.BesselI.Asy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.Real Mathri.Special.SqrtSer Mathri.Special.BesselK

set_option exponentiation.threshold 2000

/-! ## The constants -/

/-- `(2π)^(-1/2)` and `(π/2)^(1/2)` in units of `2^-140`. -/
def kI : ℕ := 556044384009569206937972765392017252154680
def kK : ℕ := 1746864951874324520185341367086447298017488

private theorem sqrt_near {x : ℝ} {k : ℕ} (h0 : 2 ^ 2 ≤ k) (h1 : ((k : ℝ) / 2 ^ 140 - 1 / 2 ^ 138) ^ 2 ≤ x)
    (h2 : x ≤ ((k : ℝ) / 2 ^ 140 + 1 / 2 ^ 138) ^ 2) : |√x - k / 2 ^ 140| ≤ 1 / 2 ^ 138 := by
  have h0' : (2 : ℝ) ^ 2 ≤ k := by exact_mod_cast h0
  have a := Real.le_sqrt_of_sq_le h1
  have b := (Real.sqrt_le_iff.2 ⟨by positivity, h2⟩)
  rw [abs_le]; constructor <;> linarith only [a, b]

private theorem kI_ok : |(√(2 * Real.pi))⁻¹ - kI / 2 ^ 140| ≤ 1 / 2 ^ 138 := by
  have p1 := piLo_lt
  have p2 := lt_piHi
  have p0 := Real.pi_pos
  unfold piLo at p1
  unfold piHi at p2
  push_cast at p1 p2
  rw [← Real.sqrt_inv]
  refine sqrt_near (by decide) ?_ ?_
  · rw [← one_div, le_div_iff₀ (by positivity)]; unfold kI; norm_num at p2 ⊢; linarith only [p2]
  · rw [← one_div, div_le_iff₀ (by positivity)]; unfold kI; norm_num at p1 ⊢; linarith only [p1]

private theorem kK_ok : |√(Real.pi / 2) - kK / 2 ^ 140| ≤ 1 / 2 ^ 138 := by
  have p1 := piLo_lt
  have p2 := lt_piHi
  unfold piLo at p1
  unfold piHi at p2
  push_cast at p1 p2
  refine sqrt_near (by decide) ?_ ?_ <;> unfold kK <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]

/-! ## The rests -/

/-- The bounds of the rests of the 46 and the 28 terms. -/
private def eI (i : ℕ) : ℚ := 54 * (cq i 46 * (1 / 31) ^ 46 / binQ 46) + 2 ^ i * (31 ^ i * 5.57 / 2.718 ^ 54)
private def eK (i : ℕ) : ℚ := 2 * (cq i 28 * (1 / 31) ^ 28)

private theorem restOK : (eI 0 ≤ 1 / 2 ^ 59 ∧ 2 * eI 1 + 1 / 31 * eI 2 ≤ 1 / 2 ^ 59 ∧
    4 * eI 2 + 4 * (1 / 31 * eI 3) + 1 / 31 * (1 / 31 * eI 4) ≤ 1 / 2 ^ 59) ∧ eK 0 ≤ 1 / 2 ^ 71 ∧
    eK 0 + 1 / 31 * eK 1 ≤ 1 / 2 ^ 71 ∧ eK 0 + 4 * (1 / 31 * eK 1) + 2 * (1 / 31 * (1 / 31 * eK 2)) ≤ 1 / 2 ^ 71 := by
  decide +kernel

/-- `a^i·√a·e^(-7a/4)` is largest at 31. -/
private theorem tail_le {a : ℝ} (ha : 31 ≤ a) {i : ℕ} (hi : i ≤ 4) :
    a ^ i * √a * Real.exp (-(7 / 4 * a)) ≤ 31 ^ i * 5.57 / 2.718 ^ 54 := by
  have ha0 : 0 < a := by linarith only [ha]
  obtain ⟨x, hx⟩ : ∃ x, x = a / 31 := ⟨_, rfl⟩
  have ax : a = 31 * x := by rw [hx]; field_simp
  have x1 : 1 ≤ x := by rw [hx, one_le_div (by norm_num)]; exact ha
  have h1 : √a ≤ 5.57 * x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [ax, mul_pow, sq x]
    have := mul_le_mul_of_nonneg_left x1 (by linarith only [x1] : 0 ≤ x)
    norm_num; linarith only [this, x1]
  have h2 : a ^ i * √a ≤ 31 ^ i * 5.57 * x ^ 5 := by
    have b : x ^ (i + 1) ≤ x ^ 5 := pow_le_pow_right₀ x1 (by omega)
    calc a ^ i * √a ≤ a ^ i * (5.57 * x) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 31 ^ i * 5.57 * x ^ (i + 1) := by rw [ax, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  have h3 : x ^ 5 ≤ Real.exp (5 * (x - 1)) := by
    have := pow_le_pow_left₀ (by positivity) (show x ≤ Real.exp (x - 1) by have := Real.add_one_le_exp (x - 1); linarith only [this]) 5
    rw [← Real.exp_nat_mul] at this; exact_mod_cast this
  have h4 : Real.exp (5 * (x - 1)) * Real.exp (-(7 / 4 * a)) ≤ 1 / 2.718 ^ 54 := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 (show _ ≤ -((54 : ℕ) : ℝ) by rw [ax]; push_cast; linarith only [x1])).trans ?_
    have e1 := pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this] :
      (2.718 : ℝ) ≤ Real.exp 1) 54
    rw [← Real.exp_nat_mul, mul_one] at e1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) e1
  have e0 := (Real.exp_pos (-(7 / 4 * a))).le
  calc a ^ i * √a * Real.exp (-(7 / 4 * a)) ≤ 31 ^ i * 5.57 * x ^ 5 * Real.exp (-(7 / 4 * a)) := mul_le_mul_of_nonneg_right h2 e0
    _ ≤ 31 ^ i * 5.57 * Real.exp (5 * (x - 1)) * Real.exp (-(7 / 4 * a)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) e0
    _ = 31 ^ i * 5.57 * (Real.exp (5 * (x - 1)) * Real.exp (-(7 / 4 * a))) := by ring
    _ ≤ 31 ^ i * 5.57 * (1 / 2.718 ^ 54) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

private theorem ser1 {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |mI n * (√a * (a ^ n * lapI n 0 a)) - (√(2 * Real.pi))⁻¹ * pv (gI 46 n) (1 / a)| ≤ 1 / 2 ^ 59 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hT : 1 / a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) ha
  have hκ : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_); linarith only [Real.pi_gt_three]
  have h : ∀ i ≤ 4, |√a * (a ^ i * lapI 0 i a) - (√(2 * Real.pi))⁻¹ * pv (aL 1 i 46) (1 / a)| ≤ (eI i : ℝ) := by
    intro i hi
    refine (asyI ha0 i (by norm_num)).trans ?_
    rw [eI]; push_cast
    have hc : (0 : ℝ) ≤ cq i 46 := by
      rw [cq_cast]; have := bin_pos 46; have := dfac_pos (46 + i); positivity
    have hb : (0 : ℝ) < bin 46 := bin_pos 46
    refine add_le_add ?_ ?_
    · rw [binQ_cast]
      have a1 : (√(2 * Real.pi))⁻¹ * (cq i 46 * (1 / a) ^ 46) ≤ 1 * (cq i 46 * (1 / 31) ^ 46) :=
        mul_le_mul hκ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 46) hc) (by positivity) (by norm_num)
      rw [one_mul] at a1
      have a2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a1 hb.le) (by norm_num : (0 : ℝ) ≤ 54)
      refine le_trans (le_of_eq ?_) a2
      norm_num
    · have := mul_le_mul_of_nonneg_left (tail_le ha hi) (by positivity : (0 : ℝ) ≤ 2 ^ i)
      exact le_trans (le_of_eq (by ring)) this
  refine (combI ha0 hT h hn).trans ?_
  obtain ⟨⟨r0, r1, r2⟩, -⟩ := restOK
  have r0' := (Rat.cast_le (K := ℝ)).2 r0
  have r1' := (Rat.cast_le (K := ℝ)).2 r1
  have r2' := (Rat.cast_le (K := ℝ)).2 r2
  push_cast at r0' r1' r2'
  split_ifs <;> assumption

private theorem ser2 {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |√a * lapK n 0 a - √(Real.pi / 2) * pv (gK' 28 n) (1 / a)| ≤ 1 / 2 ^ 71 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hT : 1 / a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) ha
  have hκ : √(Real.pi / 2) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩; linarith only [Real.pi_le_four]
  have h : ∀ i ≤ 2, |√a * (a ^ i * lapK 0 i a) - √(Real.pi / 2) * pv (aL (-1) i 28) (1 / a)| ≤ (eK i : ℝ) := by
    intro i _
    refine (asyK ha0 i (by norm_num)).trans ?_
    rw [eK]; push_cast
    have hc : (0 : ℝ) ≤ cq i 28 := by
      rw [cq_cast]; have := bin_pos 28; have := dfac_pos (28 + i); positivity
    exact mul_le_mul hκ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 28) hc) (by positivity) (by norm_num)
  refine (combK ha0 hT h hn).trans ?_
  obtain ⟨-, r0, r1, r2⟩ := restOK
  have r0' := (Rat.cast_le (K := ℝ)).2 r0
  have r1' := (Rat.cast_le (K := ℝ)).2 r1
  have r2' := (Rat.cast_le (K := ℝ)).2 r2
  push_cast at r0' r1' r2'
  split_ifs <;> assumption

/-! ## Scaled -/

private theorem scale {c V κ e : ℝ} (hc : 0 ≤ c) {W p k : ℝ} (h : |V - κ * p| ≤ e) (hW : W = c * V) (hk : k = c * κ) :
    |W - k * p| ≤ c * e := by
  rw [hW, hk, show c * V - c * κ * p = c * (V - κ * p) by ring, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

/-- The factor of `gI`, as a real number, and nearly. -/
noncomputable def κI (n : ℕ) : ℝ := 2 ^ 16 / mI n * (√(2 * Real.pi))⁻¹
def qI (n : ℕ) : ℚ := 2 ^ 16 / mI n * (kI / 2 ^ 140)

/-- The factor of `gK'`. -/
noncomputable def κK : ℝ := 1 / 2 ^ 64 * √(Real.pi / 2)
def qK : ℚ := 1 / 2 ^ 64 * (kK / 2 ^ 140)

theorem κI_pos (n : ℕ) : 0 < κI n := by
  have : 0 < mI n := by unfold mI; split_ifs <;> norm_num
  have : (0 : ℝ) < mI n := by exact_mod_cast this
  have := Real.pi_pos
  unfold κI; positivity

theorem κK_pos : 0 < κK := by have := Real.pi_pos; unfold κK; positivity

theorem κI_ok (n : ℕ) : |κI n - qI n| ≤ ((1 / 2 ^ 122 : ℚ) : ℝ) := by
  have m1 : 1 ≤ mI n := by unfold mI; split_ifs <;> norm_num
  have m1 : (1 : ℝ) ≤ mI n := by exact_mod_cast m1
  unfold κI qI
  push_cast
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul (div_le_self (by positivity) m1) kI_ok (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem κK_ok : |κK - qK| ≤ ((1 / 2 ^ 202 : ℚ) : ℝ) := by
  unfold κK qK
  push_cast
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left kK_ok (by positivity)).trans (by norm_num)

/-- **`2^16·√a·e^(-a)·I_n(a)`.** -/
theorem serI {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) - κI n * pv (gI 46 n) (1 / a)| ≤ ((1 / 2 ^ 43 : ℚ) : ℝ) := by
  have m1 : 1 ≤ mI n := by unfold mI; split_ifs <;> norm_num
  have m1 : (1 : ℝ) ≤ mI n := by exact_mod_cast m1
  have m0 : (0 : ℝ) < mI n := by linarith only [m1]
  refine (scale (c := 2 ^ 16 / mI n) (by positivity) (ser1 ha hn) (by field_simp) (by unfold κI; ring)).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) m1) (by positivity)).trans (by norm_num)

/-- **`2^(-64)·√a·e^a·K_n(a)`.** -/
theorem serK {a : ℝ} (ha : 31 ≤ a) {n : ℕ} (hn : n ≤ 2) :
    |1 / 2 ^ 64 * (√a * lapK n 0 a) - κK * pv (gK' 28 n) (1 / a)| ≤ ((1 / 2 ^ 135 : ℚ) : ℝ) := by
  refine (scale (c := 1 / 2 ^ 64) (by positivity) (ser2 ha hn) rfl (by unfold κK; ring)).trans ?_
  push_cast; norm_num

end Mathri.Special.BesselI.F64
