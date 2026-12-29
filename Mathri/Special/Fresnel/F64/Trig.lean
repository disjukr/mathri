/-
The reduced argument of the binary64 Fresnel integrals: `sin (πd/2)` and `cos (πd/2)` by their polynomials (`sT_near`,
`mT_near`), and `S` and `C` by the quadrant (`quad`), in the reals and on the words (`sign_word`, `odd_word`).
-/
module

public import Mathri.Special.Fresnel.F64.Kit
public import Mathri.Special.Fresnel.Real
import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.Erf Mathri.F64 Mathri.Special.F64 Mathri.Real Mathri.Special.Fresnel Finset

/-- `sin (πd/2)` and `1 - cos (πd/2)` of the program. -/
noncomputable def sT (d : ℝ) : ℝ := d * (3 / 2) + d * evw tSW (d ^ 2)
noncomputable def mT (d : ℝ) : ℝ := d ^ 2 * (1 + evw tCW (d ^ 2))

/-- The coefficients of `sin (πd/2)/d` and `cos (πd/2)` in `d²`. -/
def sK (k : ℕ) : ℚ := (-1) ^ k * pH ^ (2 * k + 1) / (2 * k + 1).factorial
def cK (k : ℕ) : ℚ := (-1) ^ k * pH ^ (2 * k) / (2 * k).factorial
def sK' (k : ℕ) : ℚ := sK k - if k = 0 then 3 / 2 else 0
def cK' (k : ℕ) : ℚ := -cK (k + 1) - if k = 0 then 1 else 0

private theorem pol_ts : polyPos 100 sK' 11 tSW 40 (2 ^ 37 + 2 ^ 28) (3 * 2 ^ 44) = true := by decide +kernel
private theorem pol_tc : polyPos 100 cK' 10 tCW 40 (2 ^ 37 + 2 ^ 28) (2 ^ 45) = true := by decide +kernel

private theorem psS (y : ℝ) : ∀ m : ℕ, ps true (2 * m) (pH * y) = y * ∑ k ∈ range m, (sK k : ℝ) * (y ^ 2) ^ k
  | 0 => by simp [ps]
  | m + 1 => by
    have ih := psS y m
    unfold ps at ih ⊢
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, mul_add, (sg_odd m).1, (sg_odd m).2]
    unfold sK; push_cast; ring

private theorem psC (y : ℝ) : ∀ m : ℕ, ps false (2 * m) (pH * y) = ∑ k ∈ range m, (cK k : ℝ) * (y ^ 2) ^ k
  | 0 => by simp [ps]
  | m + 1 => by
    have ih := psC y m
    unfold ps at ih ⊢
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, (sg_even m).1, (sg_even m).2]
    unfold cK; push_cast; ring

/-- For `0 ≤ d`. -/
private theorem trig_pos {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2 + 1 / 2 ^ 12) :
    |Real.sin (Real.pi / 2 * d) - sT d| ≤ 4 / 5 / 2 ^ 55 ∧ |Real.cos (Real.pi / 2 * d) - (1 - mT d)| ≤ 101 / 100 / 2 ^ 57 := by
  obtain ⟨p0, p1, p2⟩ := pH_near
  have hS := (fr_near true 22 (Real.sqrt_nonneg d) p0 p2).2
  have hC := (fr_near false 22 (Real.sqrt_nonneg d) p0 p2).2
  rw [Real.sq_sqrt h0] at hS hC
  rw [show 22 = 2 * 11 by rfl, psS] at hS
  rw [show 22 = 2 * 11 by rfl, psC] at hC
  have t0 : 0 ≤ (pH : ℝ) * d := mul_nonneg p0 h0
  have t1 : (pH : ℝ) * d ≤ 4 / 5 := (mul_le_mul p1 h1 h0 (by norm_num)).trans (by norm_num)
  have tl : ((pH : ℝ) * d) ^ 22 / (Nat.factorial 22 : ℕ) + 1 / 2 ^ 200 * d ≤ 1 / 2 ^ 70 := by
    have f : Nat.factorial 22 = 1124000727777607680000 := by decide +kernel
    have a : ((pH : ℝ) * d) ^ 22 / (Nat.factorial 22 : ℕ) ≤ (4 / 5) ^ 22 / (Nat.factorial 22 : ℕ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ t0 t1 22) (by positivity)
    rw [f] at a ⊢
    norm_num at a h1 ⊢; linarith only [a, h1]
  replace hS := hS.trans tl
  replace hC := hC.trans tl
  have w0 : 0 ≤ d ^ 2 := sq_nonneg d
  have w1 : d ^ 2 ≤ 1 / 4 + 1 / 2 ^ 11 := (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
  have w2 : d ^ 2 ≤ 2 * ((2 ^ 37 + 2 ^ 28 : ℤ) : ℝ) / 2 ^ 40 := w1.trans (by push_cast; norm_num)
  have a := polyPos_spec pol_ts w0 w2
  have b := polyPos_spec pol_tc w0 w2
  have eS : ∑ k ∈ range 11, (sK k : ℝ) * (d ^ 2) ^ k = 3 / 2 + ∑ k ∈ range 11, (sK' k : ℝ) * (d ^ 2) ^ k := by
    rw [sum_range_succ' _ 10, sum_range_succ' (fun k => (sK' k : ℝ) * (d ^ 2) ^ k) 10]
    have e1 : ∀ k : ℕ, sK' (k + 1) = sK (k + 1) := fun k => by unfold sK'; rw [ite_eq_right (Nat.succ_ne_zero k), sub_zero]
    have e0 : ((sK' 0 : ℚ) : ℝ) = sK 0 - 3 / 2 := by unfold sK'; push_cast; simp
    simp only [e1]; rw [e0]; ring
  have eC : ∑ k ∈ range 11, (cK k : ℝ) * (d ^ 2) ^ k = 1 - d ^ 2 * (1 + ∑ k ∈ range 10, (cK' k : ℝ) * (d ^ 2) ^ k) := by
    rw [sum_range_succ' _ 10, sum_range_succ' _ 9, sum_range_succ' (fun k => (cK' k : ℝ) * (d ^ 2) ^ k) 9]
    have e1 : ∀ k : ℕ, ((cK' (k + 1) : ℚ) : ℝ) = -cK (k + 1 + 1) := fun k => by
      unfold cK'; rw [ite_eq_right (Nat.succ_ne_zero k), sub_zero]; push_cast; rfl
    have e0 : ((cK' 0 : ℚ) : ℝ) = -cK (0 + 1) - 1 := by unfold cK'; push_cast; simp
    have e2 : ((cK 0 : ℚ) : ℝ) = 1 := by unfold cK; norm_num
    have e3 : d ^ 2 * ∑ k ∈ range 9, -(cK (k + 1 + 1) : ℝ) * (d ^ 2) ^ (k + 1) = -∑ k ∈ range 9, (cK (k + 1 + 1) : ℝ) * (d ^ 2) ^ (k + 1 + 1) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
    simp only [e1]; rw [e0, e2]
    linear_combination e3
  rw [eS] at hS; rw [eC] at hC
  constructor
  · unfold sT
    generalize ∑ k ∈ range 11, (sK' k : ℝ) * (d ^ 2) ^ k = B at hS a
    generalize evw tSW (d ^ 2) = W at a
    have k : |d * (W - B)| ≤ (1 / 2 + 1 / 2 ^ 12) * (3 / 2 ^ 56) := by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul h1 (a.trans (by push_cast; norm_num)) (abs_nonneg _) (by norm_num)
    rw [show Real.sin (Real.pi / 2 * d) - (d * (3 / 2) + d * W) = (Real.sin (Real.pi / 2 * d) - d * (3 / 2 + B)) - d * (W - B) by ring]
    refine (abs_sub _ _).trans ((add_le_add hS k).trans (by norm_num))
  · unfold mT
    generalize ∑ k ∈ range 10, (cK' k : ℝ) * (d ^ 2) ^ k = B at hC b
    generalize evw tCW (d ^ 2) = W at b
    have k : |d ^ 2 * (W - B)| ≤ (1 / 4 + 1 / 2 ^ 11) * (1 / 2 ^ 55) := by
      rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul w1 (b.trans (by push_cast; norm_num)) (abs_nonneg _) (by norm_num)
    rw [show Real.cos (Real.pi / 2 * d) - (1 - d ^ 2 * (1 + W)) = (Real.cos (Real.pi / 2 * d) - (1 - d ^ 2 * (1 + B))) + d ^ 2 * (W - B) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hC k).trans (by norm_num))

/-- **`sin` and `cos` of the reduced argument.** -/
theorem trig_near {d : ℝ} (h : |d| ≤ 1 / 2 + 1 / 2 ^ 12) :
    |Real.sin (Real.pi / 2 * d) - sT d| ≤ 4 / 5 / 2 ^ 55 ∧ |Real.cos (Real.pi / 2 * d) - (1 - mT d)| ≤ 101 / 100 / 2 ^ 57 := by
  rcases le_total 0 d with h0 | h0
  · exact trig_pos h0 ((le_abs_self d).trans h)
  · obtain ⟨a, b⟩ := trig_pos (d := -d) (by linarith only [h0]) ((neg_le_abs d).trans h)
    have e1 : sT (-d) = -sT d := by unfold sT; rw [neg_sq]; ring
    have e2 : mT (-d) = mT d := by unfold mT; rw [neg_sq]
    rw [mul_neg, Real.sin_neg, e1, show -Real.sin (Real.pi / 2 * d) - -sT d = -(Real.sin (Real.pi / 2 * d) - sT d) by ring, abs_neg] at a
    rw [mul_neg, Real.cos_neg, e2] at b
    exact ⟨a, b⟩

/-! ## The quadrant -/

/-- The sign and the arrangement in the quadrant `j`. -/
noncomputable def qS (j : ℕ) : ℝ := if j % 4 = 0 ∨ j % 4 = 3 then -1 else 1
noncomputable def qV (j : ℕ) (F G s c : ℝ) : ℝ := if j % 2 = 0 then F * c + G * s else F * s - G * c

/-- **`S` and `C` by the quadrant.** -/
theorem quad (c : Bool) {F G : ℝ → ℝ} {E x d : ℝ} {N : ℤ} {j : ℕ} (hj : (j : ℤ) % 4 = (N + if c then 1 else 0) % 4) (hx : x ^ 2 = N + d)
    (h : Near F G E x) :
    |fresnel c x - (1 / 2 + qS j * qV j (F x) (G x) (Real.sin (Real.pi / 2 * d)) (Real.cos (Real.pi / 2 * d)))| ≤ E := by
  obtain ⟨h1, h2⟩ := h
  unfold US at h1; unfold UC at h2
  rw [hx] at h1 h2
  obtain ⟨q, r, hr0, hr, hN⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 4 ∧ N = r + 4 * q :=
    ⟨N / 4, N % 4, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have e : Real.pi / 2 * ((N : ℝ) + d) = Real.pi / 2 * r + Real.pi / 2 * d + q * (2 * Real.pi) := by rw [hN]; push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add, Real.sin_add] at h1 h2
  generalize Real.sin (Real.pi / 2 * d) = s at h1 h2 ⊢
  generalize Real.cos (Real.pi / 2 * d) = k at h1 h2 ⊢
  have c1 : Real.cos (Real.pi / 2 * (1 : ℤ)) = 0 := by rw [Int.cast_one, mul_one, Real.cos_pi_div_two]
  have s1 : Real.sin (Real.pi / 2 * (1 : ℤ)) = 1 := by rw [Int.cast_one, mul_one, Real.sin_pi_div_two]
  have c2 : Real.cos (Real.pi / 2 * (2 : ℤ)) = -1 := by rw [show Real.pi / 2 * ((2 : ℤ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]
  have s2 : Real.sin (Real.pi / 2 * (2 : ℤ)) = 0 := by rw [show Real.pi / 2 * ((2 : ℤ) : ℝ) = Real.pi by push_cast; ring, Real.sin_pi]
  have c3 : Real.cos (Real.pi / 2 * (3 : ℤ)) = 0 := by
    rw [show Real.pi / 2 * ((3 : ℤ) : ℝ) = Real.pi / 2 + Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have s3 : Real.sin (Real.pi / 2 * (3 : ℤ)) = -1 := by
    rw [show Real.pi / 2 * ((3 : ℤ) : ℝ) = Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have c0 : Real.cos (Real.pi / 2 * (0 : ℤ)) = 1 := by rw [Int.cast_zero, mul_zero, Real.cos_zero]
  have s0 : Real.sin (Real.pi / 2 * (0 : ℤ)) = 0 := by rw [Int.cast_zero, mul_zero, Real.sin_zero]
  have hj4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hj2 : j % 2 = j % 4 % 2 := by omega
  have hjr : ((j % 4 : ℕ) : ℤ) = (r + if c then 1 else 0) % 4 := by rw [hN] at hj; push_cast; split_ifs at hj ⊢ <;> omega
  unfold qS qV
  rw [hj2]
  generalize j % 4 = i at hj4 hjr
  have cr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  cases c
  · clear h2
    simp only [fresnel, Bool.false_eq_true, ite_false, add_zero] at hjr ⊢
    rcases cr with rfl | rfl | rfl | rfl
    · obtain rfl : i = 0 := by omega
      rw [c0, s0] at h1; norm_num; rw [abs_le] at h1 ⊢; constructor <;> linarith only [h1.1, h1.2]
    · obtain rfl : i = 1 := by omega
      rw [c1, s1] at h1; norm_num; rw [abs_le] at h1 ⊢; constructor <;> linarith only [h1.1, h1.2]
    · obtain rfl : i = 2 := by omega
      rw [c2, s2] at h1; norm_num; rw [abs_le] at h1 ⊢; constructor <;> linarith only [h1.1, h1.2]
    · obtain rfl : i = 3 := by omega
      rw [c3, s3] at h1; norm_num; rw [abs_le] at h1 ⊢; constructor <;> linarith only [h1.1, h1.2]
  · clear h1
    simp only [fresnel, ite_true] at hjr ⊢
    rcases cr with rfl | rfl | rfl | rfl
    · obtain rfl : i = 1 := by omega
      rw [c0, s0] at h2; norm_num; rw [abs_le] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2]
    · obtain rfl : i = 2 := by omega
      rw [c1, s1] at h2; norm_num; rw [abs_le] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2]
    · obtain rfl : i = 3 := by omega
      rw [c2, s2] at h2; norm_num; rw [abs_le] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2]
    · obtain rfl : i = 0 := by omega
      rw [c3, s3] at h2; norm_num; rw [abs_le] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2]

/-! ## The words of the quadrant -/

open FloatLib.Floats in
/-- The sign word. -/
theorem sign_word (j : BitVec 64) :
    ((j + 3#64) &&& 2#64) <<< 62 = if j.toNat % 4 = 0 ∨ j.toNat % 4 = 3 then 0x8000000000000000#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have h : ((j + 3#64) &&& 2#64).toNat = if j.toNat % 4 = 0 ∨ j.toNat % 4 = 3 then 2 else 0 := by
    rw [BitVec.toNat_and, show (2#64).toNat = 2 ^ 1 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_add,
      show (3#64).toNat = 3 from rfl]
    have := j.isLt
    by_cases c : j.toNat % 4 = 0 ∨ j.toNat % 4 = 3
    · rw [ite_eq_left c, decide_eq_true (by omega)]; rfl
    · rw [ite_eq_right c, decide_eq_false (by omega)]; rfl
  rw [BitVec.toNat_shiftLeft, h]
  split_ifs <;> rfl

theorem odd_word (j : BitVec 64) : (j &&& 1#64) = 0#64 ↔ j.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Iff.rfl

end Mathri.Special.Fresnel.F64
