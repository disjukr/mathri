/-
The constants and the facts on the reals of `Mathri.Special.Expint.F32.P0.Kernel`.
-/
module

public import Mathri.Special.Expint.F32.P0.Cert
public import Mathri.Log.Spec
public import Mathri.Special.F32.LogAt
import Mathri.Special.ExpintE1.F32.P0.Kernel
import Mathri.Real.ErfcxTay
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv decodes_dq)
open Mathri.Special.Dawson (pvQ pvQ_cast)
open Mathri.Special.Shi (farM far_err)
open Mathri.Special.ExpintE1 (exp_neg_le expintE1R expintE1R_le expintE1R_nonneg)
open Mathri.Special.Expint.F32.P0.Data (S wG wZH wZL R P)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

private theorem exp_le (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
  have := pow_le_pow_left₀ (Real.exp_pos 1).le h n
  rwa [← Real.exp_nat_mul, mul_one] at this

/-! ## The constants -/

theorem binS_cast (n : ℕ) (s : ℚ) :
    ((binS n s : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (binC k : ℝ) * (s : ℝ) ^ (k + 1) := by
  unfold binS
  push_cast
  rw [pvQ_cast, pv_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]; ring

theorem cR_mem : (cLo : ℝ) ≤ cR ∧ cR ≤ cHi := by
  obtain ⟨c1, c2⟩ := (Enclosure.converges_log (by norm_num : (0 : ℚ) < 48)).contains 90
  have hε : (48 : ℝ) ^ 220 / (220 + 1).factorial * Real.exp 48 ≤ 1 / 2 ^ 80 := by
    have h := exp_le 48
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inr rfl) hε (by norm_num) le_rfl
  have hb := binS_cast 220 (-48)
  push_cast at hb c1 c2
  rw [show (-1 : ℝ) * 48 = -48 by norm_num, ← hb] at h
  have h0 := cR_eq (x := 48) (by norm_num)
  have h1 := expintE1R_le (x := 48) (by norm_num)
  have h2 := expintE1R_nonneg (x := 48) (by norm_num)
  have h3 := (exp_neg_le 48).trans (by norm_num : (1 : ℝ) / 2.7 ^ 48 ≤ 1 / 2 ^ 68)
  push_cast at h3
  have hs : (1 : ℝ) / 2 ^ 80 * 48 + 1 / 2 ^ 68 ≤ 1 / 2 ^ 66 := by norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have h30 := Real.exp_pos (-48)
  unfold cLo cHi
  push_cast
  constructor <;> linarith only [c1, c2, a1, a2, h0, h1, h2, h3, hs, h30]

theorem G_near : |(dq wG : ℝ) + cR| ≤ 1 / 2 ^ 50 := by
  obtain ⟨-, -, g1, g2⟩ := G_ok
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  have g2' := (Rat.cast_le (K := ℝ)).2 g2
  push_cast at g1' g2'
  obtain ⟨h1, h2⟩ := cR_mem
  rw [abs_le]; constructor <;> linarith only [g1', g2', h1, h2]

theorem zq_mem : (1 : ℝ) / 4 ≤ zq ∧ (zq : ℝ) ≤ 1 / 2 ∧ (37 : ℝ) / 100 ≤ zq ∧ (zq : ℝ) ≤ 373 / 1000 := by
  have h : 1 / 4 ≤ zq ∧ zq ≤ 1 / 2 ∧ 37 / 100 ≤ zq ∧ zq ≤ 373 / 1000 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this

/-- **`Ei(zq)` is tiny.** -/
theorem ei_zq : |expintR zq| ≤ 1 / 2 ^ 58 := by
  obtain ⟨-, z2, -, -⟩ := zq_mem
  have hz0 : (0 : ℝ) < zq := by have := zq_mem.1; linarith only [this]
  have hzq : (0 : ℚ) < zq := by exact_mod_cast hz0
  obtain ⟨c1, c2⟩ := (Enclosure.converges_log hzq).contains 90
  have hε : (1 / 2 : ℝ) ^ 30 / (30 + 1).factorial * Real.exp (1 / 2) ≤ 1 / 2 ^ 60 := by
    have h := (Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by simpa using exp_le 1)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inl rfl) hε hz0.le z2
  rw [one_mul, ← binS_cast] at h
  obtain ⟨-, -, b1, b2⟩ := Z_ok
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  push_cast at b1' b2'
  obtain ⟨h1, h2⟩ := cR_mem
  obtain ⟨a1, a2⟩ := abs_le.1 h
  rw [expintR_eq hz0.ne', abs_le]
  constructor <;> linarith only [b1', b2', h1, h2, a1, a2, c1, c2, z2]

theorem expintR_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : expintR x ≤ expintR y := by
  have := expintR_sub_ge hx h
  linarith only [this, h]

/-- **`Ei` away from its zero.** -/
theorem abs_ei_ge {x : ℝ} (hx : 0 < x) : 2.7 * |x - zq| - 1 / 2 ^ 58 ≤ |expintR x| := by
  have hz0 : (0 : ℝ) < zq := by have := zq_mem.1; linarith only [this]
  obtain ⟨e1, e2⟩ := abs_le.1 ei_zq
  rcases le_total x zq with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have h1 := expintR_sub_ge hx h
    have h2 := neg_le_abs (expintR x)
    linarith only [h1, h2, e1, e2]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := expintR_sub_ge hz0 h
    have h2 := le_abs_self (expintR x)
    linarith only [h1, h2, e1, e2]

/-! ## On the reals -/

/-- **The series**, up to `12`. -/
theorem ser_real {x : ℝ} (h0 : 0 < x) (hx : x ≤ 12) :
    |2 ^ 30 * x * pv serT (x / 32) + (dq wG + Real.log x) - expintR x| ≤
      1 / 2 ^ 40 * x + 1 / 2 ^ 50 := by
  have hε : (12 : ℝ) ^ 60 / (60 + 1).factorial * Real.exp 12 ≤ 1 / 2 ^ 40 := by
    have h := exp_le 12
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inl rfl) hε h0.le hx
  have e : ∑ k ∈ Finset.range 60, (binC k : ℝ) * (1 * x) ^ (k + 1) =
      2 ^ 30 * x * pv serT (x / 32) := by
    unfold serT
    rw [pv_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    have : (32 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_pow, pow_succ, one_mul]; field_simp
  rw [e, one_mul] at h
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨b1, b2⟩ := abs_le.1 G_near
  rw [expintR_eq h0.ne', abs_le]
  constructor <;> linarith only [a1, a2, b1, b2]

/-- **Around the zero.** -/
theorem zero_real {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 1 / 2) :
    |(x - zq) * pv Rq (4 * x - 3 / 2) - expintR x| ≤ 1 / 2 ^ 28 * |x - zq| + 1 / 2 ^ 58 := by
  have he : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 / 2 →
      |pv expT (4 * x - 3 / 2) - Real.exp x| ≤ ((1 / 2 ^ 60 : ℚ) : ℝ) := by
    intro x x1 x2
    have hx0 : 0 < x := by linarith only [x1]
    have h := abs_exp_sub_sum_le x 20
    rw [abs_of_pos hx0, abs_sub_comm] at h
    have e : pv expT (4 * x - 3 / 2) = ∑ k ∈ Finset.range 20, x ^ k / (k.factorial : ℝ) := by
      unfold expT
      rw [pv_pshift, pv_map_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [show (3 : ℝ) / 2 + (4 * x - 3 / 2) = 4 * x by ring, mul_pow]
      have : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [e]
    refine h.trans ?_
    have h3 := (Real.exp_le_exp.2 (by linarith only [x2] : x ≤ 1)).trans (by simpa using exp_le 1)
    have h4 := pow_le_pow_left₀ hx0.le x2 20
    refine (mul_le_mul (div_le_div_of_nonneg_right h4 (by positivity)) h3 (Real.exp_pos _).le
      (by positivity)).trans ?_
    norm_num [Nat.factorial]
  obtain ⟨z1, z2, -, -⟩ := zq_mem
  have h := zero_spec (p := Rq) (e := expT) (z := zq) (δ := 1 / 2 ^ 28) (δe := 1 / 2 ^ 60)
    (η := 1 / 2 ^ 58) (by norm_num) ⟨z1, z2⟩ (by push_cast; exact ei_zq) he R_res h1 h2
  push_cast at h; exact h

private theorem base12 : |Real.exp 12 * pv Pq (7 / 16) / 12 - expintR 12| ≤
    ((1 / 2 ^ 28 : ℚ) : ℝ) * (Real.exp 12 / 12) := by
  have hε : (12 : ℝ) ^ 60 / (60 + 1).factorial * Real.exp 12 ≤ 1 / 2 ^ 40 := by
    have h := exp_le 12
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inl rfl) hε (by norm_num) le_rfl
  have hb := binS_cast 60 12
  push_cast at hb
  rw [one_mul, ← hb] at h
  obtain ⟨l1, l2⟩ := (Enclosure.converges_log (by norm_num : (0 : ℚ) < 12)).contains 80
  obtain ⟨c1, c2⟩ := (Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12)).contains 80
  obtain ⟨b1, b2, b3, b4⟩ := P_base
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  have b3' := (Rat.cast_le (K := ℝ)).2 b3
  have b4' := (Rat.cast_le (K := ℝ)).2 b4
  push_cast [pvQ_cast] at b1' b2' b3' b4' c1 c2 l1 l2
  obtain ⟨g1, g2⟩ := cR_mem
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have hE := Real.exp_pos 12
  have he := Real.exp_pos (-12)
  have hEe : Real.exp 12 * Real.exp (-12) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hF := expintR_eq (x := 12) (by norm_num)
  set F := expintR 12
  set Lo : ℝ := ((Enclosure.log 12 80).lo : ℝ) + binS 60 12 - cHi
  set Hi : ℝ := ((Enclosure.log 12 80).hi : ℝ) + binS 60 12 - cLo
  have hLo : Lo - 12 / 2 ^ 40 ≤ F := by linarith only [hF, a1, l1, g2]
  have hHi : F ≤ Hi + 12 / 2 ^ 40 := by linarith only [hF, a2, l2, g1]
  have hHi0 : 0 ≤ Hi := by linarith only [b3', l1, l2, g1, g2]
  have d1 := mul_le_mul_of_nonneg_right hLo he.le
  have d2 := mul_le_mul_of_nonneg_right hHi he.le
  have d3 := mul_le_mul_of_nonneg_left c1 b3'
  have d4 := mul_le_mul_of_nonneg_left c2 hHi0
  have d5 := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ 12 / 2 ^ 40)
  have key : |pv Pq (7 / 16) / 12 - F * Real.exp (-12)| ≤ 1 / 2 ^ 28 / 12 := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, d3, d4, d5, b1', b2', b4']
  have := mul_le_mul_of_nonneg_left key hE.le
  rw [show Real.exp 12 * pv Pq (7 / 16) / 12 - F =
      Real.exp 12 * (pv Pq (7 / 16) / 12 - F * Real.exp (-12)) by
    linear_combination F * hEe, abs_mul, abs_of_pos hE]
  push_cast
  linarith only [this]

/-- **`P` on `[12, 96]`.** -/
theorem P_spec {x : ℝ} (hx : 12 ≤ x) (hx2 : x ≤ 96) :
    |Real.exp x * pv Pq (12 / x - 9 / 16) / x - expintR x| ≤ 1 / 2 ^ 28 * (Real.exp x / x) := by
  have h := far_spec (p := Pq) (κ := 1 / 2 ^ 28) (by norm_num) (n := 64) P_res (by norm_num) base12
    hx hx2
  push_cast at h; exact h

/-- **Overflow.** -/
theorem expintR_over {x : ℝ} (hx : 12222096 / 131072 ≤ x) : 2 ^ 128 ≤ expintR x := by
  refine le_trans ?_ (expintR_mono (by norm_num) hx)
  have h := P_spec (x := 12222096 / 131072) (by norm_num) (by norm_num)
  have hc := ((Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12222096 / 131072)).contains 220).2
  have hb := (Rat.cast_le (K := ℝ)).2 P_over
  push_cast [pvQ_cast] at hb hc
  set b : ℝ := 12222096 / 131072 with hbd
  have hE := Real.exp_pos b
  have h1 := (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ 128)).trans hb
  have h2 := mul_le_mul_of_nonneg_left h1 hE.le
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have h3 := (abs_le.1 h).2
  have e : Real.exp b * ((pv Pq (12 / b - 9 / 16) - 1 / 2 ^ 28) / b) =
      Real.exp b * pv Pq (12 / b - 9 / 16) / b - 1 / 2 ^ 28 * (Real.exp b / b) := by ring
  rw [e] at h2
  exact h2.trans (sub_le_comm.1 h3)

/-- **The last results in range.** -/
theorem expintR_under {x : ℝ} (h0 : 0 < x) (hx : x ≤ 12222095 / 131072) :
    (1 + 1 / 2 ^ 25) * expintR x ≤ F32.maxR := by
  have hmax : F32.maxR = 16777215 * 2 ^ 104 := by
    rw [F32.maxR, F32.posMax_eq]; norm_cast
  rw [hmax]
  refine le_trans (mul_le_mul_of_nonneg_left (expintR_mono h0 hx) (by positivity)) ?_
  have h := P_spec (x := 12222095 / 131072) (by norm_num) (by norm_num)
  have hc := ((Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12222095 / 131072)).contains 220).1
  have hb := (Rat.cast_le (K := ℝ)).2 P_under
  push_cast [pvQ_cast] at hb hc
  set b : ℝ := 12222095 / 131072 with hbd
  have hE := Real.exp_pos b
  have h1 := hb.trans (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 16777215 * 2 ^ 104))
  have h2 := mul_le_mul_of_nonneg_left h1 hE.le
  rw [mul_left_comm (Real.exp b) (16777215 * 2 ^ 104), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 25)
  have e : Real.exp b * ((1 + 1 / 2 ^ 25) * ((pv Pq (12 / b - 9 / 16) + 1 / 2 ^ 28) / b)) =
      (1 + 1 / 2 ^ 25) *
        (Real.exp b * pv Pq (12 / b - 9 / 16) / b + 1 / 2 ^ 28 * (Real.exp b / b)) := by ring
  rw [e] at h2
  linarith only [h2, h3]

/-- `P ≥ 3/4`. -/
theorem P_ge {x : ℝ} (hx : 12 ≤ x) (hx2 : x ≤ 96) : 3 / 4 ≤ pv Pq (12 / x - 9 / 16) := by
  have ht0 : 0 < x := by linarith only [hx]
  have hw1 : 1 / 8 ≤ 12 / x := by rw [le_div_iff₀ ht0]; linarith only [hx2]
  have hw2 : 12 / x ≤ 1 := by rw [div_le_iff₀ ht0]; linarith only [hx]
  have hb := abs_pv_le_pbnd (padd Pq [-1]) (w := 7 / (8 * (8 : ℕ))) (by positivity) 8
    (-(7 / 16)) (s := 12 / x - 9 / 16) (by push_cast; linarith only [hw1])
    (by push_cast; linarith only [hw2])
  have hr := (Rat.cast_le (K := ℝ)).2 P_low
  have h := (abs_le.1 (hb.trans hr)).1
  rw [pv_padd] at h
  simp only [pv_cons, pv_nil] at h
  push_cast at h
  linarith only [h]

end Mathri.Special.Expint
