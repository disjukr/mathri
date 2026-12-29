/-
**In the transition region** the binary32 `jv` and `yv` are near enough (`tr_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.Part
public import Mathri.Special.BesselJV.F32.TrnVal
import Mathri.Special.BesselJV.TransAll
import Mathri.Special.BesselJV.Refl
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.BesselN (ev2)

set_option exponentiation.threshold 2000

private theorem mf_le {F D r m : ℝ} (h1 : r * |D| ≤ m) (h2 : r * |F| ≤ 2 * m) : r * mF F D ≤ m := by
  rw [mF]
  rcases le_total |D| (|F| / 2) with h | h
  · rw [max_eq_right h]; linarith only [h2]
  · rw [max_eq_left h]; exact h1

private theorem nT {i : ℕ} (h : i < 3) : nTJ i = tJ i ∧ nTY i = tY i := by
  obtain ⟨a, b, c⟩ := tJ_eq
  obtain ⟨a', b', c'⟩ := tY_eq
  interval_cases i
  exacts [⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩]

variable {a d : Binary64} {x : ℝ}

/-- **`trV`.** -/
theorem tr_ok (fma : Bool) (fa : Fin64 a) (fd : Fin64 d) (a6 : 6 ≤ val a) (a24 : val a ≤ 2 ^ 24) (x0 : 0 < x) (hd : Re (val d) (x ^ 2 - val a ^ 2) (1 / 2 ^ 51))
    (hS : x ^ 2 - val a ^ 2 = 0 ∨ 1 / 2 ^ 60 ≤ |x ^ 2 - val a ^ 2|)
    (h0 : -(40004 / 10000) * val a ^ 4 ≤ (x ^ 2 - val a ^ 2) ^ 3) (h1 : x ^ 2 - val a ^ 2 ≤ 3399991 / 100000 ∨ (x ^ 2 - val a ^ 2) ^ 3 ≤ 25001 / 1000 * val a ^ 4) :
    PartOK (val a) x (trV fma false a d) (trV fma true a d) := by
  have A0 : 0 < val a := by linarith only [a6]
  obtain ⟨q, q0, h3, q1, q2⟩ := q_ex a6 a24
  have q6 : ((x ^ 2 - val a ^ 2) * q ^ 2) ^ 3 * val a ^ 4 = (x ^ 2 - val a ^ 2) ^ 3 := by
    linear_combination (x ^ 2 - val a ^ 2) ^ 3 * (q ^ 3 * val a ^ 2 + 1) * h3
  have A4 : 0 < val a ^ 4 := by positivity
  have s0 : -(15875 / 10000) ≤ (x ^ 2 - val a ^ 2) * q ^ 2 := by
    by_contra c
    have c := not_le.1 c
    have : (15875 / 10000 : ℝ) ^ 3 < (-((x ^ 2 - val a ^ 2) * q ^ 2)) ^ 3 := pow_lt_pow_left₀ (by linarith only [c]) (by norm_num) (by norm_num)
    have m := mul_lt_mul_of_pos_right this A4
    rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul, neg_mul, q6] at m
    norm_num at m h0; linarith only [m, h0, A4]
  have s1 : (x ^ 2 - val a ^ 2) * q ^ 2 ≤ 31186 / 10000 := by
    have q22 : q ^ 2 ≤ (302854 / 1000000) ^ 2 := by
      refine pow_le_pow_left₀ q0.le ?_ 2
      by_contra c
      have c := pow_lt_pow_left₀ (not_le.1 c) (by norm_num) (n := 3) (by norm_num)
      have a2 := pow_le_pow_left₀ (by norm_num) a6 2
      have := mul_lt_mul_of_pos_right c (by positivity : 0 < val a ^ 2)
      rw [h3] at this; norm_num at this a2; linarith only [this, a2]
    rcases h1 with h | h
    · rcases le_total (x ^ 2 - val a ^ 2) 0 with n | n
      · have := mul_nonneg (neg_nonneg.2 n) (sq_nonneg q)
        linarith only [this]
      · have := mul_le_mul h q22 (sq_nonneg q) (by norm_num)
        norm_num at this ⊢; linarith only [this]
    · by_contra c
      have c := pow_lt_pow_left₀ (not_le.1 c) (by norm_num) (n := 3) (by norm_num)
      have m := mul_lt_mul_of_pos_right c A4
      rw [q6] at m
      norm_num at m h; linarith only [m, h, A4]
  obtain ⟨i, hi, ti, ⟨f1, e1, b1⟩, f2, e2, b2⟩ := trV_ok fma fa fd a6 a24 q0 h3 q1 q2 hd hS s0 s1
  obtain ⟨mJ, mY, dJ, dY, ⟨j1, j2, j3⟩, ⟨y1, y2, y3⟩, hε, hJ, hY, hDJ, hDY⟩ := trans_at (S := (x ^ 2 - val a ^ 2) * q ^ 2) A0 q0 (q1.trans (by norm_num)) h3
    (by linarith only [s0]) (by linarith only [s1])
  have hx : BesselJV.xT (val a) q ((x ^ 2 - val a ^ 2) * q ^ 2) = x := by
    rw [BesselJV.xT, show 1 + q * ((x ^ 2 - val a ^ 2) * q ^ 2) = (x / val a) ^ 2 by
      rw [div_pow, eq_div_iff (by positivity)]; linear_combination (x ^ 2 - val a ^ 2) * h3, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ A0.ne']
  have j3 := j3 (i : ℤ) (by positivity) (by exact_mod_cast hi) (by exact_mod_cast ti)
  have y3 := y3 (i : ℤ) (by positivity) (by exact_mod_cast hi) (by exact_mod_cast ti)
  rw [← (nT hi).1] at j3
  rw [← (nT hi).2] at y3
  have k0 : BesselJV.K0 ≠ 0 := BesselJV.K0_pos.ne'
  have r0 : 0 < √q := Real.sqrt_pos.2 q0
  have rr : √q * √q = q := Real.mul_self_sqrt q0.le
  simp only [BesselJV.fT, BesselJV.vT, hx, mul_div_cancel₀ _ k0] at j1 j2 j3 y1 y2 y3
  push_cast at j3 y3
  have w := wr_jv A0.le x0
  have fV : ∀ {F m : ℝ}, q * |F / √q| ≤ 2 * m → √q * |F| ≤ 2 * m := fun {F m} h => by
    rw [abs_div, abs_of_pos r0, ← mul_div_assoc, div_le_iff₀ r0] at h
    refine le_of_mul_le_mul_right ?_ r0
    rw [show √q * |F| * √q = √q * √q * |F| by ring, rr]; exact h
  have vV : ∀ {F m : ℝ}, |q * F / √q| ≤ m → √q * |F| ≤ m := fun {F m} h => by
    rw [abs_div, abs_mul, abs_of_pos r0, abs_of_pos q0, div_le_iff₀ r0] at h
    refine le_of_mul_le_mul_right ?_ r0
    rw [show √q * |F| * √q = √q * √q * |F| by ring, rr]; exact h
  have MJ := mf_le (vV j1) (fV j2)
  have MY := mf_le (vV y1) (fV y2)
  have er : ∀ {E F v k : ℝ} {d : ℝ}, |v - √q * E| ≤ k * √q → |E - F / √q| ≤ d → |v - F| ≤ √q * (d + k) := fun {E F v k d} h1 h2 => by
    have m := mul_le_mul_of_nonneg_left h2 r0.le
    rw [← abs_of_pos r0, ← abs_mul, abs_of_pos r0, mul_sub, mul_div_cancel₀ _ r0.ne'] at m
    have := abs_sub_le v (√q * E) F
    linarith only [m, this, h1]
  have EJ := er e1 j3
  have EY := er e2 y3
  have mj0 : (0 : ℝ) ≤ mJ := (abs_nonneg _).trans j1
  have my0 : (0 : ℝ) ≤ mY := (abs_nonneg _).trans y1
  have MF : ∀ F D : ℝ, 0 ≤ mF F D := fun F D => (abs_nonneg _).trans (le_max_left _ _)
  have hJ' : (mJ : ℝ) ≤ 11 / 10 := by have := (Rat.cast_le (K := ℝ)).2 hJ; push_cast at this; linarith only [this]
  have hY' : (mY : ℝ) ≤ 5 / 2 := by have := (Rat.cast_le (K := ℝ)).2 hY; push_cast at this; linarith only [this]
  have hε' : 15708 / 10000 * ((mJ : ℝ) * dY + mY * dJ) ≤ 5 / 268435456 := by have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; linarith only [this]
  have dj0 : (0 : ℝ) ≤ dJ := (abs_nonneg _).trans j3
  have dy0 : (0 : ℝ) ≤ dY := (abs_nonneg _).trans y3
  have pi2 : Real.pi / 2 ≤ 15708 / 10000 := by have := Real.pi_lt_d4; linarith only [this]
  -- the reflected error for errors `√q·e₁` and `√q·e₂`
  have K : ∀ {eJ eY e₁ e₂ : ℝ}, 0 ≤ e₁ → 0 ≤ e₂ → |eJ| ≤ √q * e₁ → |eY| ≤ √q * e₂ → ∀ c s,
      |c * eJ - s * eY| ≤ 15708 / 10000 * (e₁ * mY + e₂ * mJ) * (3 / 2 * CV (val a) x c s) := fun {eJ eY e₁ e₂} p1 p2 g1 g2 c s => by
    refine (refl_err w c s g1 g2).trans (mul_le_mul ?_ (aL_cv _ _) (by positivity)
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg p1 my0) (mul_nonneg p2 mj0))))
    refine mul_le_mul pi2 ?_ (add_nonneg (mul_nonneg (by positivity) (MF _ _)) (mul_nonneg (by positivity) (MF _ _))) (by norm_num)
    have a1 := mul_le_mul_of_nonneg_left MY p1
    have a2 := mul_le_mul_of_nonneg_left MJ p2
    linarith only [a1, a2]
  have r1 : √q ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith only [q1]⟩
  have big : (7 : ℝ) ≤ 2 ^ 700 := le_trans (by norm_num : (7 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨⟨f1, b1.trans (le_trans (by linarith only [r1]) big)⟩, ⟨f2, b2.trans (le_trans (by linarith only [r1]) big)⟩, .inl fun c s _ => ?_⟩
  obtain ⟨σ, τ, σ1, τ1, st⟩ := abs_add_two (c * val (trV fma false a d)) (s * val (trV fma true a d))
  have m2 := K (eJ := σ * val (trV fma false a d)) (eY := τ * val (trV fma true a d)) (e₁ := 3) (e₂ := 7) (by norm_num) (by norm_num)
    (by rw [abs_mul, σ1, one_mul]; linarith only [b1]) (by rw [abs_mul, τ1, one_mul]; linarith only [b2]) c s
  rw [show c * (σ * val (trV fma false a d)) - s * (τ * val (trV fma true a d)) = σ * (c * val (trV fma false a d)) - τ * (s * val (trV fma true a d)) by ring, ← st] at m2
  have C0 := CV_nonneg (val a) x c s
  have dJ' : (dJ : ℝ) ≤ 37 / 10 ^ 10 := by have := (Rat.cast_le (K := ℝ)).2 hDJ; push_cast at this; exact this
  have dY' : (dY : ℝ) ≤ 11 / 10 ^ 9 := by have := (Rat.cast_le (K := ℝ)).2 hDY; push_cast at this; exact this
  -- the values themselves
  have V : ∀ {v F e k : ℝ}, |v| ≤ k * √q → |v - F| ≤ √q * e → e ≤ 1 / 1000 → 0 ≤ k → √q * |F| ≤ 303 / 1000 * (k + 1 / 1000) := fun {v F e k} h1 h2 h3 k0 => by
    have t := abs_sub_abs_le_abs_sub F v
    rw [abs_sub_comm] at t
    have m := mul_le_mul_of_nonneg_left h3 r0.le
    have : |F| ≤ √q * (k + 1 / 1000) := by linarith only [t, m, h1, h2]
    refine (mul_le_mul_of_nonneg_left this r0.le).trans ?_
    rw [← mul_assoc, rr]; exact mul_le_mul_of_nonneg_right q1 (by linarith only [k0])
  have vJ := V b1 EJ (by norm_num; linarith only [dJ']) (by norm_num)
  have vY := V b2 EY (by norm_num; linarith only [dY']) (by norm_num)
  have sJ := (mul_le_mul_of_nonneg_left (le_max_left |jD (val a) x| (|jV (val a) x| / 2)) r0.le).trans MJ
  have sY := (mul_le_mul_of_nonneg_left (le_max_left |yD (val a) x| (|yV (val a) x| / 2)) r0.le).trans MY
  have p1 : 0 ≤ (dJ : ℝ) + 5 / 10 ^ 10 := by positivity
  have p2 : 0 ≤ (dY : ℝ) + 14 / 10 ^ 10 := by positivity
  have pp : 0 ≤ Real.pi / 2 := by positivity
  have hα : Real.pi / 2 * (√q * (dJ + 5 / 10 ^ 10) * |yD (val a) x| + √q * (dY + 14 / 10 ^ 10) * |jD (val a) x|) ≤ 2302 / 10 ^ 11 := by
    have a1 := mul_le_mul_of_nonneg_left sY p1
    have a2 := mul_le_mul_of_nonneg_left sJ p2
    refine (mul_le_mul pi2 (show _ ≤ ((dJ : ℝ) + 5 / 10 ^ 10) * mY + (dY + 14 / 10 ^ 10) * mJ by linarith only [a1, a2]) (by positivity) (by norm_num)).trans ?_
    norm_num at hε' ⊢; linarith only [hε', hJ', hY']
  have hβ : Real.pi / 2 * (√q * (dJ + 5 / 10 ^ 10) * |yV (val a) x| + √q * (dY + 14 / 10 ^ 10) * |jV (val a) x|) ≤ 32 / 10 ^ 9 := by
    have a1 := mul_le_mul (add_le_add_left dJ' (5 / 10 ^ 10)) vY (by positivity) (by norm_num)
    have a2 := mul_le_mul (add_le_add_left dY' (14 / 10 ^ 10)) vJ (by positivity) (by norm_num)
    refine (mul_le_mul pi2 (show _ ≤ (420 : ℝ) / 10 ^ 11 * (2122 / 1000) + 1240 / 10 ^ 11 * (910 / 1000) by norm_num at a1 a2 ⊢; linarith only [a1, a2]) (by positivity) (by norm_num)).trans ?_
    norm_num
  have m1 : |c * (val (trV fma false a d) - jV (val a) x) - s * (val (trV fma true a d) - yV (val a) x)| ≤ 2752 / 10 ^ 11 * CV (val a) x c s := by
    refine (refl_two w c s EJ EY).trans ?_
    have t := aL_mix (ε := 2752 / 10 ^ 11) (mul_nonneg pp (add_nonneg (mul_nonneg (mul_nonneg r0.le p1) (abs_nonneg _)) (mul_nonneg (mul_nonneg r0.le p2) (abs_nonneg _))))
      (hα.trans (by norm_num)) (le_trans (add_le_add hα hβ) (by norm_num)) (c * jV (val a) x - s * yV (val a) x) (c * jD (val a) x - s * yD (val a) x)
    unfold CV
    linarith only [t]
  have n2 := mul_le_mul_of_nonneg_right hJ' C0
  have n3 := mul_le_mul_of_nonneg_right hY' C0
  norm_num [-abs_mul] at m1 m2 ⊢
  linarith only [m1, m2, n2, n3, C0]

end Mathri.Special.BesselJV.F32
