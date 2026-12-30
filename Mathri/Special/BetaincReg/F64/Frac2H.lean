/-
One step of the fraction for two parameters of at least 8 in doubles, against the tails `T_k` (`f2S_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2G
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {a b x w s σ : ℝ}

/-- The step in reals: `T·T' = B·T + A`, `C` the product of two `β`. -/
private theorem step_real {T T' A B C E p q r m Ah Bh : ℝ} (hT : 0 < T) (hT' : 0 < T') (hB : 0 < B) (C0 : 0 ≤ C) (e : T' * T = B * T + A) (E0 : 0 ≤ E) (hE : E ≤ 100)
    (p0 : 0 < p) (q0 : 0 < q) (hp : |p - T * q| ≤ E / 2 ^ 53 * (T * q)) (hAh : |Ah - A| ≤ 1 / 2 ^ 53 * (182 / 10 * |A| + 27 / 100 * C)) (hAT : |A| ≤ 2 * (T' * T))
    (hC : C ≤ 2 * (T' * T)) (hBh : |Bh - B| ≤ 112 / 10 / 2 ^ 53 * B) {η : ℝ} (hη' : η * T ≤ 1 / 2 ^ 100 * (T' * T * p))
    (hm : |m - Ah * q| ≤ 1 / 2 ^ 53 * |Ah * q| + η) (hr : |r - (Bh * p + m)| ≤ 1 / 2 ^ 53 * |Bh * p + m| + (1 / 2 ^ 53 + 1 / 2 ^ 106) * |Bh * p| + η) :
    |r - T' * p| * T ≤ 1 / 2 ^ 53 * p * (123 / 10 * (B * T) + (193 / 10 + E) * |A| + 28 / 100 * C + 101 / 100 * (T' * T)) := by
  have TT : 0 < T' * T := mul_pos hT' hT
  have BT : 0 < B * T := mul_pos hB hT
  have A0 := abs_nonneg A
  have Tq : 0 < T * q := mul_pos hT q0
  have BT1 : B * T ≤ 3 * (T' * T) := by have := neg_abs_le A; linarith
  -- `T·q` against `p`
  have q1 : T * q ≤ (1 + 1 / 2 ^ 45) * p := by
    have h1 := (abs_le.1 hp).1
    have h2 := mul_le_mul_of_nonneg_right hE Tq.le
    rw [show E / 2 ^ 53 * (T * q) = 1 / 2 ^ 53 * (E * (T * q)) by ring] at h1
    norm_num at h1 h2 ⊢; linarith
  -- `Ah·q`
  have a1 : |Ah * q - A * q| * T ≤ 1 / 2 ^ 53 * (182 / 10 * |A| + 27 / 100 * C) * ((1 + 1 / 2 ^ 45) * p) := by
    rw [← sub_mul, abs_mul, abs_of_pos q0, mul_assoc, mul_comm q T]
    exact mul_le_mul hAh q1 Tq.le (by positivity)
  have a2 : |A * (T * q) - A * p| ≤ |A| * (E / 2 ^ 53 * ((1 + 1 / 2 ^ 45) * p)) := by
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left q1 (by positivity))) A0
  have a3 : |Ah * q| * T ≤ (|A| + 1 / 2 ^ 53 * (182 / 10 * |A| + 27 / 100 * C)) * ((1 + 1 / 2 ^ 45) * p) := by
    rw [abs_mul, abs_of_pos q0, mul_assoc, mul_comm q T]
    have := abs_add_le (Ah - A) A
    rw [sub_add_cancel] at this
    exact mul_le_mul (by linarith) q1 Tq.le (by positivity)
  -- `Bh·p`
  have b1 : |Bh * p - B * p| ≤ 112 / 10 / 2 ^ 53 * B * p := by rw [← sub_mul, abs_mul, abs_of_pos p0]; exact mul_le_mul_of_nonneg_right hBh p0.le
  have b2 := abs_add_le (Bh * p - B * p) (B * p)
  rw [sub_add_cancel, abs_of_pos (mul_pos hB p0)] at b2
  -- together, times `T`
  have c1 := abs_add_le (m - Ah * q) (Ah * q - A * q)
  rw [sub_add_sub_cancel] at c1
  have c2 : |(Bh * p + m) - T' * p| * T ≤ |Bh * p - B * p| * T + |m - A * q| * T + |A * (T * q) - A * p| := by
    have t := (abs_add_le _ _).trans (add_le_add_left (abs_add_le ((Bh * p - B * p) * T) ((m - A * q) * T)) |A * (T * q) - A * p|)
    rw [show (Bh * p - B * p) * T + (m - A * q) * T + (A * (T * q) - A * p) = ((Bh * p + m) - T' * p) * T by linear_combination p * e, abs_mul, abs_mul, abs_mul,
      abs_of_pos hT] at t
    exact t
  have c3 := abs_add_le ((Bh * p + m) - T' * p) (T' * p)
  rw [sub_add_cancel, abs_of_pos (mul_pos hT' p0)] at c3
  have c4 := abs_add_le (r - (Bh * p + m)) ((Bh * p + m) - T' * p)
  rw [sub_add_sub_cancel] at c4
  have k1 := mul_le_mul_of_nonneg_right (c4.trans (add_le_add_left hr _)) hT.le
  have k2 := mul_le_mul_of_nonneg_right c3 hT.le
  have k3 := mul_le_mul_of_nonneg_right (c1.trans (add_le_add_left hm _)) hT.le
  have k4 := mul_le_mul_of_nonneg_right b1 hT.le
  have k5 := mul_le_mul_of_nonneg_right b2 hT.le
  -- the products
  have P1 := mul_le_mul_of_nonneg_right hAT p0.le
  have P2 := mul_le_mul_of_nonneg_right hC p0.le
  have P3 := mul_le_mul_of_nonneg_right BT1 p0.le
  have P4 := mul_le_mul_of_nonneg_right hE (mul_nonneg A0 p0.le)
  have P5 : 0 ≤ T' * T * p := mul_nonneg TT.le p0.le
  have P6 : 0 ≤ |A| * p := mul_nonneg A0 p0.le
  have P7 : 0 ≤ C * p := mul_nonneg C0 p0.le
  have P8 : 0 ≤ B * T * p := mul_nonneg BT.le p0.le
  have P9 : 0 ≤ E * (|A| * p) := mul_nonneg E0 P6
  rw [show 1 / 2 ^ 53 * p * (123 / 10 * (B * T) + (193 / 10 + E) * |A| + 28 / 100 * C + 101 / 100 * (T' * T)) =
    1 / 2 ^ 53 * (123 / 10 * (B * T * p) + 193 / 10 * (|A| * p) + E * (|A| * p) + 28 / 100 * (C * p) + 101 / 100 * (T' * T * p)) by ring]
  rw [show |A| * (E / 2 ^ 53 * ((1 + 1 / 2 ^ 45) * p)) = (1 + 1 / 2 ^ 45) / 2 ^ 53 * (E * (|A| * p)) by ring] at a2
  rw [show 1 / 2 ^ 53 * (182 / 10 * |A| + 27 / 100 * C) * ((1 + 1 / 2 ^ 45) * p) = (1 + 1 / 2 ^ 45) / 2 ^ 53 * (182 / 10 * (|A| * p) + 27 / 100 * (C * p)) by ring] at a1
  rw [show (|A| + 1 / 2 ^ 53 * (182 / 10 * |A| + 27 / 100 * C)) * ((1 + 1 / 2 ^ 45) * p) =
    (1 + 1 / 2 ^ 45) * (|A| * p + 1 / 2 ^ 53 * (182 / 10 * (|A| * p) + 27 / 100 * (C * p))) by ring] at a3
  rw [show 112 / 10 / 2 ^ 53 * B * p * T = 112 / 10 / 2 ^ 53 * (B * T * p) by ring] at k4
  rw [add_mul, show B * p * T = B * T * p by ring] at k5
  rw [add_mul, show T' * p * T = T' * T * p by ring] at k2
  rw [add_mul, add_mul, mul_assoc] at k3
  rw [add_mul, add_mul, add_mul, mul_assoc, mul_assoc (1 / 2 ^ 53 + 1 / 2 ^ 106)] at k1
  clear hp hAh hBh hm hr e b1 b2 c1 c3 c4 q1 hAT hC BT1 hE
  generalize |r - T' * p| * T = R at *
  generalize |r - (Bh * p + m)| * T = R1 at *
  generalize |Bh * p + m - T' * p| * T = R2 at *
  generalize |Bh * p + m| * T = R3 at *
  generalize |Bh * p| * T = R4 at *
  generalize |Bh * p - B * p| * T = R5 at *
  generalize |m - A * q| * T = R6 at *
  generalize |A * (T * q) - A * p| = R7 at *
  generalize |Ah * q| * T = R8 at *
  generalize |Ah * q - A * q| * T = R9 at *
  generalize E * (|A| * p) = X1 at *
  generalize |A| * p = X2 at *
  generalize C * p = X3 at *
  generalize η * T = X6 at *
  rw [show 2 * (T' * T) * p = 2 * (T' * T * p) by ring] at P1 P2
  rw [show 3 * (T' * T) * p = 3 * (T' * T * p) by ring] at P3
  generalize B * T * p = X4 at *
  generalize T' * T * p = X5 at *
  norm_num at k1 k2 k3 k4 k5 a1 a2 a3 c2 hη' ⊢
  linarith only [k1, k2, k3, k4, k5, a1, a2, a3, c2, hη', P1, P2, P3, P4, P5, P6, P7, P8, P9]

/-- `T_(26-i)·σ`. -/
noncomputable def f2U (a b x σ : ℝ) (i : ℕ) : ℝ := σ * f2T a b x i

/-- After `i` steps. -/
structure F2St (a b x s σ E : ℝ) (i : ℕ) (S : F2V) : Prop where
  fp : Fin64 S.p
  fq : Fin64 S.q
  fi : Fin64 S.iv
  ei : Re (201 / 100) 0 (val S.iv) (((a + (2 * (26 - i) - 1 : ℕ)) * s)⁻¹)
  q0 : 1 / 2 ^ (6 * i) ≤ val S.q
  q1 : val S.q ≤ 2 ^ (10 * i)
  p0 : 1 / 2 ^ (6 * (i + 1)) ≤ val S.p
  p1 : val S.p ≤ 2 ^ (10 * (i + 1))
  hp : |val S.p - f2U a b x σ i * val S.q| ≤ E / 2 ^ 53 * (f2U a b x σ i * val S.q)

/-- `β·σ` is not large. -/
theorem F2D.hi (h : F2D c a b x w s σ) {n : ℕ} (hn : n ≤ 26) : σ * bt a b x n ≤ 160 := by
  have L0 := h.H.L0
  obtain ⟨sp, σp⟩ := h.sp
  have a8 := h.H.a8
  have x0 := h.H.x0
  have x1 := h.H.x1
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n26 : (n : ℝ) ≤ 26 := by exact_mod_cast hn
  have bx : b * x ≤ a := by unfold f2L at L0; have := mul_pos (show 0 < a by linarith) x0; linarith
  have r1 : n * (b - n) * x / (a + 2 * n - 1) ≤ 26 := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e]; simp
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast e
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_nonneg (mul_nonneg n0 n0) x0.le
    have h2 := mul_le_mul_of_nonneg_left bx n0
    have h3 := mul_le_mul_of_nonneg_right n26 (show 0 ≤ a by linarith)
    linarith
  have G1 : (a + n) / (a + 2 * n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have y : n * (2 - x) ≤ 52 := (mul_le_mul n26 (show 2 - x ≤ 2 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have y0 : 0 ≤ n * (2 - x) := mul_nonneg n0 (by linarith)
  have t : bt a b x n ≤ f2L a b x + 105 := by
    have := mul_le_of_le_one_left (show 0 ≤ f2L a b x + 1 + n * (2 - x) by linarith) G1
    unfold bt; unfold f2L at *; linarith
  have t2 := mul_le_mul_of_nonneg_left t σp.le
  have := h.sU
  have := h.s1
  linarith

/-- What a step needs of the coefficients. -/
theorem f2sz (h : F2D c a b x w s σ) {i : ℕ} (hi : i ≤ 21) :
    0 < f2U a b x σ i ∧ 1 / 32 ≤ f2U a b x σ (i + 1) ∧ f2U a b x σ (i + 1) ≤ 512 ∧
      f2U a b x σ (i + 1) * f2U a b x σ i = σ * bt a b x (25 - i : ℕ) * f2U a b x σ i + σ ^ 2 * al a b x (26 - i : ℕ) ∧
      |σ ^ 2 * al a b x (26 - i : ℕ)| ≤ 2 * (f2U a b x σ (i + 1) * f2U a b x σ i) ∧
      (0 ≤ σ ^ 2 * al a b x (26 - i : ℕ) ∧ σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ)) ≤ 4 / 3 * (f2U a b x σ (i + 1) * f2U a b x σ i) ∧
          (19 ≤ i → σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ)) ≤ f2U a b x σ (i + 1) * f2U a b x σ i) ∨
        i ≤ 18 ∧ σ ^ 2 * al a b x (26 - i : ℕ) ≤ 0 ∧ |σ ^ 2 * al a b x (26 - i : ℕ)| ≤ 316 / 1000 * (f2U a b x σ (i + 1) * f2U a b x σ i) ∧
          σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ)) ≤ 44 / 25 * (f2U a b x σ (i + 1) * f2U a b x σ i)) := by
  obtain ⟨sp, σp⟩ := h.sp
  have b8 := h.H.b8
  have B0 := f2bt_pos h.H (26 - i)
  have B1 := f2bt_pos h.H (25 - i)
  have t0 := f2T_pos h.H (i := i) (by omega)
  have t1 := f2T_pos h.H (i := i + 1) (by omega)
  have T := f2T_ge h.H i (by omega)
  have T1 := f2T_ge h.H (i + 1) (by omega)
  have M := f2T_mul h.H (i := i) (by omega)
  have e1 : 26 - i - 1 = 25 - i := by omega
  have e2 : 26 - (i + 1) = 25 - i := by omega
  have c' : ((26 - i : ℕ) : ℝ) = 26 - i := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [e2] at T1
  have σ2 : 0 < σ ^ 2 := pow_pos σp 2
  have lo := h.lo (25 - i)
  have hi' := h.hi (n := 25 - i) (by omega)
  have eA : |σ ^ 2 * al a b x (26 - i : ℕ)| = σ ^ 2 * |al a b x (26 - i : ℕ)| := by rw [abs_mul, abs_of_pos σ2]
  have eT : f2U a b x σ (i + 1) * f2U a b x σ i = σ ^ 2 * (f2T a b x (i + 1) * f2T a b x i) := by unfold f2U; ring
  have eB : σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ)) = σ ^ 2 * (bt a b x (25 - i : ℕ) * bt a b x (26 - i : ℕ)) := by ring
  have m0 := mul_le_mul_of_nonneg_left T.1 B1.le
  have bb := mul_pos B1 B0
  have l1 : 1 / 32 ≤ f2U a b x σ (i + 1) := by have := mul_le_mul_of_nonneg_left T1.1 σp.le; unfold f2U; linarith
  -- both cases
  have K : |al a b x (26 - i : ℕ)| ≤ 2 / 3 * (f2T a b x (i + 1) * f2T a b x i) ∧
      (0 ≤ al a b x (26 - i : ℕ) ∧ bt a b x (25 - i : ℕ) * bt a b x (26 - i : ℕ) ≤ 4 / 3 * (f2T a b x (i + 1) * f2T a b x i) ∧
          (19 ≤ i → bt a b x (25 - i : ℕ) * bt a b x (26 - i : ℕ) ≤ f2T a b x (i + 1) * f2T a b x i) ∨
        i ≤ 18 ∧ al a b x (26 - i : ℕ) ≤ 0 ∧ |al a b x (26 - i : ℕ)| ≤ 316 / 1000 * (f2T a b x (i + 1) * f2T a b x i) ∧
          bt a b x (25 - i : ℕ) * bt a b x (26 - i : ℕ) ≤ 44 / 25 * (f2T a b x (i + 1) * f2T a b x i)) := by
    rcases le_or_gt ((26 - i : ℕ) : ℝ) b with hb | hb
    · obtain ⟨g0, g⟩ := f2r_le h.H (n := 26 - i) (by omega) (by omega) hb
      have b0 := mul_pos B1 t0
      by_cases i20 : i ≤ 20
      · have k := f2k_le h.H i20
        have q : (if i ≤ 18 then (9 : ℝ) / 17 else if i = 19 then 35 / 74 else 12 / 23) ≤ 2 / 3 := by split_ifs <;> norm_num
        refine ⟨k.trans (mul_le_mul_of_nonneg_right q (mul_pos t1 t0).le), Or.inl ⟨g0, by rw [M]; linarith, fun i19 => ?_⟩⟩
        have : (19 : ℝ) ≤ i := by exact_mod_cast i19
        have := mul_le_mul_of_nonneg_left (T.2 (by linarith)) B1.le
        rw [M]; linarith
      · have i21 : i = 21 := by omega
        have i21' : (i : ℝ) = 21 := by exact_mod_cast i21
        have := mul_le_mul_of_nonneg_left (T.2 (by linarith)) B1.le
        rw [e1, show f2R (26 - i) = 15 / 11 by rw [i21]; unfold f2R; norm_num] at g
        rw [abs_of_nonneg g0, M]
        exact ⟨by linarith, Or.inl ⟨g0, by linarith, fun _ => by linarith⟩⟩
    · obtain ⟨a0, a1⟩ := f2r_neg h.H (n := 26 - i) (by omega) hb
      rw [e1] at a1
      have i18 : i ≤ 18 := by
        by_contra q
        have : (19 : ℝ) ≤ i := by exact_mod_cast (show 19 ≤ i by omega)
        linarith
      rw [abs_of_nonpos a0, M]
      exact ⟨by linarith, Or.inr ⟨i18, a0, by linarith, by linarith⟩⟩
  obtain ⟨k0, k⟩ := K
  have k0' := mul_le_mul_of_nonneg_left k0 σ2.le
  have P := mul_pos σ2 (mul_pos t1 t0)
  refine ⟨mul_pos σp t0, l1, ?_, by unfold f2U; linear_combination σ ^ 2 * M, by rw [eA, eT]; linarith, ?_⟩
  · -- `T' ≤ 3 β`
    have := (abs_le.1 k0).2
    have : f2T a b x (i + 1) * f2T a b x i ≤ 3 * bt a b x (25 - i : ℕ) * f2T a b x i := by linarith
    have := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right this t0) σp.le
    unfold f2U; linarith
  · rw [eA, eT, eB]
    rcases k with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩
    · refine Or.inl ⟨mul_nonneg σ2.le k1, ?_, fun i19 => mul_le_mul_of_nonneg_left (k3 i19) σ2.le⟩
      have := mul_le_mul_of_nonneg_left k2 σ2.le; linarith
    · refine Or.inr ⟨k1, mul_nonpos_of_nonneg_of_nonpos σ2.le k2, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left k3 σ2.le; linarith
      · have := mul_le_mul_of_nonneg_left k4 σ2.le; linarith

theorem f2U_sz (h : F2D c a b x w s σ) {i : ℕ} (hi : i ≤ 22) : 1 / 32 ≤ f2U a b x σ i ∧ f2U a b x σ i ≤ 512 := by
  rcases Nat.eq_zero_or_pos i with e | e
  · subst e
    have := h.lo 26
    have := h.hi (n := 26) le_rfl
    unfold f2U f2T
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨-, h1, h2, -⟩ := f2sz h (i := j) (by omega)
    exact ⟨h1, h2⟩

/-- **One step.** -/
theorem f2S_spec (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {S : F2V} {i : ℕ} (hi : i ≤ 21) (fk : Fin64 k) (vk : val k = (26 - i : ℕ)) {E : ℝ}
    (E0 : 0 ≤ E) (hE : E ≤ 100) (hS : F2St a b x s σ E i S) :
    Fin64 (f2S β c k S).p ∧ (f2S β c k S).q = S.p ∧ Fin64 (f2S β c k S).iv ∧
      Re (201 / 100) 0 (val (f2S β c k S).iv) (((a + (2 * (26 - (i + 1)) - 1 : ℕ)) * s)⁻¹) ∧
      |val (f2S β c k S).p - f2U a b x σ (i + 1) * val S.p| * f2U a b x σ i ≤ 1 / 2 ^ 53 * val S.p *
        (123 / 10 * (σ * bt a b x (25 - i : ℕ) * f2U a b x σ i) + (193 / 10 + E) * |σ ^ 2 * al a b x (26 - i : ℕ)| +
          28 / 100 * (σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ))) + 101 / 100 * (f2U a b x σ (i + 1) * f2U a b x σ i)) := by
  obtain ⟨sp, σp⟩ := h.sp
  obtain ⟨N, hN⟩ : ∃ N, 25 - i = N := ⟨_, rfl⟩
  have eN : 26 - i = N + 1 := by omega
  have e1 : 2 * (26 - i) - 1 = 2 * N + 1 := by omega
  have e2 : 2 * (26 - (i + 1)) - 1 = 2 * N - 1 := by omega
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := f2sz h hi
  have ei := hS.ei
  rw [e1] at ei
  rw [eN] at vk
  rw [e2]
  simp only [hN, eN] at u3 u4 u5 ⊢
  have h1 : 1 ≤ N := by omega
  obtain ⟨-, fj, vj⟩ := f2ints (by omega) h1 fk vk
  obtain ⟨fv, ev⟩ := h.inva β fj vj (by omega)
  obtain ⟨fB, eB⟩ := f2B_re β h h1 (by omega) fk vk hS.fi ei fv ev
  obtain ⟨fA, eA⟩ := f2A_re β h h1 (by omega) fk vk hS.fi ei
  obtain ⟨t0, t1⟩ := f2U_sz h (i := i) (by omega)
  have hC : σ * bt a b x N * (σ * bt a b x (N + 1 : ℕ)) ≤ 2 * (f2U a b x σ (i + 1) * f2U a b x σ i) := by
    have := mul_pos (show 0 < f2U a b x σ (i + 1) by linarith) u0
    rcases u5 with ⟨-, q, -⟩ | ⟨-, -, -, q⟩ <;> linarith
  have B0 : 0 < σ * bt a b x N := mul_pos σp (f2bt_pos h.H N)
  have B1 : 0 < σ * bt a b x (N + 1 : ℕ) := mul_pos σp (f2bt_pos h.H (N + 1))
  have Bu := h.hi (n := N) (by omega)
  have p0 : 0 < val S.p := lt_of_lt_of_le (by positivity) hS.p0
  have q0 : 0 < val S.q := lt_of_lt_of_le (by positivity) hS.q0
  have p1 : val S.p ≤ 2 ^ 220 := hS.p1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have q1 : val S.q ≤ 2 ^ 220 := hS.q1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have p2 : 1 / 2 ^ 132 ≤ val S.p := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))) hS.p0
  have TT : f2U a b x σ (i + 1) * f2U a b x σ i ≤ 512 * 512 := mul_le_mul u2 t1 u0.le (by norm_num)
  have TT0 : 1 / 32 * (1 / 32) ≤ f2U a b x σ (i + 1) * f2U a b x σ i := mul_le_mul u1 t0 (by norm_num) (by linarith)
  obtain ⟨Ah, hAh⟩ : ∃ y, y = val (f2A β c k S.iv) := ⟨_, rfl⟩
  obtain ⟨Bh, hBh⟩ : ∃ y, y = val (f2B β c k S.iv (dK 1 / pFm β (dK 2 * (k - dK 1) - dK 1) c.e c.as)) := ⟨_, rfl⟩
  rw [← hAh] at eA
  have eB' : |Bh - σ * bt a b x N| ≤ 112 / 10 / 2 ^ 53 * (σ * bt a b x N) := by
    have : |_ - _| ≤ 112 / 10 / 2 ^ 53 * |σ * bt a b x N| + 0 := eB
    rwa [add_zero, abs_of_pos B0, ← hBh] at this
  have A1 : |Ah| ≤ 2 ^ 21 := by
    have := abs_add_le (Ah - σ ^ 2 * al a b x (N + 1 : ℕ)) (σ ^ 2 * al a b x (N + 1 : ℕ))
    rw [sub_add_cancel] at this
    clear hAh
    generalize |Ah - σ ^ 2 * al a b x (N + 1 : ℕ)| = D at *
    generalize |σ ^ 2 * al a b x (N + 1 : ℕ)| = A at *
    generalize σ * bt a b x N * (σ * bt a b x (N + 1 : ℕ)) = C at *
    norm_num at eA ⊢; linarith
  have Bh1 : |Bh| ≤ 2 ^ 21 := by
    have := abs_add_le (Bh - σ * bt a b x N) (σ * bt a b x N)
    rw [sub_add_cancel, abs_of_pos B0] at this
    norm_num at eB' ⊢; linarith
  have m1 : |Ah * val S.q| ≤ 2 ^ 241 := by rw [abs_mul, abs_of_pos q0]; exact (mul_le_mul A1 q1 q0.le (by norm_num)).trans (by norm_num)
  have m2 : |Bh * val S.p| ≤ 2 ^ 241 := by rw [abs_mul, abs_of_pos p0]; exact (mul_le_mul Bh1 p1 p0.le (by norm_num)).trans (by norm_num)
  obtain ⟨fm, vm, -⟩ := op_mul fA hS.fq (by rw [← hAh]; exact m1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have em := u_eta (val (f2A β c k S.iv) * val S.q)
  rw [← vm, ← hAh] at em
  have m3 : |val (f2A β c k S.iv * S.q)| ≤ 2 ^ 243 := by
    have := abs_add_le (val (f2A β c k S.iv * S.q) - Ah * val S.q) (Ah * val S.q)
    rw [sub_add_cancel] at this
    have q : (2 : ℝ) ^ 243 = 4 * 2 ^ 241 := by norm_num
    have q' : (1 : ℝ) ≤ 2 ^ 241 := one_le_pow₀ (by norm_num)
    rw [q]
    generalize |Ah * val S.q| = Z at *
    generalize (2 : ℝ) ^ 241 = Q at *
    norm_num at em; linarith
  obtain ⟨fr, er⟩ := pFm_any β fB hS.fp fm (by rw [← hBh]; exact m2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (m3.trans (pow_le_pow_right₀ (by norm_num)
      (by norm_num)))
  rw [← hBh] at er
  refine ⟨fr, rfl, fv, ev, ?_⟩
  refine step_real u0 (by linarith) B0 (mul_pos B0 B1).le u3 E0 hE p0 q0 hS.hp eA u4 hC eB' (η := 1 / 2 ^ 1073) ?_ (em.trans (add_le_add_right (by norm_num) _)) er
  have r1 : 1 / 32 * (1 / 32) * (1 / 2 ^ 132) ≤ f2U a b x σ (i + 1) * f2U a b x σ i * val S.p := mul_le_mul TT0 p2 (by positivity) (by linarith)
  have r2 : 1 / 2 ^ 1073 * f2U a b x σ i ≤ 1 / 2 ^ 1073 * 512 := mul_le_mul_of_nonneg_left t1 (by positivity)
  have r3 := mul_le_mul_of_nonneg_left r1 (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
  exact (r2.trans (by norm_num)).trans r3

end Mathri.Special.BetaincReg.F64
