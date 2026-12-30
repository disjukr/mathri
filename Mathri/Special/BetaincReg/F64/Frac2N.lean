/-
The 22 steps in doubles from `β_26` to `T_4` (`f2L_ok`), for two parameters of at least 8, and what is left of an error of `T_4` after four exact steps
(`f2_moeb`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2I
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {a b x w s σ : ℝ}

/-- `j` steps from the state after `i`. -/
private theorem run (β : Bool) (h : F2D c a b x w s σ) {S : F2V} {i : ℕ} (hS : F2St a b x s σ (f2E i) i S) :
    ∀ j, i + j ≤ 21 → F2St a b x s σ (f2E (i + j)) (i + j) ((List.range j).foldl (fun S l => f2S β c (dK (26 - i - l)) S) S)
  | 0, _ => hS
  | j + 1, hj => by
    have H := run β h hS j (by omega)
    obtain ⟨fk, vk⟩ := dK_ok (k := 26 - i - j) (by omega)
    rw [List.range_succ, List.foldl_append]
    exact f2S_ok β h (i := i + j) (by omega) fk (by rw [vk]; congr 1; omega) H

/-- The inverse at the start of a run. -/
private theorem reiv (β : Bool) (h : F2D c a b x w s σ) {S : F2V} {i : ℕ} {E : ℝ} (hi : i ≤ 21) (hS : F2St a b x s σ E i S) :
    F2St a b x s σ E i ⟨S.p, S.q, dK 1 / pFm β (dK (2 * (26 - i) - 1)) c.e c.as⟩ := by
  obtain ⟨fk, vk⟩ := dK_ok (k := 2 * (26 - i) - 1) (by omega)
  obtain ⟨f, e⟩ := h.inva β fk vk (by omega)
  exact ⟨hS.fp, hS.fq, f, e, hS.q0, hS.q1, hS.p0, hS.p1, hS.hp⟩

/-- The start: `β_26·σ` and 1. -/
def f2D0 (β : Bool) (c : F2C) : Binary64 := f2B β c (dK 27) (dK 1 / pFm β (dK 53) c.e c.as) (dK 1 / pFm β (dK 51) c.e c.as)

/-- All the steps in doubles. -/
def f2DL (β : Bool) (c : F2C) : Binary64 × Binary64 :=
  let S := f2D11 β c 26 (f2D0 β c) (dK 1)
  f2D11 β c 15 S.1 S.2

private theorem start (β : Bool) (h : F2D c a b x w s σ) : F2St a b x s σ (f2E 0) 0 ⟨f2D0 β c, dK 1, dK 1 / pFm β (dK 51) c.e c.as⟩ := by
  obtain ⟨f27, v27⟩ := dK_ok (k := 27) (by norm_num)
  obtain ⟨f53, v53⟩ := dK_ok (k := 53) (by norm_num)
  obtain ⟨f51, v51⟩ := dK_ok (k := 51) (by norm_num)
  obtain ⟨fo, vo⟩ := dK1
  obtain ⟨g1, e1⟩ := h.inva β f53 v53 (by norm_num)
  obtain ⟨g2, e2⟩ := h.inva β f51 v51 (by norm_num)
  obtain ⟨g, e⟩ := f2B_re β h (N := 26) (by norm_num) (by norm_num) f27 v27 g1 e1 g2 e2
  have lo := h.lo 26
  have hi := h.hi (n := 26) le_rfl
  have B0 : 0 < σ * bt a b x (26 : ℕ) := lt_of_lt_of_le (by norm_num) lo
  have e' : |val (f2D0 β c) - σ * bt a b x (26 : ℕ)| ≤ 112 / 10 / 2 ^ 53 * |σ * bt a b x (26 : ℕ)| + 0 := e
  rw [add_zero, abs_of_pos B0] at e'
  obtain ⟨l1, l2⟩ := abs_le.1 e'
  refine ⟨g, fo, g2, e2, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [vo]; norm_num
  · rw [vo]; norm_num
  · generalize σ * bt a b x (26 : ℕ) = B at *
    norm_num at l1 ⊢; linarith
  · generalize σ * bt a b x (26 : ℕ) = B at *
    norm_num at l2 ⊢; linarith
  · rw [vo, mul_one]
    unfold f2U f2T f2E
    refine e'.trans (mul_le_mul_of_nonneg_right ?_ B0.le)
    norm_num

/-- **`T_4` in doubles.** -/
theorem f2L_ok (β : Bool) (h : F2D c a b x w s σ) :
    Fin64 (f2DL β c).1 ∧ Fin64 (f2DL β c).2 ∧ 1 / 2 ^ 140 ≤ val (f2DL β c).1 ∧ val (f2DL β c).1 ≤ 2 ^ 240 ∧ 1 / 2 ^ 140 ≤ val (f2DL β c).2 ∧ val (f2DL β c).2 ≤ 2 ^ 240 ∧
      |val (f2DL β c).1 - f2U a b x σ 22 * val (f2DL β c).2| * (f2U a b x σ 22 * f2U a b x σ 21) ≤
        1 / 2 ^ 53 * (136 / 10 * (f2U a b x σ 22 * f2U a b x σ 21) + 43 * (σ ^ 2 * al a b x (5 : ℕ))) * (f2U a b x σ 22 * val (f2DL β c).2) := by
  have H1 := run β h (start β h) 11 (by norm_num)
  have H2 := run β h (reiv β h (i := 11) (by norm_num) H1) 10 (by norm_num)
  obtain ⟨f5, v5⟩ := dK_ok (k := 5) (by norm_num)
  obtain ⟨g1, g2, -, -, g3⟩ := f2S_spec β h (i := 21) le_rfl f5 v5 (E := f2E 21) (by unfold f2E; norm_num) (by unfold f2E; norm_num) H2
  have e : f2DL β c = ((f2S β c (dK 5) ((List.range 10).foldl (fun S l => f2S β c (dK (26 - 11 - l)) S)
      ⟨((List.range 11).foldl (fun S l => f2S β c (dK (26 - 0 - l)) S) ⟨f2D0 β c, dK 1, dK 1 / pFm β (dK 51) c.e c.as⟩).p,
        ((List.range 11).foldl (fun S l => f2S β c (dK (26 - 0 - l)) S) ⟨f2D0 β c, dK 1, dK 1 / pFm β (dK 51) c.e c.as⟩).q,
        dK 1 / pFm β (dK (2 * (26 - 11) - 1)) c.e c.as⟩)).p,
      (f2S β c (dK 5) ((List.range 10).foldl (fun S l => f2S β c (dK (26 - 11 - l)) S)
      ⟨((List.range 11).foldl (fun S l => f2S β c (dK (26 - 0 - l)) S) ⟨f2D0 β c, dK 1, dK 1 / pFm β (dK 51) c.e c.as⟩).p,
        ((List.range 11).foldl (fun S l => f2S β c (dK (26 - 0 - l)) S) ⟨f2D0 β c, dK 1, dK 1 / pFm β (dK 51) c.e c.as⟩).q,
        dK 1 / pFm β (dK (2 * (26 - 11) - 1)) c.e c.as⟩)).q) := rfl
  rw [e]
  clear e
  generalize (List.range 10).foldl (fun S l => f2S β c (dK (26 - 11 - l)) S) _ = S at *
  obtain ⟨u0, u1, u2, u3, -, u5⟩ := f2sz h (i := 21) le_rfl
  have p0 : 0 < val S.p := lt_of_lt_of_le (by positivity) H2.p0
  have p1 := H2.p0
  have p2 := H2.p1
  dsimp only
  rw [g2]
  have TT : 0 < f2U a b x σ 22 * f2U a b x σ 21 := mul_pos (by linarith) u0
  have key : |val (f2S β c (dK 5) S).p - f2U a b x σ 22 * val S.p| * f2U a b x σ 21 ≤
      1 / 2 ^ 53 * val S.p * (136 / 10 * (f2U a b x σ 22 * f2U a b x σ 21) + 43 * (σ ^ 2 * al a b x (5 : ℕ))) := by
    refine g3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases u5 with ⟨A0, -, c2⟩ | ⟨i18, -⟩
    · have c2 := c2 (by norm_num)
      rw [abs_of_nonneg A0]
      have E1 : f2E 21 = 36 := by unfold f2E; norm_num
      rw [E1]
      norm_num at u3 c2 A0 TT ⊢
      linarith
    · norm_num at i18
  have A5 : σ ^ 2 * al a b x (5 : ℕ) ≤ 2 * (f2U a b x σ 22 * f2U a b x σ 21) := by
    obtain ⟨-, -, -, -, q, -⟩ := f2sz h (i := 21) le_rfl
    exact (le_abs_self _).trans q
  have U22 : 0 < f2U a b x σ 22 := by linarith
  have d : |val (f2S β c (dK 5) S).p - f2U a b x σ 22 * val S.p| ≤ 1 / 2 * (f2U a b x σ 22 * val S.p) := by
    refine le_of_mul_le_mul_right (key.trans ?_) u0
    have m := mul_le_mul_of_nonneg_left A5 p0.le
    have m0 := mul_pos p0 TT
    generalize σ ^ 2 * al a b x (5 : ℕ) = A at *
    generalize f2U a b x σ 22 = U at *
    generalize f2U a b x σ 21 = V at *
    norm_num at m ⊢; linarith
  obtain ⟨d1, d2⟩ := abs_le.1 d
  have m1 := mul_le_mul_of_nonneg_right u1 p0.le
  have m2 := mul_le_mul_of_nonneg_right u2 p0.le
  norm_num at p1 p2 m1 m2
  refine ⟨g1, H2.fp, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · have := mul_le_mul_of_nonneg_left key U22.le
    linarith

/-- **Four exact steps** from `p/q` near `T4`: the error of the end. -/
theorem f2_moeb {T0 T1 T2 T3 T4 B0 B1 B2 B3 A1 A2 A3 A4 p q ε V R3 R2 R1 : ℝ} (t0 : 0 < T0) (t1 : 0 < T1) (t2 : 0 < T2) (t3 : 0 < T3) (t4 : 0 < T4)
    (b1 : 0 < B1) (b2 : 0 < B2) (b3 : 0 < B3) (a1 : 0 < A1) (a2 : 0 < A2) (a3 : 0 < A3) (a4 : 0 < A4)
    (e3 : T3 * T4 = B3 * T4 + A4) (e2 : T2 * T3 = B2 * T3 + A3) (e1 : T1 * T2 = B1 * T2 + A2) (e0 : T0 * T1 = B0 * T1 + A1) (q0 : 0 < q)
    (hd : |p - T4 * q| ≤ ε * (T4 * q)) (ε1 : ε ≤ 1 / 2 ^ 40) (hV : A1 * A2 * A3 * A4 * ε ≤ V * (T0 * T1 * (T1 * T2) * (T2 * T3) * (T3 * T4)))
    (r3 : R3 = B3 * p + A4 * q) (r2 : R2 = B2 * R3 + A3 * p) (r1 : R1 = B1 * R2 + A2 * R3) (V0 : 0 ≤ V) :
    (1 - 1 / 2 ^ 40) * (T1 * T2 * T3 * T4 * q) ≤ R1 ∧ R1 ≤ (1 + 1 / 2 ^ 40) * (T1 * T2 * T3 * T4 * q) ∧
      |B0 * R1 + A1 * R2 - T0 * R1| ≤ (1 + 1 / 2 ^ 30) * V * (T0 * R1) := by
  obtain ⟨d, hD⟩ : ∃ d, d = p - T4 * q := ⟨_, rfl⟩
  have hp : p = T4 * q + d := by rw [hD]; ring
  rw [← hD] at hd
  have x3 : R3 = T3 * T4 * q + B3 * d := by rw [r3, hp, e3]; ring
  have x2 : R2 = T2 * T3 * T4 * q + (B2 * B3 + A3) * d := by rw [r2, x3, hp, e2]; ring
  have x1 : R1 = T1 * T2 * T3 * T4 * q + (B1 * (B2 * B3 + A3) + A2 * B3) * d := by rw [r1, x2, x3, e1]; ring
  have c3 : B3 ≤ T3 := by
    have : B3 * T4 ≤ T3 * T4 := by rw [e3]; linarith
    exact le_of_mul_le_mul_right this t4
  have c2 : B2 * B3 + A3 ≤ T2 * T3 := by rw [e2]; have := mul_le_mul_of_nonneg_left c3 b2.le; linarith
  have c1 : B1 * (B2 * B3 + A3) + A2 * B3 ≤ T1 * T2 * T3 := by
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left c2 b1.le
    have h2 := mul_le_mul_of_nonneg_left c3 a2.le
    linarith
  have c0 : 0 ≤ B1 * (B2 * B3 + A3) + A2 * B3 := by positivity
  have Tq : 0 < T4 * q := mul_pos t4 q0
  have hd' : |d| ≤ 1 / 2 ^ 40 * (T4 * q) := hd.trans (mul_le_mul_of_nonneg_right ε1 Tq.le)
  have z1 : |(B1 * (B2 * B3 + A3) + A2 * B3) * d| ≤ 1 / 2 ^ 40 * (T1 * T2 * T3 * T4 * q) := by
    rw [abs_mul, abs_of_nonneg c0]
    exact (mul_le_mul c1 hd' (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨y1, y2⟩ := abs_le.1 z1
  have k1 : (1 - 1 / 2 ^ 40) * (T1 * T2 * T3 * T4 * q) ≤ R1 := by rw [x1]; linarith
  refine ⟨k1, by rw [x1]; linarith, ?_⟩
  -- the difference
  have D3 : T4 * (R3 - T3 * p) = -(A4 * d) := by rw [r3, hD]; linear_combination -p * e3
  have D2 : T3 * (R2 - T2 * R3) = -(A3 * (R3 - T3 * p)) := by rw [r2]; linear_combination -R3 * e2
  have D1 : T2 * (R1 - T1 * R2) = -(A2 * (R2 - T2 * R3)) := by rw [r1]; linear_combination -R2 * e1
  have D0 : T1 * (B0 * R1 + A1 * R2 - T0 * R1) = -(A1 * (R1 - T1 * R2)) := by linear_combination -R1 * e0
  have D : T1 * T2 * T3 * T4 * (B0 * R1 + A1 * R2 - T0 * R1) = A1 * A2 * A3 * A4 * d := by
    linear_combination T2 * T3 * T4 * D0 - A1 * T3 * T4 * D1 + A1 * A2 * T4 * D2 - A1 * A2 * A3 * D3
  have P : 0 < T1 * T2 * T3 * T4 := by positivity
  have Z : T1 * T2 * T3 * T4 * |B0 * R1 + A1 * R2 - T0 * R1| ≤ T1 * T2 * T3 * T4 * (V * T0 * (T1 * T2 * T3 * T4 * q)) := by
    rw [← abs_of_pos P, ← abs_mul, abs_of_pos P, D, abs_mul, abs_of_pos (show 0 < A1 * A2 * A3 * A4 by positivity)]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_right hV Tq.le
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have Z' := le_of_mul_le_mul_left Z P
  refine Z'.trans ?_
  have k2 : T1 * T2 * T3 * T4 * q ≤ (1 + 1 / 2 ^ 30) * R1 := by
    have : 0 < T1 * T2 * T3 * T4 * q := by positivity
    norm_num at k1 ⊢; linarith
  exact (mul_le_mul_of_nonneg_left k2 (mul_nonneg V0 t0.le)).trans (le_of_eq (by ring))

end Mathri.Special.BetaincReg.F64
