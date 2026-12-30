/-
The operations of fraction 1 in doubles, with their errors (`Re`), and what the coefficients of a step are made of (`F1In`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1R
public import Mathri.Special.BetaincReg.F64.LowD
public import Mathri.Special.BetaincReg.F64.SerD
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {A B V : ℝ} {a al W : Binary64}

/-- A small integer. -/
theorem int_op {x y : Binary64} {m j : ℤ} (fx : Fin64 x) (fy : Fin64 y) (vx : val x = m) (vy : val y = j) (hm : |m| ≤ 100) (hj : |j| ≤ 100) :
    (Fin64 (x - y) ∧ val (x - y) = (m - j : ℤ)) ∧ (Fin64 (x * y) ∧ val (x * y) = (m * j : ℤ)) := by
  have b1 : |m - j| ≤ 200 := (abs_sub m j).trans (by linarith)
  have b2 : |m * j| ≤ 10000 := by rw [abs_mul]; exact (mul_le_mul hm hj (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have c1 : |(m : ℝ) - j| ≤ 200 := by exact_mod_cast b1
  have c2 : |(m : ℝ) * j| ≤ 10000 := by exact_mod_cast b2
  obtain ⟨f1, v1⟩ := sub_ok fx fy (by rw [vx, vy]; exact c1.trans (by norm_num))
  obtain ⟨f2, v2⟩ := mul_ok fx fy (by rw [vx, vy]; exact c2.trans (by norm_num))
  rw [vx, vy, ← Int.cast_sub] at v1
  rw [vx, vy, ← Int.cast_mul] at v2
  exact ⟨⟨f1, by rw [v1]; exact roundAt_of_onGrid (onGrid_int _ (b1.trans_lt (by norm_num)))⟩, f2,
      by rw [v2]; exact roundAt_of_onGrid (onGrid_int _ (b2.trans_lt (by norm_num)))⟩

theorem Re.ex (x : ℝ) : Re 0 0 x x := by unfold Re; rw [sub_self, abs_zero]; positivity

/-- A product and a sum with a rounding, of positive numbers. -/
theorem f1mul {x y : Binary64} {X Y k j s : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : Re k s (val x) X) (hy : Re j 0 (val y) Y) (k0 : 0 ≤ k) (hk : k ≤ 13)
    (j0 : 0 ≤ j) (hj : j ≤ 13) (hkj : k + j ≤ 15) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2 ^ 400) (hY : |Y| ≤ 2 ^ 100) (hXY : |X * Y| ≤ 2 ^ 400) :
    Fin64 (x * y) ∧ Re (k + j + 1 + 1 / 2 ^ 40) (4 * s * |Y| + 1 / 2 ^ 1075) (val (x * y)) (X * Y) := by
  have m := Re.mul hx hy k0 (by linarith) j0 (by linarith) s0
  have sy : 2 * s * |Y| ≤ 1 := by
    have := mul_le_mul s1 hY (abs_nonneg _) (by positivity)
    refine le_trans ?_ (show 2 * ((1 : ℝ) / 2 ^ 400 * 2 ^ 100) ≤ 1 by norm_num)
    linarith
  obtain ⟨f, v, -⟩ := op_mul fx fy (Re.fin m (by norm_num; linarith) hXY sy (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have er := u_eta (val x * val y)
  rw [← v] at er
  exact ⟨f, (Re.rnd m er (by norm_num; linarith) (by positivity)).mono (by norm_num; linarith) (by linarith)⟩

theorem Re.radd {x y : Binary64} {X Y k s t : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : Re k s (val x) X) (hy : Re k t (val y) Y)
    (hk : k ≤ 16) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hXY : X + Y ≤ 2 ^ 400) :
    Fin64 (x + y) ∧ Re (k + 1 + 1 / 2 ^ 40) (2 * (s + t) + 1 / 2 ^ 1075) (val (x + y)) (X + Y) := by
  have m := Re.add hx hy X0 Y0
  obtain ⟨f, v, -⟩ := op_add fx fy (Re.fin m (by linarith) (by rw [abs_of_nonneg (add_nonneg X0 Y0)]; exact hXY) (by linarith) (pow_le_pow_right₀ (by norm_num)
      (by norm_num)))
  have er := u_eta (val x + val y)
  rw [← v] at er
  exact ⟨f, (Re.rnd m er (by linarith) (by positivity)).mono (by norm_num) le_rfl⟩

/-- A tiny absolute error against a number that is at least 1. -/
theorem f1abs {k s v z : ℝ} (h : Re k s v z) (hz : 1 ≤ z) (hs : s ≤ 1 / 2 ^ 100) : Re (k + 1 / 2 ^ 40) 0 v z := by
  refine le_trans h ?_
  rw [abs_of_pos (by linarith)]
  norm_num at hs ⊢; linarith

/-- `f1mul` with the absolute error in the second factor. -/
theorem f1mulE {x y : Binary64} {X Y k j s : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : Re j 0 (val x) X) (hy : Re k s (val y) Y) (k0 : 0 ≤ k) (hk : k ≤ 13)
    (j0 : 0 ≤ j) (hj : j ≤ 13) (hkj : k + j ≤ 15) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2 ^ 400) (hY : |X| ≤ 2 ^ 100) (hXY : |X * Y| ≤ 2 ^ 400) :
    Fin64 (x * y) ∧ Re (k + j + 1 + 1 / 2 ^ 40) (4 * s * |X| + 1 / 2 ^ 1075) (val (x * y)) (X * Y) := by
  have m := Re.mul hy hx k0 (by linarith) j0 (by linarith) s0
  have sy : 2 * s * |X| ≤ 1 := by
    have := mul_le_mul s1 hY (abs_nonneg _) (by positivity)
    refine le_trans ?_ (show 2 * ((1 : ℝ) / 2 ^ 400 * 2 ^ 100) ≤ 1 by norm_num)
    linarith
  rw [mul_comm (val y), mul_comm Y] at m
  obtain ⟨f, v, -⟩ := op_mul fx fy (Re.fin m (by norm_num; linarith) hXY sy (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have er := u_eta (val x * val y)
  rw [← v] at er
  exact ⟨f, (Re.rnd m er (by norm_num; linarith) (by positivity)).mono (by norm_num; linarith) (by linarith)⟩

/-- What the coefficients are made of. -/
structure F1In (A B V : ℝ) (a al W : Binary64) : Prop where
  A8 : 8 ≤ A
  B0 : 0 < B
  B1 : B ≤ 1
  V0 : 0 ≤ V
  V1 : V ≤ 1
  fa : Fin64 a
  ea : |val a - (1 - B)| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53
  fl : Fin64 al
  el : Re (201 / 100) 0 (val al) (1 / A)
  fW : Fin64 W
  eW : Re (301 / 100) (1 / 2 ^ 900) (val W) V

theorem f1sz {z : ℝ} (h0 : 0 ≤ z) {M : ℝ} (h : z ≤ M) (hM : M ≤ 2 ^ 90) : |z| ≤ 2 ^ 100 ∧ |z| ≤ 2 ^ 400 := by
  rw [abs_of_nonneg h0]
  exact ⟨h.trans (hM.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))), h.trans (hM.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))⟩

/-- `1 + m/A` for a small integer `m`. -/
theorem f1lin (h : F1In A B V a al W) {x : Binary64} {X k : ℝ} (fx : Fin64 x) (hx : Re k 0 (val x) X) (k0 : 0 ≤ k) (hk : k ≤ 6) (X0 : 0 ≤ X) (X1 : X ≤ 50) :
    Fin64 (dK 1 + x * al) ∧ Re (k + 4021 / 1000) 0 (val (dK 1 + x * al)) (1 + X / A) ∧ 1 ≤ 1 + X / A ∧ 1 + X / A ≤ 8 := by
  have A0 : 0 < A := by linarith [h.A8]
  have i0 : 0 ≤ 1 / A := by positivity
  have i1 : 1 / A ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h.A8
  have e : X * (1 / A) = X / A := by ring
  have q0 : 0 ≤ X / A := div_nonneg X0 A0.le
  have q1 : X / A ≤ 50 / 8 := by rw [← e]; exact (mul_le_mul X1 i1 i0 (by norm_num)).trans (by norm_num)
  obtain ⟨f1, r1⟩ := f1mul fx h.fl hx h.el k0 (by linarith) (by norm_num) (by norm_num) (by linarith) le_rfl (by positivity) (f1sz i0 i1 (by norm_num)).1
    (by rw [e]; exact (f1sz q0 q1 (by norm_num)).2)
  rw [e] at r1
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  have ho : Re (k + 302 / 100) 0 (val (dK 1)) 1 := by rw [vo, Nat.cast_one]; exact (Re.ex 1).mono (by linarith) le_rfl
  have r1' := r1.mono (show k + 201 / 100 + 1 + 1 / 2 ^ 40 ≤ k + 302 / 100 by norm_num; linarith) (show 4 * 0 * |1 / A| + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1075 by simp)
  obtain ⟨f2, r2⟩ := Re.radd fo f1 ho r1' (by linarith) le_rfl (by norm_num) (by positivity) (by norm_num) zero_le_one q0
    (by have := (f1sz (z := 1 + X / A) (by linarith) (M := 8) (by linarith) (by norm_num)).2; rwa [abs_of_nonneg (by linarith)] at this)
  have r3 := f1abs r2 (by linarith) (by norm_num)
  exact ⟨f2, r3.mono (by norm_num; linarith) le_rfl, by linarith, by linarith⟩

end Mathri.Special.BetaincReg.F64
