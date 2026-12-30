/-
The last step of fraction 1: what the error of `T_2` leaves in the quotient (`fr1_last`), and sums and products of pairs of moderate size with
absolute errors (`Da.addG`, `Da.mulG`, `Da.mulDG`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1C
public import Mathri.Special.BetaincReg.F64.DWAny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {b : Bool} {p q : Pair} {z : Binary64} {X Y G : ℝ}

private theorem T {a b c d : ℝ} (h1 : |a| ≤ c) (h2 : |b| ≤ d) : |a + b| ≤ c + d := (abs_add_le a b).trans (add_le_add h1 h2)

private theorem P {a b c d : ℝ} (h1 : |a| ≤ c) (h2 : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- A sum. -/
theorem Da.addG (hp : Da G p X) (hq : Da G q Y) (hX : |X| ≤ 32) (hY : |Y| ≤ 32) (G0 : 1 / 2 ^ 88 ≤ G) (G1 : G ≤ 1) : Da (3 * G) (pAd2 p q) (X + Y) := by
  have B : (64 : ℝ) ≤ 2 ^ 899 := by norm_num
  refine (Da.add hp hq (by linarith) (by linarith)).1.mono ?_
  norm_num at G0 ⊢; linarith

/-- What a pair stands for, near `X`. -/
private theorem near (hp : Da G p X) (hX : |X| ≤ 32) (G1 : G ≤ 1) : |val p.1 + val p.2| ≤ 33 := by
  have := T hp.err hX
  rw [sub_add_cancel] at this
  linarith

/-- A product. -/
theorem Da.mulG (hp : Da G p X) (hq : Da G q Y) (hX : |X| ≤ 32) (hY : |Y| ≤ 32) (G0 : 1 / 2 ^ 88 ≤ G) (G1 : G ≤ 1) : Da (70 * G) (pMul b p q) (X * Y) := by
  have n1 := near hp hX G1
  have n2 := near hq hY G1
  have m := pMul_any b hp.self hq.self (M := 33) (by norm_num) (by norm_num) n1 n2
  have t := T (P hp.err n2) (P hX hq.err)
  rw [show (val p.1 + val p.2 - X) * (val q.1 + val q.2) + X * (val q.1 + val q.2 - Y) = (val p.1 + val p.2) * (val q.1 + val q.2) - X * Y by ring] at t
  refine (m.to t).mono ?_
  have := P n1 n2
  norm_num at G0 this ⊢; linarith

/-- A product with a double. -/
theorem Da.mulDG (hp : Da G p X) (fz : Fin64 z) (hX : |X| ≤ 32) (hz : |val z| ≤ 32) (G0 : 1 / 2 ^ 88 ≤ G) (G1 : G ≤ 1) : Da (70 * G) (pMulD b p z) (X * val z) := by
  have n1 := near hp hX G1
  have m := pMulD_any b hp.self fz (M := 33) (by norm_num) (by norm_num) n1 (by linarith)
  have t := P hp.err hz
  rw [sub_mul] at t
  refine (m.to t).mono ?_
  have := P n1 hz
  norm_num at G0 this ⊢; linarith

/-- The quotient of the last step at `s` for `t`. -/
theorem fr1_last {d w v t s e : ℝ} (d1 : 1 ≤ d) (v0 : 0 ≤ v) (v1 : v ≤ 5 / 34) (w0 : 0 ≤ w) (w1 : w ≤ 45 / 272) (t0 : 0 < t) (e0 : 0 ≤ e) (hs : |s - t| ≤ e * t) :
    |s * d + w - (s * d + w + v * s) / (1 + v / (d + w / t))| ≤ 1 / 40 * e := by
  have D1 : 1 ≤ d + w / t := by have := div_nonneg w0 t0.le; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = d + w / t := ⟨_, rfl⟩
  rw [← hD] at D1 ⊢
  have D0 : 0 < D := by linarith
  have Dv : 0 < D + v := by linarith
  have e1 : w * (1 - s / t) = s * d + w - s * D := by rw [hD]; field_simp; ring
  have e2 : s * d + w - (s * d + w + v * s) / (1 + v / D) = v / (D + v) * (w * (1 - s / t)) := by rw [e1]; field_simp; ring
  have a1 : |1 - s / t| ≤ e := by
    rw [show 1 - s / t = -((s - t) / t) by field_simp; ring, abs_neg, abs_div, abs_of_pos t0, div_le_iff₀ t0]
    exact hs
  have a2 : |v / (D + v)| ≤ 5 / 34 := by
    rw [abs_of_nonneg (div_nonneg v0 Dv.le), div_le_iff₀ Dv]
    linarith
  rw [e2]
  refine (P a2 (P (show |w| ≤ 45 / 272 by rw [abs_of_nonneg w0]; exact w1) a1)).trans ?_
  linarith

/-- From `N`, `Q` near the last step and the truncation to the ratio. -/
theorem fr1_join {β K N M n Q u e g : ℝ} (hK : |N - M * K| ≤ e) (hβ : |β - K| ≤ u * β) (hn : |n - N| ≤ g) (hQ : |Q - M| ≤ g) (N1 : 7 / 8 ≤ N)
    (β0 : 0 < β) (β1 : β ≤ 2) (h : e + 4 * g ≤ 1 / 100) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 100) (Q0 : 0 < Q) : |n - β * Q| ≤ u * (β * Q) + (e + 4 * g) ∧ 3 / 4 ≤ β * Q := by
  have t1 := P hβ (le_refl |Q|)
  have t2 := P (show |K| ≤ 3 by
    have := T hβ (le_refl |K - β|)
    have h2 := abs_le.1 hβ
    rw [abs_le]; constructor <;> nlinarith) hQ
  rw [abs_of_pos Q0] at t1
  have t3 := T (T (T hn hK) ((abs_neg _).trans_le t2)) ((abs_neg _).trans_le t1)
  rw [show n - N + (N - M * K) + -(K * (Q - M)) + -((β - K) * Q) = n - β * Q by ring] at t3
  have t4 : |n - β * Q| ≤ u * (β * Q) + (e + 4 * g) := by linarith
  refine ⟨t4, ?_⟩
  have e0 := (abs_nonneg _).trans hK
  obtain ⟨h1, h2⟩ := abs_le.1 t4
  obtain ⟨h3, -⟩ := abs_le.1 hn
  nlinarith

end Mathri.Special.BetaincReg.F64
