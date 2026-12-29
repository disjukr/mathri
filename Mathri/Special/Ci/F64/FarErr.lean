/-
The operations of the binary64 `ci` for large arguments (`Mathri.Special.Ci.F64.Far`) one at a time, with FMA (`b`) or without, each
with a bound of its error: a product, a sum, `mad`, the residual of a quotient and the last two operations (`lastF`).
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.Special.Expint.F64.Far
import Mathri.Special.Si.F64.FarRow
import Mathri.F64.TwoProd
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Ci.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `x·y + z`. -/
def mad (b : Bool) (x y z : Binary64) : Binary64 := if b then ExecFloat.Binary.fma x y z else x * y + z

/-- `h·u + u·k`, rounded once, up to the error of `u·k`. -/
def lastF (b : Bool) (h u k : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma h u (u * k) else h * u + (mulE b h u (h * u) + u * k)

/-- A rounding. -/
theorem r1 {z B : ℝ} (h : |z| ≤ B) : |Model.roundAt fmt z - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 :=
  (rn_err z).trans (by have := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 53); linarith only [this])

theorem M {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem mul_r {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A B : ℝ} (hx : |val x| ≤ A) (hy : |val y| ≤ B) (h : A * B ≤ 4) :
    Fin64 (x * y) ∧ |val (x * y) - val x * val y| ≤ A * B / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := mul_ok fx fy ((M hx hy).trans (h.trans (by norm_num)))
  exact ⟨f, by rw [v]; exact r1 (M hx hy)⟩

theorem add_r {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A : ℝ} (h : |val x + val y| ≤ A) (hA : A ≤ 16) :
    Fin64 (x + y) ∧ |val (x + y) - (val x + val y)| ≤ A / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := add_ok fx fy (h.trans (hA.trans (by norm_num)))
  exact ⟨f, by rw [v]; exact r1 h⟩

theorem sub_r {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A : ℝ} (h : |val x - val y| ≤ A) (hA : A ≤ 16) :
    Fin64 (x - y) ∧ |val (x - y) - (val x - val y)| ≤ A / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := sub_ok fx fy (h.trans (hA.trans (by norm_num)))
  exact ⟨f, by rw [v]; exact r1 h⟩

/-- `x·y + z`. -/
theorem mad_r (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) {A B C : ℝ} (hx : |val x| ≤ A)
    (hy : |val y| ≤ B) (hz : |val z| ≤ C) (h : A * B ≤ 4) (hC : C ≤ 4) :
    Fin64 (mad b x y z) ∧ |val (mad b x y z) - (val x * val y + val z)| ≤ (2 * (A * B) + C) * (1 + 1 / 2 ^ 50) / 2 ^ 53 + 1 / 2 ^ 198 := by
  have a := M hx hy
  have a0 := (abs_nonneg _).trans a
  have c0 := (abs_nonneg _).trans hz
  cases b
  · obtain ⟨f1, e1⟩ := mul_r fx fy hx hy h
    have b1 := abs_le_of_sub e1
    have t := abs_add_le (val (x * y)) (val z)
    have hs : |val (x * y) + val z| ≤ (A * B + C) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 200 := by
      norm_num at t b1 a hz ⊢; linarith only [t, b1, a, hz, a0, c0]
    obtain ⟨f2, e2⟩ := add_r f1 fz hs (by norm_num at h hC ⊢; linarith only [h, hC])
    refine ⟨f2, ?_⟩
    show |val (x * y + z) - _| ≤ _
    rw [show val (x * y + z) - (val x * val y + val z) = (val (x * y + z) - (val (x * y) + val z)) + (val (x * y) - val x * val y) by ring]
    refine (abs_add_le _ _).trans ((add_le_add e2 e1).trans ?_)
    norm_num at a0 c0 ⊢; linarith only [a0, c0]
  · have t := (abs_add_le (val x * val y) (val z)).trans (add_le_add a hz)
    have f : Fin64 (ExecFloat.Binary.fma x y z) := fma_fin fx fy fz (t.trans (by norm_num; linarith only [h, hC]))
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    rw [fma_val f]
    refine (r1 t).trans ?_
    norm_num at a0 c0 ⊢; linarith only [a0, c0]

/-- The error of a product, of factors of any size. -/
theorem mulE_r (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A B : ℝ} (hx : |val x| ≤ A) (hy : |val y| ≤ B)
    (hA : A ≤ 2 ^ 60) (hB : B ≤ 2 ^ 60) (h : A * B ≤ 4) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ A * B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 102 := by
  obtain ⟨f, v⟩ := mul_ok fx fy ((M hx hy).trans (h.trans (by norm_num)))
  have e : |val (x * y) - val x * val y| ≤ A * B / 2 ^ 53 + 1 / 2 ^ 200 := by rw [v]; exact r1 (M hx hy)
  cases b
  · obtain ⟨-, f2, k⟩ := dkP_near fx fy (hx.trans (hA.trans (by norm_num))) (hy.trans (hB.trans (by norm_num)))
      ((M hx hy).trans (h.trans (by norm_num)))
    exact ⟨f, f2, e, k.trans (by norm_num)⟩
  · have e1 : |val x * val y + val (-(x * y))| ≤ A * B / 2 ^ 53 + 1 / 2 ^ 200 := by
      rw [val_neg f, show val x * val y + -val (x * y) = -(val (x * y) - val x * val y) by ring, abs_neg]; exact e
    have f2 : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin f)
      (e1.trans (by norm_num at h ⊢; linarith only [h]))
    refine ⟨f, f2, e, ?_⟩
    show |val (ExecFloat.Binary.fma x y (-(x * y))) - _| ≤ _
    rw [fma_val f2, show val x * val y - val (x * y) = val x * val y + val (-(x * y)) by rw [val_neg f]; ring]
    refine (r1 e1).trans ?_
    norm_num at h ⊢; linarith only [h]

/-- `1 - a·u`. -/
theorem res_r (b : Bool) {a u : Binary64} (fa : Fin64 a) (fu : Fin64 u) (a1 : |val a| ≤ 2 ^ 59) (u1 : |val u| ≤ 1 / 8)
    (he : |1 - val a * val u| ≤ 1 / 2 ^ 52) :
    Fin64 (resF b a u) ∧ |val (resF b a u) - (1 - val a * val u)| ≤ 1 / 2 ^ 100 := by
  obtain ⟨o1, o2⟩ := Si.F64.one_ok
  have hp : |val a * val u| ≤ 2 := by
    have := abs_sub (1 : ℝ) (1 - val a * val u); rw [sub_sub_cancel, abs_one] at this
    exact this.trans (by norm_num at he ⊢; linarith only [he])
  cases b
  · obtain ⟨fp, fE, kE⟩ := dkP_near fa fu (a1.trans (by norm_num)) (u1.trans (by norm_num)) (hp.trans (by norm_num))
    have kp := r1 hp
    rw [← mul_val fp] at kp
    have h1 : |val (d64 wOne) - val (a * u)| ≤ 1 / 2 ^ 50 := by
      rw [o2]
      have := abs_sub (1 - val a * val u) (val (a * u) - val a * val u)
      rw [sub_sub_sub_cancel_right] at this
      norm_num at this kp he ⊢; linarith only [this, kp, he]
    obtain ⟨f1, r⟩ := sub_r o1 fp h1 (by norm_num)
    have h2 : |val (d64 wOne - a * u) - val (dkP a u (a * u))| ≤ 1 / 2 ^ 49 := by
      have t1 := abs_sub (val (d64 wOne - a * u)) (val (dkP a u (a * u)))
      have t2 := abs_le_of_sub r
      have t3 := abs_le_of_sub kE
      rw [abs_sub_comm] at kp
      norm_num at t1 t2 t3 kp h1 ⊢; linarith only [t1, t2, t3, kp, h1]
    obtain ⟨f2, r2⟩ := sub_r f1 fE h2 (by norm_num)
    refine ⟨f2, ?_⟩
    show |val (d64 wOne - a * u - dkP a u (a * u)) - _| ≤ _
    rw [show val (d64 wOne - a * u - dkP a u (a * u)) - (1 - val a * val u) =
      (val (d64 wOne - a * u - dkP a u (a * u)) - (val (d64 wOne - a * u) - val (dkP a u (a * u)))) +
      (val (d64 wOne - a * u) - (val (d64 wOne) - val (a * u))) + -(val (dkP a u (a * u)) - (val a * val u - val (a * u))) by rw [o2]; ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add r2 r)) ((abs_neg _).le.trans kE)).trans ?_)
    norm_num
  · have e : val (-a) * val u + val (d64 wOne) = 1 - val a * val u := by rw [val_neg fa, o2]; ring
    have f : Fin64 (ExecFloat.Binary.fma (-a) u (d64 wOne)) := fma_fin (neg_fin fa) fu o1 (by rw [e]; exact he.trans (by norm_num))
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma (-a) u (d64 wOne)) - _| ≤ _
    rw [fma_val f, e]
    exact (r1 he).trans (by norm_num)

/-- The last two operations. -/
theorem last_r (b : Bool) {h u k : Binary64} (fh : Fin64 h) (fu : Fin64 u) (fk : Fin64 k) (h1 : |val h| ≤ 2) (u0 : 0 < val u)
    (u1 : val u ≤ 1 / 8) (k1 : |val k| ≤ 1.4 / 1024) :
    Fin64 (lastF b h u k) ∧ ∃ w, val (lastF b h u k) = Model.roundAt fmt w ∧
      |w - val u * (val h + val k)| ≤ val u * (6 / 2 ^ 64) + 1 / 2 ^ 198 := by
  have au : |val u| = val u := abs_of_pos u0
  have m := M (le_of_eq au) k1
  have m2 := M h1 (le_of_eq au)
  obtain ⟨f1, v1⟩ := mul_ok fu fk (m.trans (by norm_num; linarith only [u1]))
  have e1 := r1 m
  rw [← v1] at e1
  have b1 := abs_le_of_sub e1
  cases b
  · obtain ⟨f2, f3, k3⟩ := dkP_near fh fu (h1.trans (by norm_num)) (by rw [au]; exact u1.trans (by norm_num))
      (m2.trans (by norm_num; linarith only [u1]))
    have e2 := r1 m2
    rw [← mul_val f2] at e2
    have b3 := abs_le_of_sub k3
    have b4 : |val (dkP h u (h * u)) + val (u * k)| ≤ val u * (1.5 / 1024) + 1 / 2 ^ 198 := by
      have t := abs_add_le (val (dkP h u (h * u))) (val (u * k))
      rw [abs_sub_comm] at e2
      norm_num at t b1 b3 e2 m ⊢; linarith only [t, b1, b3, e2, m, u0]
    obtain ⟨f4, r4⟩ := add_r f3 f1 b4 (by norm_num; linarith only [u1])
    have b5 := abs_le_of_sub r4
    have t5 := abs_add_le (val (h * u)) (val (dkP h u (h * u) + u * k))
    have b2 := abs_le_of_sub e2
    obtain ⟨f5, v5⟩ := add_ok f2 f4 (t5.trans (by norm_num at b2 b5 b4 m2 ⊢; linarith only [b2, b5, b4, m2, u1]))
    refine ⟨f5, _, v5, ?_⟩
    rw [show val (h * u) + val (dkP h u (h * u) + u * k) - val u * (val h + val k) =
      (val (dkP h u (h * u) + u * k) - (val (dkP h u (h * u)) + val (u * k))) + (val (dkP h u (h * u)) - (val h * val u - val (h * u))) +
      (val (u * k) - val u * val k) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add r4 k3)) e1).trans ?_)
    norm_num; linarith only [u0]
  · have t := (abs_add_le (val h * val u) (val (u * k))).trans (add_le_add m2 b1)
    have f : Fin64 (ExecFloat.Binary.fma h u (u * k)) := fma_fin fh fu f1 (t.trans (by norm_num at m ⊢; linarith only [m, u1]))
    refine ⟨f, _, fma_val f, ?_⟩
    rw [show val h * val u + val (u * k) - val u * (val h + val k) = val (u * k) - val u * val k by ring]
    refine e1.trans ?_
    norm_num; linarith only [u0]

end Mathri.Special.Ci.F64
