/-
The sum of two pairs whatever their signs, with an absolute error (`wp_sum`): the last step of the first quadrant, `F + X` or `T - X`.
-/
module

public import Mathri.Special.F64.WpMul
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {kx ky : ℝ} {n : ℕ} {p q : Pair} {X Y : ℝ}

theorem wp_sum (hp : Wp kx (9 / 8) n p X) (hq : Wp ky (9 / 8) n q Y) (hx : kx ≤ 2 ^ 47) (hy : ky ≤ 2 ^ 47) (hn : n ≤ 790) (X0 : X ≠ 0) :
    Fin64 (rAdd p q).1 ∧ Fin64 (rAdd p q).2 ∧
      |val (rAdd p q).1 + val (rAdd p q).2 - (X + Y)| ≤ (kx * |X| + ky * |Y| + 2 ^ 7 * (|X| + |Y|)) / 2 ^ 100 ∧
      |val (rAdd p q).1| ≤ 3 * (|X| + |Y|) ∧ |val (rAdd p q).2| ≤ 1 / 2 ^ 50 * (|X| + |Y|) := by
  have B9 : (2 : ℝ) * 2 ^ 790 ≤ 2 ^ 900 := by norm_num
  have B10 : (8 : ℝ) * 2 ^ 790 ≤ 2 ^ 1000 := by norm_num
  have Xn := abs_nonneg X
  have Yn := abs_nonneg Y
  have Xh := hp.hi.trans (wp_two hn).2
  have Yh := hq.hi.trans (wp_two hn).2
  have Xl := hp.lo.resolve_left X0
  obtain ⟨sx, -⟩ := hp.head_size hx (by norm_num)
  obtain ⟨sy, -⟩ := hq.head_size hy (by norm_num)
  obtain ⟨f1, f2, v, e⟩ := t2s_spec hp.fh hq.fh (by linarith only [sx, Xh, B9, Xn]) (by linarith only [sy, Yh, B9, Yn])
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = |X| + |Y| := ⟨_, rfl⟩
  have Z1 : 1 / 2 ^ 790 ≤ Z := (wp_two hn).1.trans (by linarith only [hZ, Xl, Yn])
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * Z := le_trans (by norm_num) (mul_le_mul_of_nonneg_left Z1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have Zh : Z ≤ 2 * 2 ^ 790 := by linarith only [hZ, Xh, Yh]
  have Z0 : 0 ≤ Z := by linarith only [hZ, Xn, Yn]
  have h2 : |val p.2 + val q.2| ≤ 9 / 8 / 2 ^ 53 * Z := by
    refine (abs_add_le _ _).trans ?_
    rw [hZ]; linarith only [hp.ln, hq.ln]
  have hs : |val p.1 + val q.1| ≤ 2 * Z := by
    refine (abs_add_le _ _).trans ?_
    rw [hZ]; linarith only [sx, sy, Xn, Yn]
  have ht : |val (t2s p.1 q.1).2| ≤ 2 / 2 ^ 53 * Z + 1 / 2 ^ 200 * Z := by
    have r := rerr (val p.1 + val q.1)
    rw [← v, abs_sub_comm] at r
    rw [show val (t2s p.1 q.1).2 = val p.1 + val q.1 - val (t2s p.1 q.1).1 by linarith only [e]]
    linarith only [r, hs, t1000]
  obtain ⟨f3, -, e3⟩ := op_add hp.fl hq.fl (by linarith only [h2, Zh, B10, Z0])
  have h3 : |val (p.2 + q.2)| ≤ 5 / 4 / 2 ^ 53 * Z := by
    have := abs_add_le (val (p.2 + q.2) - (val p.2 + val q.2)) (val p.2 + val q.2)
    rw [sub_add_cancel] at this
    linarith only [this, e3, h2, t1000, Z0]
  have h4 : |val (t2s p.1 q.1).2 + val (p.2 + q.2)| ≤ 4 / 2 ^ 53 * Z := by
    refine (abs_add_le _ _).trans ?_
    linarith only [ht, h3, Z0]
  obtain ⟨f4, -, e4⟩ := op_add f2 f3 (by linarith only [h4, Zh, B10, Z0])
  have h5 : |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ 5 / 2 ^ 53 * Z := by
    have := abs_add_le (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) (val (t2s p.1 q.1).2 + val (p.2 + q.2))
    rw [sub_add_cancel] at this
    linarith only [this, e4, h4, t1000, Z0]
  rw [← hZ]
  refine ⟨f1, f4, ?_, ?_, ?_⟩
  · change |val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (X + Y)| ≤ _
    rw [show val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (X + Y) =
      (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) + (val (p.2 + q.2) - (val p.2 + val q.2)) +
        ((val p.1 + val p.2 - X) + (val q.1 + val q.2 - Y)) by linarith only [e]]
    refine (abs_add_three _ _ _).trans ?_
    have := abs_add_le (val p.1 + val p.2 - X) (val q.1 + val q.2 - Y)
    rw [show (kx * |X| + ky * |Y| + 2 ^ 7 * Z) / 2 ^ 100 = kx / 2 ^ 100 * |X| + ky / 2 ^ 100 * |Y| + 2 ^ 7 / 2 ^ 100 * Z by ring]
    linarith only [this, hp.err, hq.err, e3, e4, h2, h4, t1000, Z0]
  · change |val (t2s p.1 q.1).1| ≤ _
    have := abs_sub_abs_le_abs_sub (val (t2s p.1 q.1).1) (val p.1 + val q.1)
    rw [show val (t2s p.1 q.1).1 - (val p.1 + val q.1) = -val (t2s p.1 q.1).2 by linarith only [e], abs_neg] at this
    linarith only [this, ht, hs, Z0]
  · change |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ _
    linarith only [h5, Z0]

end Mathri.Special.Ellint3.F64
