/-
A sum of two pairs that may cancel (`wp_can`): the errors grow by the ratio of `|X| + |Y|` to `|X + Y|`.
-/
module

public import Mathri.Special.F64.WpMul
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {k l A : ℝ} {n : ℕ} {p q : Pair} {X Y : ℝ}

theorem wp_can (hp : Wp k l n p X) (hq : Wp k l n q Y) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (k0 : 0 ≤ k) (l0 : 0 ≤ l) (hn : n ≤ 780)
    (hA2 : A ≤ 2 ^ 9) (hA : |X| + |Y| ≤ A * |X + Y|) (X0 : X ≠ 0) :
    Wp (A * (k + 2 ^ 7)) (A * l + 2) (n + 9) (rAdd p q) (X + Y) := by
  have B9 : (2 : ℝ) * 2 ^ 790 ≤ 2 ^ 900 := by norm_num
  have B10 : (8 : ℝ) * 2 ^ 790 ≤ 2 ^ 1000 := by norm_num
  have Xn := abs_nonneg X
  have Yn := abs_nonneg Y
  have Xh := hp.hi.trans (wp_two (show n ≤ 790 by omega)).2
  have Yh := hq.hi.trans (wp_two (show n ≤ 790 by omega)).2
  have Xl := hp.lo.resolve_left X0
  obtain ⟨sx, -⟩ := hp.head_size hk hl
  obtain ⟨sy, -⟩ := hq.head_size hk hl
  obtain ⟨f1, f2, v, e⟩ := t2s_spec hp.fh hq.fh (by linarith only [sx, Xh, B9, Xn]) (by linarith only [sy, Yh, B9, Yn])
  have tri := abs_add_le X Y
  have S0 := abs_nonneg (X + Y)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = |X| + |Y| := ⟨_, rfl⟩
  rw [← hZ] at hA tri
  have lo : 1 / 2 ^ n ≤ Z := by linarith only [hZ, Xl, Yn]
  have Z1 := (wp_two (show n ≤ 800 by omega)).1.trans lo
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * Z := by linarith only [Z1, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 200 * (1 / 2 ^ 800))]
  have Zh : Z ≤ 2 * 2 ^ 790 := by linarith only [hZ, Xh, Yh]
  have Z0 : 0 ≤ Z := by linarith only [hZ, Xn, Yn]
  have hS : Z ≤ 2 ^ 9 * |X + Y| := hA.trans (mul_le_mul_of_nonneg_right hA2 S0)
  -- the low parts
  have lc := wp_cap hl
  have aZ : l / 2 ^ 53 * Z = l / 2 ^ 53 * |X| + l / 2 ^ 53 * |Y| := by rw [hZ]; ring
  have aZ' : l / 2 ^ 53 * Z ≤ 1 / 2 ^ 43 * Z := mul_le_mul_of_nonneg_right lc Z0
  have aZ0 : 0 ≤ l / 2 ^ 53 * Z := by positivity
  have aA : l / 2 ^ 53 * Z ≤ A * l / 2 ^ 53 * |X + Y| := by
    have := mul_le_mul_of_nonneg_left hA (show 0 ≤ l / 2 ^ 53 by positivity)
    exact this.trans (le_of_eq (by ring))
  have kA : k / 2 ^ 100 * Z ≤ A * k / 2 ^ 100 * |X + Y| := by
    have := mul_le_mul_of_nonneg_left hA (show 0 ≤ k / 2 ^ 100 by positivity)
    exact this.trans (le_of_eq (by ring))
  have h2 : |val p.2 + val q.2| ≤ l / 2 ^ 53 * Z := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hp.ln, hq.ln, aZ]
  have hs : |val p.1 + val q.1| ≤ |X + Y| + 1 / 2 ^ 42 * Z := by
    have a := abs_add_le (X + Y) ((val p.1 - X) + (val q.1 - Y))
    rw [show X + Y + ((val p.1 - X) + (val q.1 - Y)) = val p.1 + val q.1 by ring] at a
    have b := abs_add_le (val p.1 - X) (val q.1 - Y)
    linarith only [a, b, hp.head' hk hl, hq.head' hk hl, hZ]
  have ht : |val (t2s p.1 q.1).2| ≤ 1 / 2 ^ 53 * |X + Y| + 1 / 2 ^ 94 * Z := by
    have r := rerr (val p.1 + val q.1)
    rw [← v, abs_sub_comm] at r
    rw [show val (t2s p.1 q.1).2 = val p.1 + val q.1 - val (t2s p.1 q.1).1 by linarith only [e]]
    linarith only [r, hs, t1000, Z0]
  obtain ⟨f3, -, e3⟩ := op_add hp.fl hq.fl (by linarith only [h2, aZ', Zh, B10, Z0])
  have h3 : |val (p.2 + q.2)| ≤ (1 + 1 / 2 ^ 50) * (l / 2 ^ 53 * Z) + 1 / 2 ^ 200 * Z := by
    have := abs_add_le (val (p.2 + q.2) - (val p.2 + val q.2)) (val p.2 + val q.2)
    rw [sub_add_cancel] at this
    linarith only [this, e3, h2, t1000, aZ0]
  have h4 : |val (t2s p.1 q.1).2 + val (p.2 + q.2)| ≤ l / 2 ^ 53 * Z + 1 / 2 ^ 53 * |X + Y| + 1 / 2 ^ 90 * Z := by
    refine (abs_add_le _ _).trans ?_
    linarith only [ht, h3, Z0, aZ']
  obtain ⟨f4, -, e4⟩ := op_add f2 f3 (by linarith only [h4, aZ', Zh, B10, Z0, tri])
  have n1 : (1 : ℝ) / 2 ^ (n + 9) = 1 / 2 ^ n / 2 ^ 9 := by rw [pow_add]; field_simp
  refine ⟨f1, f4, .inr ?_, ?_, ?_, ?_⟩
  · rw [n1, div_le_iff₀ (by positivity)]; linarith only [lo, hS]
  · rw [pow_add]; linarith only [hp.hi, hq.hi, tri, hZ, (by positivity : (0 : ℝ) < 2 ^ n)]
  · change |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ _
    have := abs_add_le (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) (val (t2s p.1 q.1).2 + val (p.2 + q.2))
    rw [sub_add_cancel] at this
    rw [show (A * l + 2) / 2 ^ 53 * |X + Y| = A * l / 2 ^ 53 * |X + Y| + 2 / 2 ^ 53 * |X + Y| by ring]
    linarith only [this, e4, h4, t1000, aZ', aA, Z0, hS, S0]
  · change |val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (X + Y)| ≤ _
    rw [show val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (X + Y) =
      (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) + (val (p.2 + q.2) - (val p.2 + val q.2)) +
        ((val p.1 + val p.2 - X) + (val q.1 + val q.2 - Y)) by linarith only [e]]
    refine (abs_add_three _ _ _).trans ?_
    have := abs_add_le (val p.1 + val p.2 - X) (val q.1 + val q.2 - Y)
    have c : k / 2 ^ 100 * Z = k / 2 ^ 100 * |X| + k / 2 ^ 100 * |Y| := by rw [hZ]; ring
    rw [show A * (k + 2 ^ 7) / 2 ^ 100 * |X + Y| = A * k / 2 ^ 100 * |X + Y| + 2 ^ 7 / 2 ^ 100 * (A * |X + Y|) by ring]
    linarith only [this, hp.err, hq.err, e3, e4, h2, h4, t1000, aZ', aZ0, Z0, c, kA, hA, tri]

end Mathri.Special.Ellint3.F64
