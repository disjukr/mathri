/-
Rounding errors of sums and products against a majorant. `App x v m k`: the binary64 `x` is within
`k·2^-52·m` of the real `v`, `|v| ≤ m`. The majorants multiply and add as the values do, but without
signs, so an alternating sum of positive products is within `k·2^-52` of the sum of their magnitudes
(`App.mul`, `App.ma`, `App.div`).
-/
module

public import Mathri.F64.MulAdd
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Zeta

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

structure App (x : Binary64) (v m : ℝ) (k : ℕ) : Prop where
  fin : Fin64 x
  abs : |v| ≤ m
  lo : 1 / 2 ^ 900 ≤ m
  hi : m ≤ 2 ^ 200
  err : |val x - v| ≤ k / 2 ^ 52 * m

private theorem big200 {v : ℝ} (h : |v| ≤ 2 ^ 202) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem eta_small {m : ℝ} (lo : 1 / 2 ^ 900 ≤ m) : η ≤ 1 / 2 ^ 100 * m := by
  have h2 : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 100 * (1 / 2 ^ 900) := by
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have h3 := η_le'
  rw [h2] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left lo (by positivity))

/-- One rounding of a value of at most `1.001·m`. -/
private theorem rn_maj {z m : ℝ} (hz : |z| ≤ 1001 / 1000 * m) (lo : 1 / 2 ^ 900 ≤ m) :
    |Model.roundAt fmt z - z| ≤ 6 / 10 / 2 ^ 52 * m := by
  have h1 := round_err z
  have h2 := eta_small lo
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) lo
  rw [u_eq] at h1
  linarith only [h1, h2, hz, m0]

private theorem small {k : ℕ} (hk : k ≤ 100) : (0 : ℝ) ≤ k / 2 ^ 52 ∧ (k : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 45 := by
  have : (k : ℝ) ≤ 100 := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [this]

namespace App

theorem pos {x : Binary64} {v m : ℝ} {k : ℕ} (h : App x v m k) : 0 < m :=
  lt_of_lt_of_le (by positivity) h.lo

theorem bnd {x : Binary64} {v m : ℝ} {k : ℕ} (h : App x v m k) (hk : k ≤ 100) : |val x| ≤ 1001 / 1000 * m := by
  have h1 := h.err
  have h2 := mul_le_mul_of_nonneg_right (small hk).2 h.pos.le
  have h3 := abs_le.1 h.abs
  have h4 := abs_le.1 (h1.trans h2)
  have := h.pos
  rw [abs_le]; constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2, this]

theorem weaken {x : Binary64} {v m : ℝ} {j k : ℕ} (h : App x v m j) (hk : j ≤ k) : App x v m k :=
  { h with err := h.err.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)) h.pos.le) }

/-- An exact positive value. -/
theorem exact {x : Binary64} (fx : Fin64 x) (lo : 1 / 2 ^ 900 ≤ val x) (hi : val x ≤ 2 ^ 200) :
    App x (val x) (val x) 0 :=
  ⟨fx, (abs_of_pos (lt_of_lt_of_le (by positivity) lo)).le, lo, hi, by simp⟩

/-- A constant. -/
theorem const {w : ℕ} {q : ℚ} (h : decodes w q = true) (c m : ℝ) (hc : |c| ≤ m) (lo : 1 / 2 ^ 900 ≤ m) (hi : m ≤ 2 ^ 200)
    (e : |(q : ℝ) - c| ≤ 1 / 2 ^ 52 * m) : App (f64w w) c m 1 := by
  obtain ⟨f, v⟩ := of_decodes h
  have v' : val (f64w w) = q := v
  exact ⟨f, hc, lo, hi, by rw [v', Nat.cast_one]; exact e⟩

/-- The error of a product before its rounding. -/
private theorem mul_err {a b v w m n : ℝ} {j k : ℕ} (hj : j ≤ 100) (hk : k ≤ 100) (m0 : 0 < m) (n0 : 0 < n)
    (hv : |v| ≤ m) (hw : |w| ≤ n) (ha : |a - v| ≤ j / 2 ^ 52 * m) (hb : |b - w| ≤ k / 2 ^ 52 * n) :
    |a * b - v * w| ≤ ((j + k : ℕ) + 1 / 100) / 2 ^ 52 * (m * n) := by
  obtain ⟨j0, j1⟩ := small hj
  obtain ⟨k0, k1⟩ := small hk
  have e : a * b - v * w = (a - v) * w + v * (b - w) + (a - v) * (b - w) := by ring
  have h1 : |(a - v) * w| ≤ j / 2 ^ 52 * m * n := by
    rw [abs_mul]; exact mul_le_mul ha hw (abs_nonneg _) (by positivity)
  have h2 : |v * (b - w)| ≤ m * (k / 2 ^ 52 * n) := by
    rw [abs_mul]; exact mul_le_mul hv hb (abs_nonneg _) m0.le
  have h3 : |(a - v) * (b - w)| ≤ j / 2 ^ 52 * m * (k / 2 ^ 52 * n) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have h4 : (j : ℝ) / 2 ^ 52 * (k / 2 ^ 52) ≤ 1 / 100 / 2 ^ 52 := by
    have hk' : (k : ℝ) ≤ 100 := by exact_mod_cast hk
    have := mul_le_mul j1 (div_le_div_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ 2 ^ 52)) k0 (by positivity)
    exact this.trans (by norm_num)
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos m0 n0).le
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  push_cast
  have e2 : (j : ℝ) / 2 ^ 52 * m * (k / 2 ^ 52 * n) = j / 2 ^ 52 * (k / 2 ^ 52) * (m * n) := by ring
  rw [e2] at h3
  have e3 : ((j : ℝ) + k + 1 / 100) / 2 ^ 52 * (m * n) =
      j / 2 ^ 52 * m * n + m * (k / 2 ^ 52 * n) + 1 / 100 / 2 ^ 52 * (m * n) := by ring
  rw [e3]
  linarith only [h1, h2, h3, h5]

theorem mul {x y : Binary64} {v w m n : ℝ} {j k : ℕ} (hx : App x v m j) (hy : App y w n k) (hjk : j + k ≤ 90)
    (lo : 1 / 2 ^ 900 ≤ m * n) (hi : m * n ≤ 2 ^ 200) : App (x * y) (v * w) (m * n) (j + k + 1) := by
  have M0 := mul_pos hx.pos hy.pos
  have hv : |v * w| ≤ m * n := by rw [abs_mul]; exact mul_le_mul hx.abs hy.abs (abs_nonneg _) hx.pos.le
  have e := mul_err (by omega) (by omega) hx.pos hy.pos hx.abs hy.abs hx.err hy.err
  have e' : ((j + k : ℕ) + 1 / 100 : ℝ) / 2 ^ 52 * (m * n) ≤ 1 / 1000 * (m * n) := by
    have : ((j + k : ℕ) : ℝ) ≤ 90 := by exact_mod_cast hjk
    refine mul_le_mul_of_nonneg_right ?_ M0.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [this, (by norm_num : (1000000 : ℝ) ≤ 2 ^ 52)]
  have b : |val x * val y| ≤ 1001 / 1000 * (m * n) := by
    have h1 := abs_le.1 hv
    have h2 := abs_le.1 (e.trans e')
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have f := mul_fin hx.fin hy.fin (big200 (b.trans (by linarith only [hi, (by norm_num : (0 : ℝ) < 2 ^ 200)])))
  refine ⟨f, hv, lo, hi, ?_⟩
  rw [mul_val f]
  have r := rn_maj b lo
  have t := (abs_sub_le (Model.roundAt fmt (val x * val y)) (val x * val y) (v * w)).trans (add_le_add r e)
  refine t.trans ?_
  push_cast
  have : 0 < 1 / 2 ^ 52 * (m * n) := by positivity
  linarith only [this]

theorem ma (b : Bool) {x y z : Binary64} {v w c m n l : ℝ} {j k i : ℕ} (hx : App x v m j) (hy : App y w n k)
    (hz : App z c l i) (hjk : j + k ≤ 80) (hi' : i ≤ 80) (hi : m * n + l ≤ 2 ^ 200) :
    App (F64.ma b x y z) (v * w + c) (m * n + l) (max (j + k + 1) i + 1) := by
  have M0 := mul_pos hx.pos hy.pos
  have l0 := hz.pos
  have lo : 1 / 2 ^ 900 ≤ m * n + l := by linarith only [M0, hz.lo]
  have hv : |v * w| ≤ m * n := by rw [abs_mul]; exact mul_le_mul hx.abs hy.abs (abs_nonneg _) hx.pos.le
  have hs : |v * w + c| ≤ m * n + l := (abs_add_le _ _).trans (add_le_add hv hz.abs)
  have e := mul_err (by omega) (by omega) hx.pos hy.pos hx.abs hy.abs hx.err hy.err
  -- the sum before its rounding
  have key : ∀ p : ℝ, |p - v * w| ≤ ((j + k : ℕ) + 1 / 100 + 6 / 10 + 1 / 100) / 2 ^ 52 * (m * n) + 1 / 100 / 2 ^ 52 * l →
      Fin64 (F64.ma b x y z) → val (F64.ma b x y z) = Model.roundAt fmt (p + val z) →
      |val (F64.ma b x y z) - (v * w + c)| ≤ ((max (j + k + 1) i + 1 : ℕ) : ℝ) / 2 ^ 52 * (m * n + l) := by
    intro p hp _ hr
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max (j + k + 1) i := ⟨_, rfl⟩
    have k1 : ((j + k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : j + k + 1 ≤ K)
    have k2 : (i : ℝ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
    have k3 : (K : ℝ) ≤ 81 := by exact_mod_cast (by omega : K ≤ 81)
    rw [← hK]
    have h1 : |p - v * w| ≤ K / 2 ^ 52 * (m * n) + 1 / 100 / 2 ^ 52 * l := hp.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [k1]) (by positivity)) M0.le) _)
    have h2 : |val z - c| ≤ K / 2 ^ 52 * l := hz.err.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right k2 (by positivity)) l0.le)
    have h3 : |p + val z - (v * w + c)| ≤ K / 2 ^ 52 * (m * n + l) + 1 / 100 / 2 ^ 52 * l := by
      rw [show p + val z - (v * w + c) = (p - v * w) + (val z - c) by ring, mul_add]
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    have h4 : (K : ℝ) / 2 ^ 52 * (m * n + l) ≤ 1 / 2000 * (m * n + l) :=
      mul_le_mul_of_nonneg_right (by
        rw [div_le_iff₀ (by positivity)]; linarith only [k3, (by norm_num : (1000000 : ℝ) ≤ 2 ^ 52)]) (by linarith only [M0, l0])
    have bd : |p + val z| ≤ 1001 / 1000 * (m * n + l) := by
      have a1 := abs_le.1 hs
      have a2 := abs_le.1 h3
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, h4, M0, l0]
    have r := rn_maj bd lo
    rw [hr]
    refine ((abs_sub_le _ (p + val z) _).trans (add_le_add r h3)).trans ?_
    push_cast
    have : 0 < 1 / 2 ^ 52 * (m * n + l) := by positivity
    linarith only [this, M0, l0]
  have ek : ((j + k : ℕ) + 1 / 100 : ℝ) / 2 ^ 52 ≤ 1 / 2000 := by
    have : ((j + k : ℕ) : ℝ) ≤ 80 := by exact_mod_cast hjk
    rw [div_le_iff₀ (by positivity)]
    linarith only [this, (by norm_num : (1000000 : ℝ) ≤ 2 ^ 52)]
  have b1 : |val x * val y| ≤ 1001 / 1000 * (m * n) := by
    have h1 := abs_le.1 hv
    have h2 := abs_le.1 (e.trans (mul_le_mul_of_nonneg_right ek M0.le))
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, M0]
  have b2 := hz.bnd (by omega)
  have big : (0 : ℝ) < 2 ^ 200 := by norm_num
  cases b with
  | true =>
    have f : Fin64 (F64.ma true x y z) := fma_fin hx.fin hy.fin hz.fin
      (big200 ((abs_add_le _ _).trans ((add_le_add b1 b2).trans (by linarith only [hi, big, M0, l0]))))
    exact ⟨f, hs, lo, hi, key _ (e.trans (by linarith only [M0, l0])) f (fma_val f)⟩
  | false =>
    have f1 := mul_fin hx.fin hy.fin (big200 (b1.trans (by linarith only [hi, big, M0, l0])))
    -- the product, rounded: `l` covers its underflow
    have r1 := round_err (val x * val y)
    have r2 := eta_small hz.lo
    rw [← mul_val f1, u_eq] at r1
    have r3 := (abs_sub_le (val (x * y)) (val x * val y) (v * w)).trans (add_le_add r1 e)
    have r4 : |val (x * y) - v * w| ≤
        ((j + k : ℕ) + 1 / 100 + 6 / 10 + 1 / 100) / 2 ^ 52 * (m * n) + 1 / 100 / 2 ^ 52 * l := r3.trans (by
      linarith only [b1, r2, M0, l0])
    have b3 : |val (x * y)| ≤ 1002 / 1000 * (m * n) + l := by
      have h1 := abs_le.1 b1
      have h2 := abs_le.1 r1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, b1, r2, M0, l0]
    have f : Fin64 (F64.ma false x y z) := add_fin f1 hz.fin
      (big200 ((abs_add_le _ _).trans ((add_le_add b3 b2).trans (by linarith only [hi, big, M0, l0]))))
    exact ⟨f, hs, lo, hi, key _ r4 f (add_val f)⟩

/-- The reciprocal. -/
theorem inv {o x : Binary64} (fo : Fin64 o) (vo : val o = 1) (fx : Fin64 x) {v : ℝ} (lo : 1 / 2 ^ 190 ≤ v)
    (hi : v ≤ 2 ^ 190) (e : |val x - v| ≤ 11 / 10 / 2 ^ 53 * v) : App (o / x) (1 / v) (1 / v) 2 := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) lo
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have x0 : 0 < val x := by linarith only [e1, v0]
  have i0 : 0 < 1 / v := by positivity
  have hx : |1 / val x - 1 / v| ≤ 12 / 10 / 2 ^ 53 * (1 / v) := by
    rw [show 1 / val x - 1 / v = (v - val x) / val x * (1 / v) by field_simp, abs_mul, abs_of_pos i0, abs_div, abs_of_pos x0,
      abs_sub_comm]
    refine mul_le_mul_of_nonneg_right ?_ i0.le
    rw [div_le_iff₀ x0]
    have : 0 < 1 / 2 ^ 53 * v := by positivity
    linarith only [e, e1, this, v0]
  have ab : |1 / val x| ≤ 1001 / 1000 * (1 / v) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [abs_le]; constructor <;> linarith only [h1, h2, i0]
  have ihi : 1 / v ≤ 2 ^ 190 := by
    rw [div_le_iff₀ v0]; rw [div_le_iff₀ (by positivity)] at lo; linarith only [lo]
  have ilo : 1 / 2 ^ 190 ≤ 1 / v := one_div_le_one_div_of_le v0 hi
  have f : Fin64 (o / x) := div_fin fo fx x0.ne' (by
    rw [vo]
    exact big200 (ab.trans (by linarith only [ihi, (by norm_num : (2 : ℝ) ^ 190 ≤ 1 / 2 * 2 ^ 202)])))
  have ilo' : 1 / 2 ^ 900 ≤ 1 / v := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans ilo
  refine ⟨f, (abs_of_pos i0).le, ilo', ihi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)), ?_⟩
  rw [div_val fx f, vo]
  refine ((abs_sub_le _ (1 / val x) _).trans (add_le_add (rn_maj ab ilo') hx)).trans ?_
  push_cast
  linarith only [i0]

end App

end Mathri.Special.Zeta
