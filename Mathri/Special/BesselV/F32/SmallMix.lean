/-
The sum of a row of `K_v`: `y^n` (`yn_ok`), and `y^n·G·Φ + H` from its parts (`mix_ok`).
-/
module

public import Mathri.Special.BesselV.F32.EmSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem k1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

private theorem rlt {v V k δ : ℝ} (h : Rl v V k) (d : 0 ≤ δ) : |v - V| ≤ k / 2 ^ 53 * |V| + δ := le_trans h (le_add_of_nonneg_right d)

theorem yn_ok {y : Binary64} (fy : Fin64 y) {Y : ℝ} (hy : Rl (val y) Y (203 / 100)) (Y0 : 1 / 2 ^ 300 ≤ Y) (Y1 : Y ≤ 1) {n : ℕ} (hn : n ≤ 4) :
    Fin64 (ynF (BitVec.ofNat 32 n) y) ∧ |val (ynF (BitVec.ofNat 32 n) y) - Y ^ n| ≤ 1 / 2 ^ 48 * Y ^ n + 1 / 2 ^ 690 := by
  have Yp : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  obtain ⟨f1, v1⟩ := k1
  have r1 : Rl (val (f64w 0x3ff0000000000000)) 1 0 := by rw [v1]; exact Rl.refl _
  have low : ∀ m : ℕ, 1 / 2 ^ (300 * m) ≤ Y ^ m := fun m => by
    have := pow_le_pow_left₀ (by positivity) Y0 m
    rwa [div_pow, one_pow, ← pow_mul] at this
  have hm : ∀ m : ℕ, m ≤ 3 → Mid (Y ^ m) := fun m h => mid_of (low m) ((pow_le_one₀ Yp.le Y1).trans (by norm_num : (1 : ℝ) ≤ 2 ^ 0)) (by omega) (by norm_num)
  obtain ⟨f2, e2⟩ := rl_mul fy fy hy hy (by norm_num) (by norm_num) (by norm_num) (by rw [← sq]; exact hm 2 (by norm_num))
  rw [← sq] at e2
  have done : ∀ {v : Binary64} {m : ℕ}, Fin64 v → Rl (val v) (Y ^ m) 32 → Fin64 v ∧ |val v - Y ^ m| ≤ 1 / 2 ^ 48 * Y ^ m + 1 / 2 ^ 690 := fun {v m} f h => by
    refine ⟨f, le_trans h ?_⟩
    rw [abs_of_pos (pow_pos Yp m)]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos Yp m).le).trans (le_add_of_nonneg_right (by positivity))
  have m1 : Mid 1 := by have := hm 0 (by norm_num); rwa [pow_zero] at this
  interval_cases n
  · have e : ynF (BitVec.ofNat 32 0) y = f64w 0x3ff0000000000000 * f64w 0x3ff0000000000000 * f64w 0x3ff0000000000000 := by
      rw [ynF, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    obtain ⟨g1, h1⟩ := rl_mul f1 f1 r1 r1 (by norm_num) (by norm_num) (by norm_num) (by rw [mul_one]; exact m1)
    obtain ⟨g2, h2⟩ := rl_mul g1 f1 h1 r1 (by norm_num) (by norm_num) (by norm_num) (by rw [mul_one, mul_one]; exact m1)
    rw [e]; exact done g2 (by rw [mul_one, mul_one] at h2; rw [pow_zero]; exact h2.mono (by norm_num))
  · have e : ynF (BitVec.ofNat 32 1) y = y * f64w 0x3ff0000000000000 * f64w 0x3ff0000000000000 := by
      rw [ynF, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    have m' : Mid Y := by have := hm 1 (by norm_num); rwa [pow_one] at this
    obtain ⟨g1, h1⟩ := rl_mul fy f1 hy r1 (by norm_num) (by norm_num) (by norm_num) (by rw [mul_one]; exact m')
    obtain ⟨g2, h2⟩ := rl_mul g1 f1 h1 r1 (by norm_num) (by norm_num) (by norm_num) (by rw [mul_one, mul_one]; exact m')
    rw [e]; exact done g2 (by rw [mul_one, mul_one] at h2; rw [pow_one]; exact h2.mono (by norm_num))
  · have e : ynF (BitVec.ofNat 32 2) y = f64w 0x3ff0000000000000 * (y * y) * f64w 0x3ff0000000000000 := by
      rw [ynF, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    obtain ⟨g1, h1⟩ := rl_mul f1 f2 r1 e2 (by norm_num) (by norm_num) (by norm_num) (by rw [one_mul]; exact hm 2 (by norm_num))
    obtain ⟨g2, h2⟩ := rl_mul g1 f1 h1 r1 (by norm_num) (by norm_num) (by norm_num) (by rw [mul_one, one_mul]; exact hm 2 (by norm_num))
    rw [e]; exact done g2 (by rw [mul_one, one_mul] at h2; exact h2.mono (by norm_num))
  · have e : ynF (BitVec.ofNat 32 3) y = y * (y * y) * f64w 0x3ff0000000000000 := by
      rw [ynF, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    have p3 : Y * Y ^ 2 = Y ^ 3 := by ring
    obtain ⟨g1, h1⟩ := rl_mul fy f2 hy e2 (by norm_num) (by norm_num) (by norm_num) (by rw [p3]; exact hm 3 (by norm_num))
    obtain ⟨g2, h2⟩ := rl_mul g1 f1 h1 r1 (by norm_num) (by norm_num) (by norm_num) (by rw [p3, mul_one]; exact hm 3 (by norm_num))
    rw [e]; exact done g2 (by rw [p3, mul_one] at h2; exact h2.mono (by norm_num))
  · have e : ynF (BitVec.ofNat 32 4) y = f64w 0x3ff0000000000000 * f64w 0x3ff0000000000000 * (y * y * (y * y)) := by
      rw [ynF, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
    obtain ⟨g1, h1⟩ := rl_mul f1 f1 r1 r1 (by norm_num) (by norm_num) (by norm_num) (by rw [mul_one]; exact m1)
    have q1 : Y ^ 2 ≤ 1 := pow_le_one₀ Yp.le Y1
    have q4 : Y ^ 2 * Y ^ 2 = Y ^ 4 := by ring
    have q0 := pow_pos Yp 4
    have q2 : Y ^ 4 ≤ 1 := pow_le_one₀ Yp.le Y1
    have t0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
    have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := (i2_le (by norm_num : 10 ≤ 1000)).trans (by norm_num)
    have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 1024 * (1 / 2 ^ 690) := by
      rw [show (1 : ℝ) / 1024 * (1 / 2 ^ 690) = 1 / 2 ^ 700 by rw [show 700 = 10 + 690 by rfl, pow_add]; norm_num]; exact i2_le (by norm_num)
    have s2 : |Y ^ 2| ≤ 1 := by rw [abs_of_pos (pow_pos Yp 2)]; exact q1
    have h3 := mulE (rlt e2 t0) (rlt e2 t0) (by norm_num) (by norm_num) (by norm_num) t0 t1 s2 s2 le_rfl
    rw [q4, abs_of_pos (pow_pos Yp 2), q4] at h3
    have b3 := (abs_le.1 h3).2
    have b4 := (abs_le.1 h3).1
    have n0 : 0 ≤ val (y * y) * val (y * y) := mul_self_nonneg _
    obtain ⟨g2, h2⟩ := mulA f2 f2 (by
      rw [abs_of_nonneg n0]; exact le_trans (by linarith only [b3, q2, t1]) (p2_le (by norm_num : 1 ≤ 900)))
    rw [abs_of_nonneg n0] at h2
    have h4 : |val (y * y * (y * y)) - Y ^ 4| ≤ 13 / 2 ^ 53 * |Y ^ 4| + 1 / 128 * (1 / 2 ^ 690) := by
      rw [abs_of_pos q0]
      have t := abs_sub_le (val (y * y * (y * y))) (val (y * y) * val (y * y)) (Y ^ 4)
      linarith only [t, h2, h3, b3, t2, q0, t0]
    rw [mul_one] at h1
    have u0 : (0 : ℝ) ≤ 1 / 128 * (1 / 2 ^ 690) := by positivity
    have u1 : (1 : ℝ) / 128 * (1 / 2 ^ 690) ≤ 1 / 100 := by have := (i2_le (by norm_num : 10 ≤ 690) : (1 : ℝ) / 2 ^ 690 ≤ _); linarith only [this]
    have h5 := mulE (rlt h1 u0) h4 (by norm_num) (by norm_num) (by norm_num) u0 u1 (by norm_num : |(1 : ℝ)| ≤ 1)
      (by rw [abs_of_pos q0]; exact q2) le_rfl
    rw [one_mul, abs_one, one_mul, abs_of_pos q0] at h5
    have c1 := (abs_le.1 h5).1
    have c2 := (abs_le.1 h5).2
    set U := val (f64w 0x3ff0000000000000 * f64w 0x3ff0000000000000) * val (y * y * (y * y))
    have c3 : |U| ≤ 2 * Y ^ 4 + 1 / 32 * (1 / 2 ^ 690) := abs_le.2 ⟨by linarith only [c1, q0, u0], by linarith only [c2, q0]⟩
    obtain ⟨g3, h6⟩ := mulA g1 g2 (c3.trans (le_trans (by linarith only [q2, u1]) (p2_le (by norm_num : 2 ≤ 900))))
    rw [e]
    refine ⟨g3, ?_⟩
    have t := abs_sub_le (val (f64w 0x3ff0000000000000 * f64w 0x3ff0000000000000 * (y * y * (y * y)))) U (Y ^ 4)
    linarith only [t, h6, h5, c3, t2, q0, u0]

/-- **The sum**: `W = H + PGΦ`. -/
theorem mix_ok (fma : Bool) {pn g h v : Binary64} (fp : Fin64 pn) (fg : Fin64 g) (fh : Fin64 h) (fv : Fin64 v) {P G H Φ e : ℝ} (P0 : 0 ≤ P) (P1 : P ≤ 1)
    (Φ0 : 0 ≤ Φ) (Φ1 : Φ ≤ 2 ^ 300) (hp : |val pn - P| ≤ 1 / 2 ^ 48 * P + 1 / 2 ^ 690) (hg : |val g - G| ≤ e) (hh : |val h - H| ≤ e)
    (g1 : |val g| ≤ 257) (h1 : |val h| ≤ 257) (hv : |val v + Φ| ≤ 1 / 2 ^ 37 * Φ + 1 / 2 ^ 42) :
    Fin64 (maM .nearest fma (pn * g) (-v) h) ∧
      |val (maM .nearest fma (pn * g) (-v) h) - (H + P * G * Φ)| ≤ e * (1 + P * Φ) + 1 / 2 ^ 28 * (P * Φ) + 1 / 2 ^ 33 := by
  have M0 := mul_nonneg P0 Φ0
  have i6 : (1 : ℝ) / 2 ^ 690 ≤ 1 / 2 ^ 380 := i2_le (by norm_num)
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 690 := i2_le (by norm_num)
  have i3 : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 80 := i2_le (by norm_num)
  have i19 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 80 := i2_le (by norm_num)
  have z3 : (0 : ℝ) < 1 / 2 ^ 380 := by positivity
  have p1 : |val pn| ≤ 101 / 100 * P + 1 / 2 ^ 690 := by
    have := abs_sub_abs_le_abs_sub (val pn) P
    rw [abs_of_nonneg P0] at this; linarith only [this, hp, P0]
  have m1 := mul_le_mul p1 g1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at m1
  obtain ⟨fq, eq⟩ := mulA fp fg (m1.trans (le_trans (by linarith only [P1, i6, i3]) (p2_le (by norm_num : 9 ≤ 900))))
  -- `d = val (pn * g) - P·g`
  have d1 : |val (pn * g) - P * val g| ≤ 1 / 2 ^ 39 * P + 1 / 2 ^ 680 := by
    have t := abs_sub_le (val (pn * g)) (val pn * val g) (P * val g)
    have m2 := mul_le_mul hp g1 (abs_nonneg _) (by positivity)
    rw [← abs_mul, sub_mul] at m2
    have : (1 : ℝ) / 2 ^ 690 = 1 / 1024 * (1 / 2 ^ 680) := by rw [show 690 = 10 + 680 by rfl, pow_add]; norm_num
    have z : (0 : ℝ) < 1 / 2 ^ 680 := by positivity
    linarith only [t, m2, eq, m1, i10, this, z, P0]
  have v1 : |val v| ≤ 101 / 100 * Φ + 1 / 2 ^ 42 := by
    have := abs_sub_abs_le_abs_sub (val v) (-Φ)
    rw [abs_neg, abs_of_nonneg Φ0, sub_neg_eq_add] at this; linarith only [this, hv, Φ0]
  have d2 := mul_le_mul d1 v1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at d2
  have t0 : (1 : ℝ) / 2 ^ 680 * Φ ≤ 1 / 2 ^ 380 := by
    refine (mul_le_mul_of_nonneg_left Φ1 (by positivity)).trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ 680 = 2 ^ 380 * 2 ^ 300 by rw [← pow_add]]; field_simp
  have i68 : (1 : ℝ) / 2 ^ 680 ≤ 1 / 2 ^ 380 := i2_le (by norm_num)
  have d3 : |(val (pn * g) - P * val g) * val v| ≤ 1 / 2 ^ 38 * (P * Φ) + 1 / 2 ^ 78 := by linarith only [d2, t0, i68, i3, P0, P1, M0]
  have d4 : |P * (val g * (val v + Φ))| ≤ 257 * (1 / 2 ^ 37 * (P * Φ) + 1 / 2 ^ 42) := by
    rw [abs_mul, abs_mul, abs_of_nonneg P0]
    have a := mul_le_mul_of_nonneg_left (mul_le_mul g1 hv (abs_nonneg _) (by norm_num)) P0
    linarith only [a, P1]
  have d5 : |P * ((val g - G) * Φ)| ≤ e * (P * Φ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg P0, abs_of_nonneg Φ0]
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg Φ0) P0
    linarith only [a]
  set X := val (pn * g) * val (-v)
  have hX : X = -(val (pn * g) * val v) := by simp only [X, val_neg fv]; ring
  have eX : |X - P * G * Φ| ≤ (e + 1 / 2 ^ 37 * 258) * (P * Φ) + 258 / 2 ^ 42 := by
    have t := abs_add_three (-((val (pn * g) - P * val g) * val v)) (-(P * (val g * (val v + Φ)))) (P * ((val g - G) * Φ))
    rw [abs_neg, abs_neg, show -((val (pn * g) - P * val g) * val v) + -(P * (val g * (val v + Φ))) + P * ((val g - G) * Φ) = X - P * G * Φ by rw [hX]; ring] at t
    linarith only [t, d3, d4, d5, M0]
  have aX : |X| ≤ 260 * (P * Φ) + 1 := by
    have t := abs_add_three (-((val (pn * g) - P * val g) * val v)) (-(P * (val g * (val v + Φ)))) (P * (val g * Φ))
    rw [abs_neg, abs_neg, show -((val (pn * g) - P * val g) * val v) + -(P * (val g * (val v + Φ))) + P * (val g * Φ) = X by rw [hX]; ring] at t
    have : |P * (val g * Φ)| ≤ 257 * (P * Φ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg P0, abs_of_nonneg Φ0]
      have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g1 Φ0) P0
      linarith only [a]
    linarith only [t, d3, d4, this, M0]
  have M1 : P * Φ ≤ 2 ^ 300 := (mul_le_of_le_one_left Φ0 P1).trans Φ1
  obtain ⟨f, em⟩ := mas_ok fma fq (neg_fin fv) fh (aX.trans (by
      have a : (2 : ℝ) ^ 310 = 1024 * 2 ^ 300 := by rw [show 310 = 10 + 300 by rfl, pow_add]; norm_num
      have b : (1 : ℝ) ≤ 2 ^ 300 := one_le_pow₀ (by norm_num)
      exact le_trans (by linarith only [M1, a, b]) (p2_le (by norm_num : 310 ≤ 900))))
    (h1.trans (le_trans (by norm_num) (p2_le (by norm_num : 9 ≤ 900))))
  refine ⟨f, ?_⟩
  set r := val (maM .nearest fma (pn * g) (-v) h)
  change |r - (X + val h)| ≤ _ * (|X| + |X + val h|) + _ at em
  have t1 := abs_add_le X (val h)
  have t2 := abs_add_three (r - (X + val h)) (X - P * G * Φ) (val h - H)
  rw [show r - (X + val h) + (X - P * G * Φ) + (val h - H) = r - (H + P * G * Φ) by ring] at t2
  linarith only [em, t1, t2, eX, aX, hh, h1, i19, M0]

end Mathri.Special.BesselV.F32
