/-
`e1F` against `e^z - 1`, relatively (`e1_ok`), and the logarithm of `x/2` as the binary32 `jv` and `yv` take it (`sl_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.FnRest
public import Mathri.Special.BesselJV.F32.Num
import Mathri.Special.BesselJV.F32.Rug
import Mathri.Special.BesselV.F32.EmSpec
import Mathri.Special.BesselV.F32.ExSpec
import Mathri.Special.BesselV.F32.LnSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.Special.BesselV.F32.Rnd
import Mathri.F64.Exact
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

theorem big9 : (2 : ℝ) ^ 900 ≤ 2 ^ (1023 : ℤ) := by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact p2_le (by norm_num)

theorem rnd_err (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have e := roundAt_err z
  have h : η ≤ 1 / 2 ^ 1000 := by
    rw [show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]; exact i2_le (by norm_num)
  rw [u_eq] at e
  exact e.trans (by norm_num at h ⊢)

theorem subA {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 900) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ 1 / 2 ^ 53 * |val a - val b| + 1 / 2 ^ 1000 := by
  have f := sub_fin fa fb (h.trans big9)
  exact ⟨f, by rw [sub_val f]; exact rnd_err _⟩

theorem divA {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (b0 : val b ≠ 0) (h : |val a / val b| ≤ 2 ^ 900) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤ 1 / 2 ^ 53 * |val a / val b| + 1 / 2 ^ 1000 := by
  have f := div_fin fa fb b0 (h.trans big9)
  exact ⟨f, by rw [div_val fb f]; exact rnd_err _⟩

private theorem small_exp {r : ℝ} (hr : |r| ≤ 11 / 1000) : 1 / 2 * |r| ≤ |Real.exp r - 1| ∧ |Real.exp r - 1| ≤ 3 / 2 * |r| := by
  have h := Real.abs_exp_sub_one_sub_id_le (hr.trans (by norm_num))
  have q := mul_le_mul_of_nonneg_right hr (abs_nonneg r)
  rw [← sq, sq_abs] at q
  have a := abs_sub_abs_le_abs_sub r (Real.exp r - 1)
  have b := abs_sub_abs_le_abs_sub (Real.exp r - 1) r
  rw [abs_sub_comm r _] at a
  constructor <;> linarith only [h, q, a, b, abs_nonneg r]

private theorem big_exp {z : ℝ} (hz : 1 / 100 ≤ |z|) : 99 / 10000 * Real.exp z ≤ |Real.exp z - 1| ∧ 99 / 10000 ≤ |Real.exp z - 1| := by
  have key : ∀ u : ℝ, 1 / 100 ≤ u → 99 / 10000 * Real.exp u ≤ Real.exp u - 1 := fun u hu => by
    have a := Real.add_one_le_exp u
    have := mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 9901 / 10000)
    linarith only [this, hu]
  have p := Real.exp_pos z
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h] at hz
    have k := key z hz
    have l := Real.add_one_le_exp z
    rw [abs_of_nonneg (by linarith only [k, p])]
    exact ⟨k, by linarith only [l, hz]⟩
  · rw [abs_of_nonpos h] at hz
    have k := key (-z) hz
    have m := mul_le_mul_of_nonneg_right k p.le
    rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at m
    have l : Real.exp z ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos (by linarith only [l])]
    constructor <;> linarith only [m, l]

private theorem e_600 {z : ℝ} (hz : |z| ≤ 400) : Real.exp z ≤ 2 ^ 600 := by
  have l := Real.log_two_gt_d9
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 600), Real.log_pow, Real.exp_le_exp]; push_cast; linarith only [l, (abs_le.1 hz).2]

/-- **`e1F`.** -/
theorem e1_ok (fma : Bool) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 400) :
    Fin64 (e1F fma z) ∧ |val (e1F fma z) - (Real.exp (val z) - 1)| ≤ 1 / 2 ^ 37 * |Real.exp (val z) - 1| + 1 / 2 ^ 800 := by
  obtain ⟨fs, fr, r1, s0, es, hc⟩ := exS_ok fz (hz.trans (by norm_num))
  obtain ⟨fq, q1, eq⟩ := exQ_ok fma fr r1
  obtain ⟨f1, v1⟩ := w1
  have E0 := Real.exp_pos (val z)
  have E6 := e_600 hz
  have i8 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := i2_le (by norm_num)
  obtain ⟨u0, u1⟩ := small_exp r1
  rw [e1F]
  generalize exS z = s at *
  generalize exR z = r at *
  generalize exQ fma r = q at *
  have o := roundAt_of_onGrid onGrid_one
  rcases hc with ⟨hs, hr⟩ | hz1
  · -- `s = 1`
    rw [hs, one_mul] at es
    obtain ⟨g1, a1⟩ := mulA fs fr (by rw [hs, one_mul]; exact r1.trans (le_trans (by norm_num) (p2_le (by norm_num : 0 ≤ 900))))
    obtain ⟨g2, v2⟩ := sub_ok fs f1 (by rw [hs, v1, sub_self, abs_zero]; positivity)
    rw [hs, v1, sub_self, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))] at v2
    rw [hs, one_mul] at a1
    have m0 : |val (s * r)| ≤ 101 / 100 * |val r| + 1 / 2 ^ 1000 := by
      have := abs_sub_abs_le_abs_sub (val (s * r)) (val r)
      norm_num at a1 ⊢; linarith only [this, a1, abs_nonneg (val r)]
    have m1 : |val (s * r) * val q| ≤ 12 / 10 * |val r| + 1 / 2 ^ 900 := by
      rw [abs_mul]
      refine (mul_le_mul m0 q1 (abs_nonneg _) (by positivity)).trans ?_
      have : (2 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by
        rw [show (2 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 999 by rw [pow_succ (2 : ℝ) 999]; field_simp]; exact i2_le (by norm_num)
      rw [div_eq_mul_one_div] at this
      linarith only [this, abs_nonneg (val r), (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)]
    have i87 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 870 := i2_le (by norm_num)
    obtain ⟨g3, a3⟩ := mar_ok fma g1 fq g2 (M := 12 / 10 * |val r| + 1 / 2 ^ 870) (by rw [v2, abs_zero]; linarith only [m1, i87])
      (by linarith only [abs_nonneg (val r)]) (le_trans (by
        have : (1 : ℝ) / 2 ^ 870 ≤ 1 := (i2_le (Nat.zero_le _)).trans (by norm_num)
        linarith only [r1, this]) (p2_le (by norm_num : 2 ≤ 900)))
    refine ⟨g3, ?_⟩
    rw [v2, add_zero] at a3
    rw [← hr]
    have a4 : |val (s * r) * val q - val r * val q| ≤ 11 / 10 * (1 / 2 ^ 53 * |val r| + 1 / 2 ^ 1000) := by
      rw [← sub_mul, abs_mul]; exact (mul_le_mul a1 q1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have t1 := abs_sub_le (val (maM .nearest fma (s * r) q (s - f64w 0x3ff0000000000000))) (val (s * r) * val q) (Real.exp (val r) - 1)
    have t2 := abs_sub_le (val (s * r) * val q) (val r * val q) (Real.exp (val r) - 1)
    have j1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 802 := i2_le (by norm_num)
    have j2 : (1 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 802 := i2_le (by norm_num)
    have j3 : (1 : ℝ) / 2 ^ 800 = 4 * (1 / 2 ^ 802) := by rw [show (2 : ℝ) ^ 802 = 2 ^ 800 * 4 by rw [pow_add _ 800 2]; norm_num]; field_simp
    rw [j3]
    generalize (1 : ℝ) / 2 ^ 1000 = e1 at *
    generalize (1 : ℝ) / 2 ^ 870 = e2 at *
    have e0 : 0 ≤ (1 : ℝ) / 2 ^ 802 := by positivity
    generalize (1 : ℝ) / 2 ^ 802 = e3 at *
    norm_num [-abs_mul] at a3 a4 eq ⊢
    linarith only [t1, t2, a3, a4, eq, u0, j1, j2, e0, abs_nonneg (val r)]
  · obtain ⟨b1, b2⟩ := big_exp hz1
    -- `s` against `e^z`
    have s1 : val s ≤ 102 / 100 * Real.exp (val z) := by
      have l := Real.add_one_le_exp (val r)
      have := mul_le_mul_of_nonneg_left (show 989 / 1000 ≤ Real.exp (val r) by linarith only [l, (abs_le.1 r1).1]) s0.le
      have := (abs_le.1 es).2
      norm_num at this ⊢; linarith only [this, ‹val s * (989 / 1000) ≤ val s * Real.exp (val r)›, E0]
    have sr : |val s * val r| ≤ 11 / 1000 * val s := by rw [abs_mul, abs_of_pos s0]; linarith only [mul_le_mul_of_nonneg_left r1 s0.le]
    have p9 : (2 : ℝ) ^ 601 = 2 * 2 ^ 600 := by rw [pow_succ]; ring
    have P1 : (1 : ℝ) ≤ 2 ^ 600 := one_le_pow₀ (by norm_num)
    obtain ⟨g1, a1⟩ := mulA fs fr (sr.trans (le_trans (by linarith only [s1, E6, E0, P1, p9]) (p2_le (by norm_num : 601 ≤ 900))))
    obtain ⟨g2, v2⟩ := subA fs f1 (by rw [v1, abs_le]; have := p2_le (by norm_num : 601 ≤ 900); constructor <;> linarith only [s1, E6, p9, P1, E0, s0, this])
    rw [v1] at v2
    have i9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := i2_le (by norm_num)
    have m0 : |val (s * r) * val q| ≤ 13 / 1000 * val s + 1 / 2 ^ 70 := by
      rw [abs_mul]
      have := abs_sub_abs_le_abs_sub (val (s * r)) (val s * val r)
      have w : |val (s * r)| ≤ 1101 / 100000 * val s + 1 / 2 ^ 80 := by norm_num [-abs_mul] at a1 i8 i9 ⊢; linarith only [this, a1, sr, i8, i9, s0]
      refine (mul_le_mul w q1 (abs_nonneg _) (by positivity)).trans ?_
      norm_num; linarith only [s0]
    have m2 : |val (s - f64w 0x3ff0000000000000)| ≤ 1001 / 1000 * (val s + 1) := by
      have := abs_sub_abs_le_abs_sub (val (s - f64w 0x3ff0000000000000)) (val s - 1)
      have k : |val s - 1| ≤ val s + 1 := by rw [abs_le]; constructor <;> linarith only [s0]
      norm_num at v2 i8 i9 ⊢; linarith only [this, k, v2, s0, i8, i9]
    obtain ⟨g3, a3⟩ := mar_ok fma g1 fq g2 (M := 11 / 10 * (val s + 1)) (by norm_num [-abs_mul] at m0 m2 ⊢; linarith only [m0, m2, s0])
      (le_trans (i2_le (Nat.zero_le 870)) (by norm_num; linarith only [s0])) (le_trans (by linarith only [s1, E6, E0, P1, p9]) (p2_le (by norm_num : 602 ≤ 900)))
    refine ⟨g3, ?_⟩
    have a4 : |val (s * r) * val q - val s * (Real.exp (val r) - 1)| ≤ 2 / 2 ^ 46 * val s + 1 / 2 ^ 70 := by
      have h1 : |(val (s * r) - val s * val r) * val q| ≤ 11 / 10 * (1 / 2 ^ 53 * (11 / 1000 * val s) + 1 / 2 ^ 80) := by
        rw [abs_mul]
        refine (mul_le_mul (a1.trans (add_le_add (mul_le_mul_of_nonneg_left sr (by positivity)) (i8.trans i9))) q1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      have h2 : |val s * (val r * val q - (Real.exp (val r) - 1))| ≤ val s * (1 / 2 ^ 40 * (11 / 1000)) := by
        rw [abs_mul, abs_of_pos s0]; exact mul_le_mul_of_nonneg_left (eq.trans (mul_le_mul_of_nonneg_left r1 (by positivity))) s0.le
      rw [show val (s * r) * val q - val s * (Real.exp (val r) - 1) = (val (s * r) - val s * val r) * val q + val s * (val r * val q - (Real.exp (val r) - 1)) by ring]
      refine (abs_add_le _ _).trans ?_
      norm_num [-abs_mul] at h1 h2 ⊢; linarith only [h1, h2, s0]
    have t1 := abs_sub_le (val (maM .nearest fma (s * r) q (s - f64w 0x3ff0000000000000))) (val (s * r) * val q + val (s - f64w 0x3ff0000000000000)) (Real.exp (val z) - 1)
    have t2 : |val (s * r) * val q + val (s - f64w 0x3ff0000000000000) - (Real.exp (val z) - 1)| ≤ |val (s * r) * val q - val s * (Real.exp (val r) - 1)| +
        |val (s - f64w 0x3ff0000000000000) - (val s - 1)| + |val s * Real.exp (val r) - Real.exp (val z)| := by
      rw [show val (s * r) * val q + val (s - f64w 0x3ff0000000000000) - (Real.exp (val z) - 1) = (val (s * r) * val q - val s * (Real.exp (val r) - 1)) +
        (val (s - f64w 0x3ff0000000000000) - (val s - 1)) + (val s * Real.exp (val r) - Real.exp (val z)) by ring]
      exact abs_add_three _ _ _
    have e0 : 0 ≤ (1 : ℝ) / 2 ^ 800 := by positivity
    generalize (1 : ℝ) / 2 ^ 800 = e3 at *
    have k : |val s - 1| ≤ val s + 1 := by rw [abs_le]; constructor <;> linarith only [s0]
    have i7 := i8.trans i9
    generalize (1 : ℝ) / 2 ^ 1000 = e4 at *
    norm_num [-abs_mul] at a3 a4 v2 es i7 ⊢
    linarith only [t1, t2, a3, a4, v2, es, b1, b2, s1, e0, E0, k, i7]

/-- `log(x/2)`. -/
theorem sl_ok (fma : Bool) {x : Binary64} (fx : Fin64 x) (x0 : 1 / 2 ^ 149 ≤ val x) (x2 : val x ≤ 16) : Fin64 (slF fma x) ∧
    Real.log (val x / 2) ≤ 21 / 10 ∧ -104 ≤ Real.log (val x / 2) ∧
      |val (slF fma x) - Real.log (val x / 2)| ≤ (23 / 20 + 1001 / 1000 * |Real.log (val x / 2)|) / 2 ^ 53 := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨fh, vh⟩ := wq_ok (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  have vh : val (f64w 0x3fe0000000000000) = 1 / 2 := by rw [vh]; norm_num
  have g : OnGrid (val x / 2) := onGrid_half (onGrid_val fx) (by
    rw [abs_of_pos xp, show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
    exact (i2_le (by norm_num)).trans x0)
  obtain ⟨f, v⟩ : Fin64 (x * f64w 0x3fe0000000000000) ∧ val (x * f64w 0x3fe0000000000000) = val x / 2 := by
    obtain ⟨f, v⟩ := mul_ok fx fh (by rw [vh, abs_of_pos (by positivity)]; exact le_trans (by linarith only [x2]) (by norm_num : (8 : ℝ) ≤ _))
    exact ⟨f, by rw [v, vh, mul_one_div, roundAt_of_onGrid g]⟩
  have t0 : 1 / 2 ^ 150 ≤ val x / 2 := by
    rw [show (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 149 / 2 by rw [div_div, ← pow_succ]]; linarith only [x0]
  obtain ⟨fl, el⟩ := lnV_ok fma f (by
    rw [v, show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
    exact (i2_le (by norm_num)).trans t0)
  rw [v] at el
  have l2 := Real.log_two_lt_d9
  refine ⟨fl, ?_, ?_, el.trans (by norm_num)⟩
  · have := Real.log_le_log (by positivity) (by linarith only [x2] : val x / 2 ≤ 2 ^ 3)
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, l2]
  · have := Real.log_le_log (by positivity) t0
    rw [one_div, Real.log_inv, Real.log_pow] at this; push_cast at this; linarith only [this, l2]

end Mathri.Special.BesselJV.F32
