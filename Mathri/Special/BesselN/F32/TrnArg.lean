/-
The computed arguments of the transition region against `S = (x² - n²)·q²` and `q`, `q³·n² = 1`: `q` (`q2_ok`), the number of the cell with the
place (`tc_ok`), `u = 12.5·q - 1` (`u_ok`), and the last products (`res_ok`).
-/
module

public import Mathri.Special.BesselN.F32.TrnFn
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.Special.BesselN.Edge
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

theorem q2_ok {c : Binary64} (fc : Fin64 c) {q : ℝ} (hq : 0 < q) (q1 : q ≤ 4 / 25) (q0 : 1 / 2700000 ≤ q) (h : |val c - √q| ≤ 19 / 10 ^ 12 * √q) :
    Fin64 (c * c) ∧ |val (c * c) - q| ≤ 39 / 10 ^ 12 * q := by
  have s0 := Real.sqrt_pos.2 hq
  have s2 := Real.mul_self_sqrt hq.le
  have a : |val c * val c - q| ≤ 382 / 10 ^ 13 * q := by
    have k : |val c + √q| ≤ 201 / 100 * √q := by
      have := abs_add_le (val c - √q) (2 * √q)
      rw [show val c - √q + 2 * √q = val c + √q by ring, abs_of_pos (by positivity : 0 < 2 * √q)] at this
      norm_num at h; linarith only [this, h, s0]
    have m := mul_le_mul h k (abs_nonneg _) (by positivity)
    rw [← abs_mul, show (val c - √q) * (val c + √q) = val c * val c - √q * √q by ring, s2,
      show 19 / 10 ^ 12 * √q * (201 / 100 * √q) = 19 / 10 ^ 12 * (201 / 100) * (√q * √q) by ring, s2] at m
    norm_num [-abs_mul] at m ⊢; linarith only [m, hq]
  have b : |val c * val c| ≤ 2 * q := by
    have := abs_sub_abs_le_abs_sub (val c * val c) q
    rw [abs_of_pos hq] at this
    norm_num [-abs_mul] at a; linarith only [this, a, hq]
  obtain ⟨f, v⟩ := mul_ok fc fc (b.trans (by linarith only [q1] : 2 * q ≤ 1) |>.trans (by norm_num))
  refine ⟨f, ?_⟩
  have r := rn_err (val c * val c)
  rw [v]
  refine (abs_sub_le _ (val c * val c) q).trans ?_
  norm_num [-abs_mul] at a r ⊢; linarith only [a, b, r, q0]

theorem tc_ok (fma : Bool) {s w wA wB : Binary64} (fs : Fin64 s) (fw : Fin64 w) (fA : Fin64 wA) (fB : Fin64 wB) {X q S A B : ℝ}
    (hs : Rl (val s) X (304 / 100)) (hw : |val w - q| ≤ 39 / 10 ^ 12 * q) (hq : 0 < q) (q1 : q ≤ 4 / 25) (q0 : 1 / 2700000 ≤ q) (hS : X * q * q = S)
    (S5 : |S| ≤ 93 / 20) (vA : |val wA - A| ≤ 1 / 10 ^ 15) (vB : |val wB - B| ≤ 1 / 10 ^ 15) (A0 : 1 / 2 ≤ A) (A1 : A ≤ 10 / 9) (B0 : 0 ≤ B) (B1 : B ≤ 3) :
    Fin64 (maM .nearest fma (s * w) (w * wA) wB) ∧ |val (maM .nearest fma (s * w) (w * wA) wB) - (A * S + B)| ≤ A * (4 / 10 ^ 10) := by
  have w0 : 0 < val w := by
    have := (abs_le.1 hw).1; norm_num at this; linarith only [this, hq]
  have w1 : val w ≤ 1001 / 1000 * q := by
    have := (abs_le.1 hw).2; norm_num at this; linarith only [this, hq]
  set α := X * q with hα
  have α1 : |α| * q ≤ 93 / 20 := by have := abs_mul α q; rw [abs_of_pos hq, hS] at this; rw [← this]; exact S5
  have αb : |α| ≤ 2 ^ 24 := by
    have := mul_le_mul_of_nonneg_left q0 (abs_nonneg α); norm_num; linarith only [this, α1]
  have αe : |α| = |X| * q := by rw [hα, abs_mul, abs_of_pos hq]
  rw [Rl] at hs
  -- `s·w`
  have a1 : |val s * val w - α| ≤ 3901 / 10 ^ 14 * |α| := by
    rw [show val s * val w - α = (val s - X) * val w + X * (val w - q) by rw [hα]; ring, αe]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos w0]
    have m1 := mul_le_mul hs w1 w0.le (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hw (abs_nonneg X)
    have p : 0 ≤ |X| * q := by positivity
    norm_num at m1 m2 ⊢; linarith only [m1, m2, p]
  have α0 := abs_nonneg α
  have b1 : |val s * val w| ≤ 2 * |α| := by
    have := abs_sub_abs_le_abs_sub (val s * val w) α
    norm_num [-abs_mul] at a1; linarith only [this, a1, α0]
  obtain ⟨f1, v1⟩ := mul_ok fs fw (b1.trans (by norm_num at αb ⊢; linarith only [αb]))
  have r1 := rn_err (val s * val w)
  rw [← v1] at r1
  have c1 : |val (s * w) - α| ≤ 3902 / 10 ^ 14 * |α| + 1 / 2 ^ 200 := by
    refine (abs_sub_le _ (val s * val w) α).trans ?_
    norm_num [-abs_mul] at a1 r1 ⊢; linarith only [a1, r1, b1, α0]
  -- `w·A`
  have qA : 1 / 2 * q ≤ q * A := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left A0 hq.le
  have a2 : |val w * val wA - q * A| ≤ 3901 / 10 ^ 14 * (q * A) := by
    rw [show val w * val wA - q * A = val w * (val wA - A) + (val w - q) * A by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos w0, abs_of_pos (by linarith only [A0] : 0 < A)]
    have m1 := mul_le_mul w1 vA (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right hw (by linarith only [A0] : 0 ≤ A)
    norm_num at m1 m2 ⊢; linarith only [m1, m2, qA, hq]
  have qA0 : 0 < q * A := by linarith only [qA, hq]
  have qA1 : q * A ≤ 1 := (mul_le_mul q1 A1 (by linarith only [A0]) (by norm_num)).trans (by norm_num)
  have b2 : |val w * val wA| ≤ 1001 / 1000 * (q * A) := by
    have := abs_sub_abs_le_abs_sub (val w * val wA) (q * A)
    rw [abs_of_pos qA0] at this
    norm_num [-abs_mul] at a2; linarith only [this, a2, qA0]
  obtain ⟨f2, v2⟩ := mul_ok fw fA (b2.trans (by norm_num; linarith only [qA1]))
  have r2 := rn_err (val w * val wA)
  rw [← v2] at r2
  have c2 : |val (w * wA) - q * A| ≤ 3902 / 10 ^ 14 * (q * A) := by
    refine (abs_sub_le _ (val w * val wA) _).trans ?_
    norm_num [-abs_mul] at a2 r2 ⊢; linarith only [a2, r2, b2, qA0, qA, q0]
  have d2 : |val (w * wA)| ≤ 1001 / 1000 * (q * A) := by
    have := abs_sub_abs_le_abs_sub (val (w * wA)) (q * A)
    rw [abs_of_pos qA0] at this
    norm_num at c2; linarith only [this, c2, qA0]
  have e : |val (s * w) * val (w * wA) - A * S| ≤ A * (37 / 10 ^ 11) := by
    rw [show val (s * w) * val (w * wA) - A * S = (val (s * w) - α) * val (w * wA) + α * (val (w * wA) - q * A) by rw [← hS]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul c1 d2 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left c2 α0
    have m3 := mul_le_mul_of_nonneg_right α1 (by linarith only [A0] : 0 ≤ A)
    norm_num at m1 m2 ⊢; linarith only [m1, m2, m3, qA1, A0]
  have M : |val (s * w) * val (w * wA)| + |val wB| ≤ 9 := by
    have t1 := abs_sub_abs_le_abs_sub (val (s * w) * val (w * wA)) (A * S)
    have t2 := abs_sub_abs_le_abs_sub (val wB) B
    have t3 : |A * S| ≤ 10 / 9 * (93 / 20) := by
      rw [abs_mul, abs_of_pos (by linarith only [A0] : 0 < A)]; exact mul_le_mul A1 S5 (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg B0] at t2
    norm_num [-abs_mul] at e vB t3; linarith only [t1, t2, t3, e, vB, B1, A1]
  obtain ⟨f, v⟩ := ma_ok fma f1 f2 fB M (by norm_num)
  refine ⟨f, ?_⟩
  refine (abs_sub_le _ (val (s * w) * val (w * wA) + val wB) _).trans ?_
  have t : |val (s * w) * val (w * wA) + val wB - (A * S + B)| ≤ A * (37 / 10 ^ 11) + 1 / 10 ^ 15 := by
    rw [show val (s * w) * val (w * wA) + val wB - (A * S + B) = (val (s * w) * val (w * wA) - A * S) + (val wB - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add e vB)
  norm_num [-abs_mul] at v t ⊢; linarith only [v, t, A0]

theorem u_ok (fma : Bool) {w : Binary64} (fw : Fin64 w) {q : ℝ} (hq : 0 < q) (q1 : q ≤ 197 / 1250) (q0 : 1 / 2700000 ≤ q)
    (hw : |val w - q| ≤ 39 / 10 ^ 12 * q) :
    let u := maM .nearest fma w (f64w 0x4029000000000000) (f64w 0xbff0000000000000)
    Fin64 u ∧ |val u| ≤ 1 ∧ |val u - (2 * (25 / 4 * q) - 1)| ≤ 1 / 2 ^ 33 := by
  intro u
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x4029000000000000) (q := 25 / 2) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  change Fin64 (f64w _) at f1 f2
  change val (f64w _) = _ at v1 v2
  push_cast at v1 v2
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  have w0 : 0 < val w := by norm_num at h1; linarith only [h1, hq]
  obtain ⟨f, v⟩ := ma_ok fma fw f1 f2 (M := 4) (by
    rw [v1, v2, abs_of_pos (by positivity)]; norm_num at h2 ⊢; linarith only [h2, q1]) (by norm_num)
  rw [v1, v2] at v
  change |val u - _| ≤ _ at v
  refine ⟨f, ?_, ?_⟩
  · rw [abs_le] at v ⊢; norm_num at h1 h2 v ⊢; constructor <;> linarith only [h1, h2, v.1, v.2, q1, q0]
  · rw [abs_le] at v ⊢; norm_num at h1 h2 v ⊢; constructor <;> linarith only [h1, h2, v.1, v.2, q1, q0]

private theorem k0_near : Fin64 (f64w 0x3fe15f5e5f4d07e4) ∧ |val (f64w 0x3fe15f5e5f4d07e4) - K0| ≤ 1 / 10 ^ 15 * K0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe15f5e5f4d07e4) (q := 0x115f5e5f4d07e4 / 2 ^ 53) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [f64w, v]
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have p0 := Real.pi_pos
  have k0 := K0_pos
  have k2 : K0 ^ 2 * Real.pi = 25 / 27 := by
    rw [K0, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; field_simp; norm_num
  have lo : (0x115f5e5f4d07e4 / 2 ^ 53 : ℝ) * (1 - 9 / 10 ^ 16) ≤ K0 := by
    by_contra hc
    have a := pow_le_pow_left₀ k0.le (not_le.1 hc).le 2
    have b := mul_le_mul a p2.le p0.le (by positivity)
    rw [k2] at b; norm_num at b
  have hi : K0 ≤ (0x115f5e5f4d07e4 / 2 ^ 53 : ℝ) * (1 + 9 / 10 ^ 16) := by
    by_contra hc
    have a := pow_le_pow_left₀ (by positivity) (not_le.1 hc).le 2
    have b := mul_le_mul a p1.le (by norm_num) (by positivity)
    rw [k2] at b; norm_num at b
  push_cast
  rw [abs_le]
  norm_num at lo hi ⊢; constructor <;> linarith only [lo, hi]

/-- The result from the polynomial `p`. -/
theorem res_ok {c p : Binary64} (fc : Fin64 c) (fp : Fin64 p) (hp : |val p| ≤ 100) {q : ℝ} (hq : 0 < q) (q1 : q ≤ 4 / 25) (q0 : 1 / 2700000 ≤ q)
    (h : |val c - √q| ≤ 19 / 10 ^ 12 * √q) :
    Fin64 (c * f64w 0x3fe15f5e5f4d07e4 * p) ∧
      |val (c * f64w 0x3fe15f5e5f4d07e4 * p) - K0 * √q * val p| ≤ K0 * √q * (|val p| / 2 ^ 35 + 1 / 2 ^ 100) := by
  obtain ⟨fk, ek⟩ := k0_near
  generalize f64w 0x3fe15f5e5f4d07e4 = k at *
  have K1 := K0_pos
  have s0 := Real.sqrt_pos.2 hq
  have sl : 1 / 2000 ≤ √q := Real.le_sqrt_of_sq_le (by norm_num; linarith only [q0])
  have sh : √q ≤ 1 := by rw [Real.sqrt_le_left zero_le_one]; linarith only [q1]
  have K2 : 1 / 2 ≤ K0 ∧ K0 ≤ 1 := by
    have k2 : K0 ^ 2 * Real.pi = 25 / 27 := by
      rw [K0, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; field_simp; norm_num
    have p1 := Real.pi_gt_three
    have p2 := Real.pi_lt_d2
    constructor
    · by_contra hc
      have b := mul_le_mul (pow_le_pow_left₀ K1.le (not_le.1 hc).le 2) p2.le Real.pi_pos.le (by positivity)
      rw [k2] at b; norm_num at b
    · by_contra hc
      have b := mul_le_mul (pow_le_pow_left₀ (by norm_num) (not_le.1 hc).le 2) p1.le (by norm_num) (by positivity)
      rw [k2] at b; norm_num at b
  set C := K0 * √q with hC
  have C0 : 0 < C := by positivity
  have C1 : C ≤ 1 := (mul_le_mul K2.2 sh s0.le (by norm_num)).trans (by norm_num)
  have Cl : 1 / 4000 ≤ C := (by norm_num : (1 : ℝ) / 4000 = 1 / 2 * (1 / 2000)).trans_le (mul_le_mul K2.1 sl (by norm_num) K1.le)
  have a1 : |val c * val k - C| ≤ 191 / 10 ^ 13 * C := by
    rw [show val c * val k - C = (val c - √q) * val k + √q * (val k - K0) by rw [hC]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos s0]
    have kb : |val k| ≤ 1001 / 1000 * K0 := by
      have := abs_sub_abs_le_abs_sub (val k) K0
      rw [abs_of_pos K1] at this; norm_num at ek; linarith only [this, ek, K1]
    have m1 := mul_le_mul h kb (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left ek s0.le
    norm_num at m1 m2 ⊢; linarith only [m1, m2, C0, hC]
  have b1 : |val c * val k| ≤ 2 * C := by
    have := abs_sub_abs_le_abs_sub (val c * val k) C
    rw [abs_of_pos C0] at this
    norm_num [-abs_mul] at a1; linarith only [this, a1, C0]
  obtain ⟨f1, v1⟩ := mul_ok fc fk (b1.trans (by norm_num; linarith only [C1]))
  have r1 := rn_err (val c * val k)
  rw [← v1] at r1
  have c1 : |val (c * k) - C| ≤ 192 / 10 ^ 13 * C := by
    refine (abs_sub_le _ (val c * val k) C).trans ?_
    norm_num [-abs_mul] at a1 r1 ⊢; linarith only [a1, r1, b1, Cl]
  have b2 : |val (c * k)| ≤ 2 * C := by
    have := abs_sub_abs_le_abs_sub (val (c * k)) C
    rw [abs_of_pos C0] at this
    norm_num at c1; linarith only [this, c1, C0]
  have P0 := abs_nonneg (val p)
  have CP : 0 ≤ C * |val p| := by positivity
  have b3 : |val (c * k) * val p| ≤ 2 * (C * |val p|) := by
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right b2 P0
  have CP1 : C * |val p| ≤ 100 := (mul_le_mul C1 hp P0 zero_le_one).trans (by norm_num)
  obtain ⟨f2, v2⟩ := mul_ok f1 fp (b3.trans (by norm_num; linarith only [CP1]))
  have r2 := rn_err (val (c * k) * val p)
  rw [← v2] at r2
  refine ⟨f2, (abs_sub_le _ (val (c * k) * val p) _).trans ?_⟩
  have e : |val (c * k) * val p - C * val p| ≤ 192 / 10 ^ 13 * (C * |val p|) := by
    rw [← sub_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right c1 P0
  norm_num [-abs_mul] at r2 e ⊢; linarith only [r2, e, b3, Cl, CP]

end Mathri.Special.BesselN.F32
