/-
The product of two pairs (`pMul`, with an FMA and without) and Temme's sum `q·v ± S·g` of two such products (`pSum`).
-/
module

public import Mathri.Special.GammaInc.ExpA
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(x + xe)·(y + ye)`. -/
def pMul (b : Bool) (x xe y ye : Binary64) : Binary64 × Binary64 := (x * y, mulE b x y (x * y) + x * ye + xe * y)

/-- The numbers a pair may stand for. -/
def Wide (X : ℝ) : Prop := 1 / 2 ^ 400 ≤ |X| ∧ |X| ≤ 2 ^ 400

/-- A pair within `A` of `X`. -/
structure PNear (x xe : Binary64) (X A : ℝ) : Prop where
  fin : Fin64 x
  fin' : Fin64 xe
  small : |val xe| ≤ 1 / 2 ^ 49 * |X|
  near : |val x + val xe - X| ≤ A

theorem PNear.hi {x xe : Binary64} {X A : ℝ} (h : PNear x xe X A) (hA : A ≤ 1 / 2 ^ 50 * |X|) : |val x - X| ≤ 3 / 2 ^ 50 * |X| := by
  have := abs_sub (val x + val xe - X) (val xe)
  rw [show val x + val xe - X - val xe = val x - X by ring] at this
  linarith only [this, h.small, h.near, hA]

private theorem near_abs {x X c : ℝ} (h : |x - X| ≤ c * |X|) : (1 - c) * |X| ≤ |x| ∧ |x| ≤ (1 + c) * |X| := by
  have a := abs_sub_abs_le_abs_sub X x
  have b := abs_sub_abs_le_abs_sub x X
  rw [abs_sub_comm X] at a
  constructor <;> linarith only [a, b, h]

/-- **The product**, one of the factors down to `2^-480`, the second word of `X` a little larger. -/
theorem pMul_low' (b : Bool) {x xe y ye : Binary64} {X Y A B : ℝ} (fx : Fin64 x) (fe : Fin64 xe) (sx : |val xe| ≤ 5 / 4 / 2 ^ 49 * |X|)
    (nx : |val x + val xe - X| ≤ A) (hy : PNear y ye Y B) (wx : 1 / 2 ^ 480 ≤ |X| ∧ |X| ≤ 2 ^ 400)
    (wy : 1 / 2 ^ 480 ≤ |Y| ∧ |Y| ≤ 2 ^ 400) (Pl : 1 / 2 ^ 800 ≤ |X| * |Y|)
    (hA : A ≤ 1 / 2 ^ 50 * |X|) (hB : B ≤ 1 / 2 ^ 50 * |Y|) :
    Fin64 (pMul b x xe y ye).1 ∧ Fin64 (pMul b x xe y ye).2 ∧ |val (pMul b x xe y ye).1 - X * Y| ≤ 7 / 2 ^ 50 * |X * Y| ∧
      |val (pMul b x xe y ye).2| ≤ 5 / 2 ^ 49 * |X * Y| ∧
      |val (pMul b x xe y ye).1 + val (pMul b x xe y ye).2 - X * Y| ≤ A * |Y| + B * |X| + 1 / 2 ^ 94 * |X * Y| := by
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) wx.1
  have Y0 : 0 < |Y| := lt_of_lt_of_le (by positivity) wy.1
  obtain ⟨x1, x2⟩ := near_abs (x := val x) (c := 7 / 2 / 2 ^ 50) (X := X) (by
    have := abs_sub (val x + val xe - X) (val xe)
    rw [show val x + val xe - X - val xe = val x - X by ring] at this
    linarith only [this, nx, sx, hA])
  obtain ⟨y1, y2⟩ := near_abs (hy.hi hB)
  have P0 : 0 < |X| * |Y| := mul_pos X0 Y0
  have Ph : |X| * |Y| ≤ 2 ^ 800 := (mul_le_mul wx.2 wy.2 Y0.le (by positivity)).trans (by norm_num)
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (|X| * |Y|) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left Pl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have lo : ∀ {z Z : ℝ}, 1 / 2 ^ 480 ≤ Z → (1 - 7 / 2 / 2 ^ 50) * Z ≤ z → (2 : ℝ) ^ (-484 : ℤ) ≤ z := fun h k =>
    le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 - 7 / 2 / 2 ^ 50))) k
  have up : ∀ {z Z : ℝ}, Z ≤ 2 ^ 400 → z ≤ (1 + 7 / 2 / 2 ^ 50) * Z → z ≤ (2 : ℝ) ^ (500 : ℤ) := fun h k =>
    k.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 + 7 / 2 / 2 ^ 50)).trans (by norm_num))
  obtain ⟨g1, g2, e1, e2⟩ := mulE_big b fx hy.fin (lo wx.1 x1) (up wx.2 x2) (lo wy.1 (le_trans (mul_le_mul_of_nonneg_right (by norm_num) Y0.le) y1)) (up wy.2 (y2.trans (mul_le_mul_of_nonneg_right (by norm_num) Y0.le)))
  unfold pMul
  generalize x * y = h at *
  generalize mulE b x y h = r at *
  -- the sizes, in units of `|X|·|Y|`
  rw [abs_mul X Y]
  set P := |X| * |Y| with hP
  have pxy : |val x * val y| ≤ (1 + 7 / 2 ^ 50) * P := by
    rw [abs_mul]; refine (mul_le_mul x2 y2 (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 7 / 2 / 2 ^ 50) * |X| * ((1 + 3 / 2 ^ 50) * |Y|) = (1 + 7 / 2 / 2 ^ 50) * (1 + 3 / 2 ^ 50) * P by rw [hP]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) P0.le
  have pxe : |val x * val ye| ≤ (1 / 2 ^ 49 + 4 / 2 ^ 98) * P := by
    rw [abs_mul]; refine (mul_le_mul x2 hy.small (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 7 / 2 / 2 ^ 50) * |X| * (1 / 2 ^ 49 * |Y|) = (1 + 7 / 2 / 2 ^ 50) * (1 / 2 ^ 49) * P by rw [hP]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) P0.le
  have pey : |val xe * val y| ≤ (5 / 4 / 2 ^ 49 + 4 / 2 ^ 98) * P := by
    rw [abs_mul]; refine (mul_le_mul sx y2 (abs_nonneg _) (by positivity)).trans ?_
    rw [show 5 / 4 / 2 ^ 49 * |X| * ((1 + 3 / 2 ^ 50) * |Y|) = (1 + 3 / 2 ^ 50) * (5 / 4 / 2 ^ 49) * P by rw [hP]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) P0.le
  have pee : |val xe * val ye| ≤ 5 / 4 / 2 ^ 98 * P := by
    rw [abs_mul]; refine (mul_le_mul sx hy.small (abs_nonneg _) (by positivity)).trans (le_of_eq ?_); rw [hP]; ring
  have big : ∀ {z c : ℝ}, z ≤ c * P → c ≤ 2 → 0 ≤ c → z ≤ 2 ^ 1000 := fun h k k0 =>
    h.trans ((mul_le_mul k Ph P0.le zero_le_two).trans (by norm_num))
  have hr : |val r| ≤ 101 / 100 * (1 / 2 ^ 53) * P := by
    have := abs_le_of_sub e2; rw [abs_sub_comm (val x * val y)] at this; linarith only [this, e1, pxy, t, P0]
  obtain ⟨g3, -, e3⟩ := op_mul fx hy.fin' (big pxe (by norm_num) (by norm_num))
  obtain ⟨g4, -, e4⟩ := op_mul fe hy.fin (big pey (by norm_num) (by norm_num))
  generalize x * ye = m at *
  generalize xe * y = n at *
  have hm : |val m| ≤ (1 / 2 ^ 49 + 1 / 2 ^ 90) * P := by have := abs_le_of_sub e3; linarith only [this, pxe, t, P0]
  have hn : |val n| ≤ (5 / 4 / 2 ^ 49 + 1 / 2 ^ 90) * P := by have := abs_le_of_sub e4; linarith only [this, pey, t, P0]
  have h5 : |val r + val m| ≤ (17 / 16 * (1 / 2 ^ 49) + 1 / 2 ^ 57) * P := (abs_add_le _ _).trans (by linarith only [hr, hm, P0])
  obtain ⟨g5, -, e5⟩ := op_add g2 g3 (big h5 (by norm_num) (by norm_num))
  generalize r + m = s at *
  have hs : |val s| ≤ (17 / 16 * (1 / 2 ^ 49) + 1 / 2 ^ 56) * P := by have := abs_le_of_sub e5; linarith only [this, h5, t, P0]
  have h6 : |val s + val n| ≤ (37 / 16 * (1 / 2 ^ 49) + 1 / 2 ^ 55) * P := (abs_add_le _ _).trans (by linarith only [hs, hn, P0])
  obtain ⟨g6, -, e6⟩ := op_add g5 g4 (big h6 (by norm_num) (by norm_num))
  generalize s + n = l at *
  have hl : |val l| ≤ 5 / 2 ^ 49 * P := by have := abs_le_of_sub e6; linarith only [this, h6, t, P0]
  -- against the product of the pairs
  have z : |val h + val l - (val x + val xe) * (val y + val ye)| ≤ 1 / 2 ^ 95 * P := by
    have k := abs_add_le (val l - (val s + val n)) (val s - (val r + val m))
    have k2 := abs_add_le (val r - (val x * val y - val h)) (val m - val x * val ye)
    have k3 := abs_add_le (val n - val xe * val y) (-(val xe * val ye))
    rw [abs_neg] at k3
    have k4 := abs_add_le (val l - (val s + val n) + (val s - (val r + val m))) (val r - (val x * val y - val h) + (val m - val x * val ye))
    have k5 := abs_add_le (val l - (val s + val n) + (val s - (val r + val m)) + (val r - (val x * val y - val h) + (val m - val x * val ye)))
      (val n - val xe * val y + -(val xe * val ye))
    rw [show val l - (val s + val n) + (val s - (val r + val m)) + (val r - (val x * val y - val h) + (val m - val x * val ye)) +
      (val n - val xe * val y + -(val xe * val ye)) = val h + val l - (val x + val xe) * (val y + val ye) by ring] at k5
    rw [abs_sub_comm (val x * val y)] at e2
    linarith only [k, k2, k3, k4, k5, e1, e2, e3, e4, e5, e6, pxy, pxe, pey, pee, h5, h6, t, P0]
  have w : |(val x + val xe) * (val y + val ye) - X * Y| ≤ A * |Y| + B * |X| + 1 / 2 ^ 100 * P := by
    have k := abs_add_le ((val x + val xe - X) * Y) (X * (val y + val ye - Y))
    have k2 := abs_add_le ((val x + val xe - X) * Y + X * (val y + val ye - Y)) ((val x + val xe - X) * (val y + val ye - Y))
    rw [show (val x + val xe - X) * Y + X * (val y + val ye - Y) + (val x + val xe - X) * (val y + val ye - Y) = (val x + val xe) * (val y + val ye) - X * Y by ring,
      abs_mul (val x + val xe - X) (val y + val ye - Y)] at k2
    rw [abs_mul, abs_mul] at k
    have m1 := mul_le_mul_of_nonneg_right nx Y0.le
    have m2 := mul_le_mul_of_nonneg_left hy.near X0.le
    have m3 := mul_le_mul (nx.trans hA) (hy.near.trans hB) (abs_nonneg _) (by positivity)
    rw [show 1 / 2 ^ 50 * |X| * (1 / 2 ^ 50 * |Y|) = 1 / 2 ^ 100 * P by rw [hP]; ring] at m3
    linarith only [k, k2, m1, m2, m3]
  refine ⟨g1, g6, ?_, hl, ?_⟩
  · have a1 := mul_le_mul_of_nonneg_right hA Y0.le
    have a2 := mul_le_mul_of_nonneg_right hB X0.le
    rw [show 1 / 2 ^ 50 * |X| * |Y| = 1 / 2 ^ 50 * P by rw [hP]; ring] at a1
    rw [show 1 / 2 ^ 50 * |Y| * |X| = 1 / 2 ^ 50 * P by rw [hP]; ring] at a2
    have k := abs_add_le (val h - val x * val y) ((val x + val xe) * (val y + val ye) - X * Y)
    have k2 := abs_sub (val h - val x * val y + ((val x + val xe) * (val y + val ye) - X * Y)) (val x * val ye + val xe * val y + val xe * val ye)
    have k3 := abs_add_le (val x * val ye + val xe * val y) (val xe * val ye)
    have k4 := abs_add_le (val x * val ye) (val xe * val y)
    rw [show val h - val x * val y + ((val x + val xe) * (val y + val ye) - X * Y) - (val x * val ye + val xe * val y + val xe * val ye) = val h - X * Y by ring] at k2
    linarith only [k, k2, k3, k4, w, a1, a2, e1, pxy, pxe, pey, pee, t, P0]
  · have := abs_add_le (val h + val l - (val x + val xe) * (val y + val ye)) ((val x + val xe) * (val y + val ye) - X * Y)
    rw [sub_add_sub_cancel] at this
    linarith only [this, z, w, P0]

/-- **The product**, one of the factors down to `2^-480`. -/
theorem pMul_low (b : Bool) {x xe y ye : Binary64} {X Y A B : ℝ} (hx : PNear x xe X A) (hy : PNear y ye Y B) (wx : 1 / 2 ^ 480 ≤ |X| ∧ |X| ≤ 2 ^ 400)
    (wy : 1 / 2 ^ 480 ≤ |Y| ∧ |Y| ≤ 2 ^ 400) (Pl : 1 / 2 ^ 800 ≤ |X| * |Y|)
    (hA : A ≤ 1 / 2 ^ 50 * |X|) (hB : B ≤ 1 / 2 ^ 50 * |Y|) :
    Fin64 (pMul b x xe y ye).1 ∧ Fin64 (pMul b x xe y ye).2 ∧ |val (pMul b x xe y ye).1 - X * Y| ≤ 7 / 2 ^ 50 * |X * Y| ∧
      |val (pMul b x xe y ye).2| ≤ 5 / 2 ^ 49 * |X * Y| ∧
      |val (pMul b x xe y ye).1 + val (pMul b x xe y ye).2 - X * Y| ≤ A * |Y| + B * |X| + 1 / 2 ^ 94 * |X * Y| :=
  pMul_low' b hx.fin hx.fin' (hx.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hx.near hy wx wy Pl hA hB

/-- **The product.** -/
theorem pMul_near (b : Bool) {x xe y ye : Binary64} {X Y A B : ℝ} (hx : PNear x xe X A) (hy : PNear y ye Y B) (wx : Wide X) (wy : Wide Y)
    (hA : A ≤ 1 / 2 ^ 50 * |X|) (hB : B ≤ 1 / 2 ^ 50 * |Y|) :
    Fin64 (pMul b x xe y ye).1 ∧ Fin64 (pMul b x xe y ye).2 ∧ |val (pMul b x xe y ye).1 - X * Y| ≤ 7 / 2 ^ 50 * |X * Y| ∧
      |val (pMul b x xe y ye).2| ≤ 5 / 2 ^ 49 * |X * Y| ∧
      |val (pMul b x xe y ye).1 + val (pMul b x xe y ye).2 - X * Y| ≤ A * |Y| + B * |X| + 1 / 2 ^ 94 * |X * Y| :=
  pMul_low b hx hy ⟨le_trans (by norm_num) wx.1, wx.2⟩ ⟨le_trans (by norm_num) wy.1, wy.2⟩
    (le_trans (by norm_num) (mul_le_mul wx.1 wy.1 (by positivity) (abs_nonneg _))) hA hB

/-- `m + sg·w` for two such products, `sg = ±1`. -/
def pSum (sg : Binary64) (m w : Binary64 × Binary64) : Binary64 × Binary64 :=
  let f := t2s m.1 (w.1 * sg)
  (f.1, f.2 + m.2 + w.2 * sg)

private theorem mul_sign {sg w : Binary64} {σ : ℝ} (fs : Fin64 sg) (hs : val sg = σ) (h : σ = 1 ∨ σ = -1) (fw : Fin64 w) (hw : |val w| ≤ 2 ^ 900) :
    Fin64 (w * sg) ∧ val (w * sg) = σ * val w := by
  have e : val w * val sg = σ * val w := by rw [hs]; ring
  have a : |σ * val w| = |val w| := by rcases h with rfl | rfl <;> simp
  obtain ⟨f, v, -⟩ := op_mul fw fs (by rw [e, a]; exact hw.trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [v, e]
  have g := onGrid_val fw
  rcases h with rfl | rfl
  · rw [one_mul]; exact roundAt_of_onGrid g
  · rw [neg_one_mul]
    refine roundAt_of_onGrid ?_
    obtain ⟨m, e, h1, h2, h3⟩ := g
    exact ⟨-m, e, by rw [h1]; push_cast; ring, by rw [abs_neg]; exact h2, h3⟩

/-- **Temme's sum.** -/
theorem pSum_near {sg : Binary64} {σ : ℝ} (fs : Fin64 sg) (hs : val sg = σ) (h : σ = 1 ∨ σ = -1) {m w : Binary64 × Binary64} {M W c d D : ℝ} (hD : D ≤ 4)
    (D0 : 1 / 2 ^ 600 ≤ D) (fm : Fin64 m.1) (fm' : Fin64 m.2) (fw : Fin64 w.1) (fw' : Fin64 w.2) (bm : |val m.1| ≤ D) (bw : |val w.1| ≤ D)
    (bm' : |val m.2| ≤ 1 / 2 ^ 46 * D) (bw' : |val w.2| ≤ 1 / 2 ^ 46 * D) (nm : |val m.1 + val m.2 - M| ≤ c) (nw : |val w.1 + val w.2 - W| ≤ d) :
    Fin64 (pSum sg m w).1 ∧ Fin64 (pSum sg m w).2 ∧ |val (pSum sg m w).2| ≤ 1 / 2 ^ 44 * D ∧
      |val (pSum sg m w).1 + val (pSum sg m w).2 - (M + σ * W)| ≤ c + d + 1 / 2 ^ 97 * D := by
  have Dp : 0 < D := lt_of_lt_of_le (by positivity) D0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * D := le_trans (by norm_num) (mul_le_mul_of_nonneg_left D0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have a : ∀ y : ℝ, |σ * y| = |y| := fun y => by rcases h with rfl | rfl <;> simp
  obtain ⟨g1, v1⟩ := mul_sign fs hs h fw ((bw.trans hD).trans (by norm_num))
  obtain ⟨g2, v2⟩ := mul_sign fs hs h fw' (bw'.trans (le_trans (mul_le_mul_of_nonneg_left hD (by norm_num)) (by norm_num)))
  unfold pSum
  simp only
  generalize w.1 * sg = x at *
  generalize w.2 * sg = y at *
  have bx : |val x| ≤ D := by rw [v1, a]; exact bw
  have by' : |val y| ≤ 1 / 2 ^ 46 * D := by rw [v2, a]; exact bw'
  obtain ⟨g3, g4, v, e⟩ := t2s_spec fm g1 ((bm.trans hD).trans (by norm_num)) ((bx.trans hD).trans (by norm_num))
  generalize t2s m.1 x = f at *
  have s : |val m.1 + val x| ≤ 2 * D := (abs_add_le _ _).trans (by linarith only [bm, bx])
  have r := rerr (val m.1 + val x)
  rw [← v] at r
  have f2 : |val f.2| ≤ 1 / 2 ^ 51 * D := by
    rw [show val f.2 = -(val f.1 - (val m.1 + val x)) by linarith only [e], abs_neg]; linarith only [r, s, t, Dp]
  have s1 : |val f.2 + val m.2| ≤ (1 / 2 ^ 46 + 1 / 2 ^ 51) * D := (abs_add_le _ _).trans (by linarith only [f2, bm'])
  have lt : ∀ {z k : ℝ}, z ≤ k * D → 0 ≤ k → k ≤ 1 → z ≤ 2 ^ 1000 := fun h h0 h1 => h.trans ((mul_le_mul h1 hD Dp.le zero_le_one).trans (by norm_num))
  obtain ⟨g5, -, e5⟩ := op_add g4 fm' (lt s1 (by norm_num) (by norm_num))
  generalize f.2 + m.2 = z at *
  have s2 : |val z| ≤ (1 / 2 ^ 46 + 1 / 2 ^ 50) * D := by have := abs_le_of_sub e5; linarith only [this, s1, t, Dp]
  have s3 : |val z + val y| ≤ (2 / 2 ^ 46 + 1 / 2 ^ 50) * D := (abs_add_le _ _).trans (by linarith only [s2, by'])
  obtain ⟨g6, -, e6⟩ := op_add g5 g2 (lt s3 (by norm_num) (by norm_num))
  generalize z + y = l at *
  refine ⟨g3, g6, by have := abs_le_of_sub e6; linarith only [this, s3, t, Dp], ?_⟩
  have k := abs_add_le (val l - (val z + val y)) (val z - (val f.2 + val m.2))
  have k2 := abs_add_le (val m.1 + val m.2 - M) (σ * (val w.1 + val w.2 - W))
  rw [a] at k2
  have k3 := abs_add_le (val l - (val z + val y) + (val z - (val f.2 + val m.2))) (val m.1 + val m.2 - M + σ * (val w.1 + val w.2 - W))
  rw [show val l - (val z + val y) + (val z - (val f.2 + val m.2)) + (val m.1 + val m.2 - M + σ * (val w.1 + val w.2 - W)) = val f.1 + val l - (M + σ * W) by
    rw [mul_sub, mul_add, ← v1, ← v2]; linarith only [e]] at k3
  linarith only [k, k2, k3, e5, e6, s1, s3, nm, nw, t, Dp]

end Mathri.Special.GammaInc
