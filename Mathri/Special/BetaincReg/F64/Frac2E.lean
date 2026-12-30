/-
The operations of the fraction for two parameters of at least 8 with their errors, relative and absolute (`Re.pr`, `Re.sm`), and what its steps share
(`F2D`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2D
public import Mathri.Special.BetaincReg.F64.Frac2R
import Mathri.Special.BetaincReg.F64.Frac1D
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- A product with its rounding, in reals. -/
private theorem pr_real {k j s t v z w y r η : ℝ} (h : Re k s v z) (g : Re j t w y) (k0 : 0 ≤ k) (hk : k ≤ 20) (j0 : 0 ≤ j) (hj : j ≤ 20) (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (hr : |r - v * w| ≤ 1 / 2 ^ 53 * |v * w| + η) :
    |v * w - z * y| ≤ 1 / 2 ^ 40 * |z * y| + 2 * (s * |y| + t * |z| + s * t) ∧ Re (k + j + 1 + 1 / 2 ^ 40)
        ((1 + 1 / 2 ^ 40) * (s * |y| + t * |z| + s * t) + η) r (z * y) := by
  have h' : |v - z| ≤ k / 2 ^ 53 * |z| + s := h
  have g' : |w - y| ≤ j / 2 ^ 53 * |y| + t := g
  have z0 := abs_nonneg z
  have y0 := abs_nonneg y
  have a1 : |(v - z) * (w - y)| ≤ (k / 2 ^ 53 * |z| + s) * (j / 2 ^ 53 * |y| + t) := by rw [abs_mul]; exact mul_le_mul h' g' (abs_nonneg _) (by positivity)
  have a2 : |(v - z) * y| ≤ (k / 2 ^ 53 * |z| + s) * |y| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h' y0
  have a3 : |z * (w - y)| ≤ |z| * (j / 2 ^ 53 * |y| + t) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left g' z0
  have T := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
  rw [show (v - z) * (w - y) + (v - z) * y + z * (w - y) = v * w - z * y by ring] at T
  have V0 : 0 ≤ |z| * |y| := by positivity
  have S0 : 0 ≤ s * |y| := by positivity
  have T0 : 0 ≤ t * |z| := by positivity
  have U0 : 0 ≤ s * t := by positivity
  have kj : k * j ≤ 400 := (mul_le_mul hk hj j0 (by norm_num)).trans (by norm_num)
  have b1 := mul_le_mul_of_nonneg_right kj V0
  have b2 := mul_le_mul_of_nonneg_right hj S0
  have b3 := mul_le_mul_of_nonneg_right hk T0
  have b4 := mul_le_mul_of_nonneg_right hk V0
  have b5 := mul_le_mul_of_nonneg_right hj V0
  have T' : |v * w - z * y| ≤ 1 / 2 ^ 106 * (k * j * (|z| * |y|)) + 1 / 2 ^ 53 * (k * (t * |z|)) + 1 / 2 ^ 53 * (j * (s * |y|)) + s * t +
      1 / 2 ^ 53 * (k * (|z| * |y|)) + s * |y| + 1 / 2 ^ 53 * (j * (|z| * |y|)) + t * |z| := T.trans (le_of_eq (by ring))
  have W := abs_add_le (v * w - z * y) (z * y)
  rw [sub_add_cancel] at W
  have R := abs_add_le (r - v * w) (v * w - z * y)
  rw [sub_add_sub_cancel] at R
  have e : |z * y| = |z| * |y| := abs_mul _ _
  unfold Re
  rw [show (k + j + 1 + 1 / 2 ^ 40) / 2 ^ 53 * |z * y| = 1 / 2 ^ 53 * (k * (|z| * |y|)) + 1 / 2 ^ 53 * (j * (|z| * |y|)) + (1 + 1 / 2 ^ 40) / 2 ^ 53 * (|z| * |y|)
      by rw [e]; ring]
  rw [e] at W ⊢
  generalize |z| * |y| = V at *
  generalize s * |y| = S at *
  generalize t * |z| = Q at *
  generalize s * t = P at *
  generalize k * j * V = KJ at *
  generalize k * V = KV at *
  generalize j * V = JV at *
  generalize k * Q = KQ at *
  generalize j * S = JS at *
  generalize |v * w - z * y| = X at *
  generalize |v * w| = Y at *
  constructor
  · norm_num at T' b1 b2 b3 b4 b5 ⊢; linarith
  · norm_num at T' b1 b2 b3 b4 b5 hr ⊢; linarith

/-- **A product.** -/
theorem Re.pr {x y : Binary64} {X Y k j s t : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : Re k s (val x) X) (hy : Re j t (val y) Y) (k0 : 0 ≤ k) (hk : k ≤ 20)
    (j0 : 0 ≤ j) (hj : j ≤ 20) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (hs : s * |Y| + t * |X| + s * t ≤ 1) (hXY : |X * Y| ≤ 2 ^ 990) :
    Fin64 (x * y) ∧ Re (k + j + 1 + 1 / 2 ^ 40) ((1 + 1 / 2 ^ 40) * (s * |Y| + t * |X| + s * t) + 1 / 2 ^ 1075) (val (x * y)) (X * Y) := by
  have e := (pr_real hx hy k0 hk j0 hj s0 t0 (r := val x * val y) (η := 0) (by rw [sub_self, abs_zero]; positivity)).1
  have T := abs_add_le (val x * val y - X * Y) (X * Y)
  rw [sub_add_cancel] at T
  have big : (2 : ℝ) ^ 990 * 8 ≤ 2 ^ 1000 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 990 := one_le_pow₀ (by norm_num)
  obtain ⟨f, v, -⟩ := op_mul fx fy (by
    generalize (2 : ℝ) ^ 1000 = B at *
    generalize (2 : ℝ) ^ 990 = B' at *
    generalize |X * Y| = Z at *
    generalize |val x * val y - X * Y| = Q at *
    norm_num at e; linarith)
  have er := u_eta (val x * val y)
  rw [← v] at er
  exact ⟨f, (pr_real hx hy k0 hk j0 hj s0 t0 er).2⟩

/-- **A sum of numbers of one sign.** -/
theorem Re.sm {x y : Binary64} {X Y k s t : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : Re k s (val x) X) (hy : Re k t (val y) Y)
    (hk : k ≤ 20) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (hs : s + t ≤ 1) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hXY : X + Y ≤ 2 ^ 990) :
    Fin64 (x + y) ∧ Re (k + 1 + 1 / 2 ^ 40) ((1 + 1 / 2 ^ 40) * (s + t) + 1 / 2 ^ 1075) (val (x + y)) (X + Y) := by
  have m : |val x + val y - (X + Y)| ≤ k / 2 ^ 53 * |X + Y| + (s + t) := Re.add hx hy X0 Y0
  have Z0 : 0 ≤ X + Y := add_nonneg X0 Y0
  rw [abs_of_nonneg Z0, show k / 2 ^ 53 * (X + Y) = 1 / 2 ^ 53 * (k * (X + Y)) by ring] at m
  have T := abs_add_le (val x + val y - (X + Y)) (X + Y)
  rw [sub_add_cancel, abs_of_nonneg Z0] at T
  have b := mul_le_mul_of_nonneg_right hk Z0
  have big : (2 : ℝ) ^ 990 * 8 ≤ 2 ^ 1000 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 990 := one_le_pow₀ (by norm_num)
  obtain ⟨f, v, -⟩ := op_add fx fy (by
    generalize (2 : ℝ) ^ 1000 = B at *
    generalize (2 : ℝ) ^ 990 = B' at *
    norm_num at m; linarith)
  refine ⟨f, ?_⟩
  have er := u_eta (val x + val y)
  rw [← v] at er
  have R := abs_add_le (val (x + y) - (val x + val y)) (val x + val y - (X + Y))
  rw [sub_add_sub_cancel] at R
  unfold Re
  rw [abs_of_nonneg Z0, show (k + 1 + 1 / 2 ^ 40) / 2 ^ 53 * (X + Y) = 1 / 2 ^ 53 * (k * (X + Y)) + (1 + 1 / 2 ^ 40) / 2 ^ 53 * (X + Y) by ring]
  generalize (1 : ℝ) / 2 ^ 1075 = η at *
  generalize k * (X + Y) = KZ at *
  norm_num at m er b ⊢; linarith

/-- An absolute error small against the value. -/
theorem Re.ab {k s v z m : ℝ} (h : Re k s v z) (hz : m ≤ |z|) (hs : s ≤ 1 / 2 ^ 70 * m) : Re (k + 1 / 1000) 0 v z := by
  refine le_trans h ?_
  have z0 := abs_nonneg z
  rw [show (k + 1 / 1000) / 2 ^ 53 * |z| + 0 = k / 2 ^ 53 * |z| + 1 / 1000 / 2 ^ 53 * |z| by ring]
  refine add_le_add_right (hs.trans ?_) _
  norm_num; linarith

/-- What the steps share. -/
structure F2D (c : F2C) (a b x w s σ : ℝ) : Prop where
  H : F2In a b x w
  hs : Scl s
  fe : Fin64 c.e
  ve : val c.e = s
  fas : Fin64 c.as
  vas : val c.as = a * s
  a1 : a * s ≤ 2 ^ 624
  fbs : Fin64 c.bs
  vbs : val c.bs = b * s
  b1 : b * s ≤ 2 ^ 624
  fX : Fin64 c.X
  eX : Re (101 / 100) 0 (val c.X) x
  fXe : Fin64 c.Xe
  eXe : Re (101 / 100) (1 / 2 ^ 1074) (val c.Xe) (x * s)
  frx : Fin64 c.rx
  erx : |val c.rx - (a + b) * x * s| ≤ 101 / 100 / 2 ^ 53 * (f2L a b x * s + (a + b) * x * s)
  fis : Fin64 c.is
  vis : val c.is = σ
  s0 : 1 / 2 ^ 530 ≤ σ
  s1 : σ ≤ 1
  sL : 1 ≤ 8 * (σ * (1 + f2L a b x))
  sU : σ * f2L a b x ≤ 2
  sb : b * x * σ ^ 2 ≤ 2
  fisf : Fin64 c.isf
  visf : val c.isf = σ / s
  fL : Fin64 c.L
  eL : Re (101 / 100) (1 / 2 ^ 100) (val c.L) (f2L a b x)
  L1 : f2L a b x ≤ 2 ^ 521
  fY : Fin64 c.Y1
  eY : Re (201 / 100) 0 (val c.Y1) (2 - x)

variable {c : F2C} {a b x w s σ : ℝ}

theorem F2D.sp (h : F2D c a b x w s σ) : 0 < s ∧ 0 < σ := ⟨lt_of_lt_of_le (by positivity) h.hs.pos.1, lt_of_lt_of_le (by positivity) h.s0⟩

/-- A parameter and a small integer. -/
theorem F2D.lin (β : Bool) (h : F2D c a b x w s σ) {k z : Binary64} {n : ℤ} {A : ℝ} (fk : Fin64 k) (vk : val k = n) (hn : |n| ≤ 60) (fz : Fin64 z) (vz : val z = A * s)
    (A0 : 0 ≤ A) (A1 : A * s ≤ 2 ^ 624) : Fin64 (pFm β k c.e z) ∧ Re 1 (1 / 2 ^ 1075) (val (pFm β k c.e z)) ((A + n) * s) := by
  obtain ⟨f, e⟩ := ma_ex β fk vk hn h.fe h.ve h.hs fz (by rw [vz, abs_of_nonneg (mul_nonneg A0 h.sp.1.le)]; exact A1.trans (pow_le_pow_right₀ (by norm_num)
      (by norm_num)))
  rw [vz, show (n : ℝ) * s + A * s = (A + n) * s by ring] at e
  exact ⟨f, e⟩

/-- `(a + n)·s`. -/
theorem F2D.lina (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {n : ℕ} (fk : Fin64 k) (vk : val k = n) (hn : n ≤ 60) :
    Fin64 (pFm β k c.e c.as) ∧ Re (1001 / 1000) 0 (val (pFm β k c.e c.as)) ((a + n) * s) := by
  have a8 := h.H.a8
  obtain ⟨f, e⟩ := h.lin β (n := (n : ℤ)) fk (by rw [vk]; norm_cast) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn) h.fas h.vas (by linarith) h.a1
  rw [Int.cast_natCast] at e
  have q : 1 / 2 ^ 400 ≤ |(a + n) * s| := by
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_of_nonneg (mul_nonneg (by linarith) h.sp.1.le)]
    exact h.hs.pos.1.trans (le_mul_of_one_le_left h.sp.1.le (by linarith))
  exact ⟨f, (e.ab q (by norm_num)).mono (by norm_num) le_rfl⟩

/-- `1/((a + n)·s)`. -/
theorem F2D.inva (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {n : ℕ} (fk : Fin64 k) (vk : val k = n) (hn : n ≤ 60) :
    Fin64 (dK 1 / pFm β k c.e c.as) ∧ Re (201 / 100) 0 (val (dK 1 / pFm β k c.e c.as)) (((a + n) * s)⁻¹) := by
  have a8 := h.H.a8
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨f, e⟩ := h.lina β fk vk hn
  have p : 1 / 2 ^ 400 ≤ (a + n) * s := h.hs.pos.1.trans (le_mul_of_one_le_left h.sp.1.le (by linarith))
  have p0 : 0 < (a + n) * s := lt_of_lt_of_le (by positivity) p
  obtain ⟨d0, i⟩ := Re.inv e (by norm_num) (by norm_num) p0
  obtain ⟨fo, vo⟩ := dK_ok (k := 1) (by norm_num)
  have up : ((a + n) * s)⁻¹ ≤ 2 ^ 400 := by
    have := inv_anti₀ (by positivity) p
    rwa [one_div, inv_inv] at this
  have i0 : 0 < ((a + n) * s)⁻¹ := inv_pos.2 p0
  have lo : 1 / 2 ^ 700 ≤ ((a + n) * s)⁻¹ := by
    rw [one_div]
    refine inv_anti₀ p0 ?_
    have n60 : (n : ℝ) ≤ 60 := by exact_mod_cast hn
    have t1 := mul_le_mul n60 h.hs.pos.2 h.sp.1.le (by norm_num)
    have t2 := h.a1
    have t3 : (2 : ℝ) ^ 624 + 60 ≤ 2 ^ 700 := by norm_num
    rw [add_mul]; linarith
  have A := Re.abs i (by norm_num)
  rw [abs_of_pos i0] at A
  have e1 : val (dK 1) / val (pFm β k c.e c.as) = (val (pFm β k c.e c.as))⁻¹ := by rw [vo, Nat.cast_one, one_div]
  obtain ⟨g, r⟩ := op_quo fo f d0.ne' (by
    rw [e1]
    have t3 : (2 : ℝ) ^ 400 * 2 ≤ 2 ^ 1000 := by norm_num
    norm_num at A t3 up ⊢; linarith)
  rw [e1] at r
  refine ⟨g, ((Re.rnd i r (by norm_num) le_rfl).ab (m := 1 / 2 ^ 700) (by rw [abs_of_pos i0]; exact lo) (by norm_num)).mono (by norm_num) le_rfl⟩

end Mathri.Special.BetaincReg.F64
