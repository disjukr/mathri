/-
The series of the binary64 `betainc_reg` as a whole: the start in doubles (`seP`), the 52 steps in doubles and the 8 in pairs (`seF`), within
`srE … 60 + 1/100` units of `2^-53` of `S_0` (`seF_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.SerP
import Mathri.Special.BetaincReg.F64.SerTail
import Mathri.F64.Exact
import Mathri.F64.Tight
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `r_60` and `r_61` in doubles: `K` the double 60 or 61, `T` the denominator. -/
def seR (a B Y K T : Binary64) : Binary64 := Y * (a + B + K) / T

/-- `d + (r2 - r)·r·d³`, `d = 1/(1 - r)`. -/
def seQ (r r2 : Binary64) : Binary64 :=
  let d := dK 1 / (dK 1 - r)
  d + (r2 - r) * r * d * d * d

/-- The start of the series. -/
def seP (a B Y : Binary64) : Binary64 := seQ (seR a B Y (dK 60) (B + dK 1 + dK 60)) (seR a B Y (dK 61) (B + dK 2 + dK 60))

/-- `S_0`: `ap` the pair `A`, `y` a pair. -/
def seF (b : Bool) (ap : Pair) (B : Binary64) (y : Pair) : Pair :=
  let s := sdL b (B + dK 1) (y.1 * (ap.1 + B)) y.1 (seP ap.1 B y.1, dK 1) 52
  let w := spL b B (spAB ap B) y ((s.1 / s.2, d64 0), (dK 1, d64 0)) 8
  pDivN b w.1 w.2

/-- A double within `e` of a number of moderate size. -/
private structure Ap (e : ℝ) (x : Binary64) (X : ℝ) : Prop where
  f : Fin64 x
  e0 : 0 ≤ e
  e1 : e ≤ 1 / 2 ^ 20
  s : |X| ≤ 16
  h : |val x - X| ≤ e

private theorem Ap.big {e : ℝ} {x : Binary64} {X : ℝ} (a : Ap e x X) : |val x| ≤ 17 := by
  have := (abs_sub_abs_le_abs_sub (val x) X).trans a.h
  linarith only [this, a.s, a.e1, (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1)]

private theorem t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
private theorem b1000 : (2 : ℝ) ^ 60 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem Ap.add {e f : ℝ} {x y : Binary64} {X Y : ℝ} (a : Ap e x X) (b : Ap f y Y) (h : |X + Y| ≤ 16) (g : e + f + 1 / 2 ^ 47 ≤ 1 / 2 ^ 20) :
    Ap (e + f + 1 / 2 ^ 47) (x + y) (X + Y) := by
  have s := (abs_add_le _ _).trans (add_le_add a.big b.big)
  obtain ⟨f1, -, e1⟩ := op_add a.f b.f (by linarith only [s, b1000, (by norm_num : (34 : ℝ) ≤ 2 ^ 60)])
  refine ⟨f1, by linarith only [a.e0, b.e0, (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 47)], g, h, ?_⟩
  have := (abs_add_le _ _).trans (add_le_add e1 ((abs_add_le _ _).trans (add_le_add a.h b.h)))
  rw [show val (x + y) - (val x + val y) + (val x - X + (val y - Y)) = val (x + y) - (X + Y) by ring] at this
  linarith only [this, s, t1000]

private theorem Ap.sub {e f : ℝ} {x y : Binary64} {X Y : ℝ} (a : Ap e x X) (b : Ap f y Y) (h : |X - Y| ≤ 16) (g : e + f + 1 / 2 ^ 47 ≤ 1 / 2 ^ 20) :
    Ap (e + f + 1 / 2 ^ 47) (x - y) (X - Y) := by
  have s := (abs_sub (val x) (val y)).trans (add_le_add a.big b.big)
  obtain ⟨f1, -, e1⟩ := op_sub a.f b.f (by linarith only [s, b1000, (by norm_num : (34 : ℝ) ≤ 2 ^ 60)])
  refine ⟨f1, by linarith only [a.e0, b.e0, (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 47)], g, h, ?_⟩
  have := (abs_add_le _ _).trans (add_le_add e1 ((abs_sub _ _).trans (add_le_add a.h b.h)))
  rw [show val (x - y) - (val x - val y) + (val x - X - (val y - Y)) = val (x - y) - (X - Y) by ring] at this
  linarith only [this, s, t1000]

private theorem Ap.mul {e f M N : ℝ} {x y : Binary64} {X Y : ℝ} (a : Ap e x X) (b : Ap f y Y) (hM : |X| ≤ M) (hN : |Y| ≤ N) (h : M * N ≤ 16)
    (g : 2 * N * e + 2 * M * f + e + 1 / 2 ^ 44 ≤ 1 / 2 ^ 20) : Ap (2 * N * e + 2 * M * f + e + 1 / 2 ^ 44) (x * y) (X * Y) := by
  have M0 := (abs_nonneg _).trans hM
  have N0 := (abs_nonneg _).trans hN
  have a0 := a.e0
  have b0 := b.e0
  have s : |val x * val y| ≤ 17 * 17 := by rw [abs_mul]; exact mul_le_mul a.big b.big (abs_nonneg _) (by norm_num)
  obtain ⟨f1, -, e1⟩ := op_mul a.f b.f (s.trans (le_trans (by norm_num) b1000))
  refine ⟨f1, by positivity, g, by rw [abs_mul]; exact (mul_le_mul hM hN (abs_nonneg _) M0).trans h, ?_⟩
  have h1 : |(val x - X) * Y| ≤ e * N := by rw [abs_mul]; exact mul_le_mul a.h hN (abs_nonneg _) a0
  have h2 : |X * (val y - Y)| ≤ M * f := by rw [abs_mul]; exact mul_le_mul hM b.h (abs_nonneg _) M0
  have h3 : |(val x - X) * (val y - Y)| ≤ e * (1 / 2 ^ 20) := by rw [abs_mul]; exact mul_le_mul a.h (b.h.trans b.e1) (abs_nonneg _) a0
  have := (abs_add_le _ _).trans (add_le_add e1 ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)))
  rw [show val (x * y) - val x * val y + ((val x - X) * Y + X * (val y - Y) + (val x - X) * (val y - Y)) = val (x * y) - X * Y by ring] at this
  have p1 := mul_nonneg N0 a0
  have p2 := mul_nonneg M0 b0
  linarith only [this, s, t1000, p1, p2, a0]

/-- A quotient. -/
private theorem quo {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 1 / 4 ≤ val y) (hx : |val x| ≤ 2 ^ 20) :
    Fin64 (x / y) ∧ |val (x / y) - val x / val y| ≤ 1 / 2 ^ 53 * |val x / val y| + 1 / 2 ^ 1000 := by
  have y0 : 0 < val y := by linarith only [hy]
  have b : |val x / val y| ≤ 2 ^ 64 := by
    rw [abs_div, abs_of_pos y0, div_le_iff₀ y0]
    linarith only [hx, hy]
  obtain ⟨f, v⟩ := div_ok fx fy y0.ne' b
  exact ⟨f, by rw [v]; exact rerr _⟩

private theorem seQ_spec {r r2 : Binary64} {R R2 : ℝ} (h1 : Ap (1 / 2 ^ 44) r R) (h2 : Ap (1 / 2 ^ 44) r2 R2) (r0 : 0 ≤ R) (r1 : R ≤ 3 / 5) (r3 : 0 ≤ R2)
    (r4 : R2 ≤ 3 / 5) :
    Ap (1 / 2 ^ 24) (seQ r r2) (1 / (1 - R) + (R2 - R) * R * (1 / (1 - R)) ^ 3) := by
  obtain ⟨f1, v1⟩ := dK_ok (k := 1) (by norm_num)
  rw [Nat.cast_one] at v1
  have o : Ap 0 (dK 1) 1 := ⟨f1, le_rfl, by norm_num, by norm_num, by rw [v1, sub_self, abs_zero]⟩
  have u := o.sub h1 (abs_le.2 ⟨by linarith only [r1], by linarith only [r0]⟩) (by norm_num)
  have u1 := abs_le.1 u.h
  have p : 0 < 1 - R := by linarith only [r1]
  have hu : 39 / 100 ≤ val (dK 1 - r) := by norm_num at u1 ⊢; linarith only [u1.1, r1]
  obtain ⟨g1, g2⟩ := quo f1 u.f (by linarith only [hu]) (by rw [v1]; norm_num)
  have D0 : 0 ≤ 1 / (1 - R) := by positivity
  have D1 : 1 / (1 - R) ≤ 5 / 2 := by rw [div_le_iff₀ p]; linarith only [r1]
  have d : Ap (1 / 2 ^ 38) (dK 1 / (dK 1 - r)) (1 / (1 - R)) := by
    refine ⟨g1, by positivity, by norm_num, by rw [abs_of_nonneg D0]; linarith only [D1], ?_⟩
    rw [v1] at g2
    have q0 : 0 < val (dK 1 - r) := by linarith only [hu]
    have q1 : 1 / val (dK 1 - r) ≤ 3 := by rw [div_le_iff₀ q0]; linarith only [hu]
    have q2 : |1 / val (dK 1 - r) - 1 / (1 - R)| ≤ 1 / 2 ^ 39 := by
      rw [show 1 / val (dK 1 - r) - 1 / (1 - R) = -(val (dK 1 - r) - (1 - R)) * (1 / val (dK 1 - r) * (1 / (1 - R))) by field_simp; ring, abs_mul, abs_neg]
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / val (dK 1 - r) * (1 / (1 - R)))]
      exact (mul_le_mul u.h (mul_le_mul q1 D1 D0 (by norm_num)) (by positivity) u.e0).trans (by norm_num)
    have := (abs_add_le _ _).trans (add_le_add g2 q2)
    rw [sub_add_sub_cancel, abs_of_pos (by positivity : 0 < 1 / val (dK 1 - r))] at this
    linarith only [this, q1, t1000]
  have D : |1 / (1 - R)| ≤ 5 / 2 := by rw [abs_of_nonneg D0]; exact D1
  have a1 := h2.sub h1 (abs_le.2 ⟨by linarith only [r3, r1], by linarith only [r4, r0]⟩) (by norm_num)
  have b1 : |R2 - R| ≤ 3 / 5 := abs_le.2 ⟨by linarith only [r3, r1], by linarith only [r4, r0]⟩
  have b0 : |R| ≤ 3 / 5 := abs_le.2 ⟨by linarith only [r0], r1⟩
  have m : ∀ {x z X Z : ℝ}, |x| ≤ X → |z| ≤ Z → |x * z| ≤ X * Z := fun h h' => by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have a2 := a1.mul h1 b1 b0 (by norm_num) (by norm_num)
  have b2 := m b1 b0
  have a3 := a2.mul d b2 D (by norm_num) (by norm_num)
  have b3 := m b2 D
  have a4 := a3.mul d b3 D (by norm_num) (by norm_num)
  have b4 := m b3 D
  have a5 := a4.mul d b4 D (by norm_num) (by norm_num)
  have b5 := m b4 D
  have a6 := d.add a5 ((abs_add_le _ _).trans ((add_le_add D b5).trans (by norm_num))) (by norm_num)
  rw [show (1 / (1 - R)) + (R2 - R) * R * (1 / (1 - R)) * (1 / (1 - R)) * (1 / (1 - R)) = 1 / (1 - R) + (R2 - R) * R * (1 / (1 - R)) ^ 3 by ring] at a6
  exact ⟨a6.f, by positivity, by norm_num, a6.s, a6.h.trans (by norm_num)⟩

variable {A y : ℝ}

/-- `a + B`. -/
private theorem ab_spec {a B : Binary64} (fa : Fin64 a) (fB : Fin64 B) (ha : |val a - A| ≤ 10001 / 10000 / 2 ^ 53 * A) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (h1 : 1 ≤ val B)
    (h8 : val B ≤ 8) : Fin64 (a + B) ∧ |val (a + B) - (A + val B)| ≤ 20003 / 10000 / 2 ^ 53 * (A + val B) := by
  have o : (2 : ℝ) ^ 835 * 2 ^ 10 ≤ 2 ^ 1000 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have o1 : (1 : ℝ) ≤ 2 ^ 835 := one_le_pow₀ (by norm_num)
  have a' := abs_le.1 ha
  have v : |val a + val B| ≤ (1 + 2 / 2 ^ 53) * (A + val B) := abs_le.2 ⟨by linarith only [a'.1, hA, h1], by linarith only [a'.2, hA, h1]⟩
  obtain ⟨f, -, e⟩ := op_add fa fB (by linarith only [v, hA', h8, o, o1])
  refine ⟨f, ?_⟩
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have := (abs_add_le _ _).trans (add_le_add e ha)
  rw [show val (a + B) - (val a + val B) + (val a - A) = val (a + B) - (A + val B) by ring] at this
  linarith only [this, v, t, hA, h1]

/-- `y·(a + B)`. -/
private theorem yab_spec {a B Y : Binary64} (fa : Fin64 a) (fB : Fin64 B) (fY : Fin64 Y) (ha : |val a - A| ≤ 10001 / 10000 / 2 ^ 53 * A) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835)
    (h1 : 1 ≤ val B) (h8 : val B ≤ 8) (h0 : 0 < y) (hY : |val Y - y| ≤ 10001 / 10000 / 2 ^ 53 * y) (g : (A + val B) * y ≤ 9) :
    Fin64 (Y * (a + B)) ∧ |val (Y * (a + B)) - (A + val B) * y| ≤ 40005 / 10000 / 2 ^ 53 * ((A + val B) * y) + 1 / 2 ^ 950 := by
  obtain ⟨f1, e1⟩ := ab_spec fa fB ha hA hA' h1 h8
  have r := rel h0.le (by linarith only [hA, h1] : 0 ≤ A + val B) (by positivity) hY e1
  rw [mul_comm y] at r
  have G0 : 0 ≤ (A + val B) * y := mul_nonneg (by linarith only [hA, h1]) h0.le
  have r' : |val Y * val (a + B) - (A + val B) * y| ≤ 300045 / 100000 / 2 ^ 53 * ((A + val B) * y) := r.trans (mul_le_mul_of_nonneg_right (by norm_num) G0)
  have r2 := abs_le.1 r'
  have v : |val Y * val (a + B)| ≤ (1 + 4 / 2 ^ 53) * ((A + val B) * y) := abs_le.2 ⟨by linarith only [r2.1, G0], by linarith only [r2.2, G0]⟩
  obtain ⟨f2, -, e2⟩ := op_mul fY f1 (by linarith only [v, g, b1000, (by norm_num : (100 : ℝ) ≤ 2 ^ 60)])
  refine ⟨f2, ?_⟩
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 950 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have := (abs_add_le _ _).trans (add_le_add e2 r')
  rw [sub_add_sub_cancel] at this
  linarith only [this, v, t, G0]

/-- `r_60` and `r_61`. -/
private theorem seR_spec {a B Y K T : Binary64} {k : ℕ} (fa : Fin64 a) (fB : Fin64 B) (fY : Fin64 Y) (ha : |val a - A| ≤ 10001 / 10000 / 2 ^ 53 * A) (hA : 8 ≤ A)
    (hA' : A ≤ 2 ^ 835) (h1 : 1 ≤ val B) (h8 : val B ≤ 8) (h0 : 0 < y) (hY : |val Y - y| ≤ 10001 / 10000 / 2 ^ 53 * y) (y1 : y ≤ 13 / 25) (g : (A + val B) * y ≤ 9)
    (fK : Fin64 K) (vK : val K = k) (hk : 60 ≤ k) (hk' : k ≤ 61) (fT : Fin64 T) (hT : |val T - (val B + 1 + k)| ≤ 1 / 2 ^ 45) (r1 : srr A (val B) y k ≤ 3 / 5) :
    Ap (1 / 2 ^ 44) (seR a B Y K T) (srr A (val B) y k) := by
  have k0 : (60 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (k : ℝ) ≤ 61 := by exact_mod_cast hk'
  obtain ⟨f1, e1⟩ := ab_spec fa fB ha hA hA' h1 h8
  have o : (2 : ℝ) ^ 835 * 2 ^ 10 ≤ 2 ^ 1000 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have o1 : (1 : ℝ) ≤ 2 ^ 835 := one_le_pow₀ (by norm_num)
  have a' := abs_le.1 e1
  have v : |val (a + B) + val K| ≤ (1 + 3 / 2 ^ 53) * (A + val B + k) := by
    rw [vK]; exact abs_le.2 ⟨by linarith only [a'.1, hA, h1, k0], by linarith only [a'.2, hA, h1, k0]⟩
  obtain ⟨f2, -, e2⟩ := op_add f1 fK (by linarith only [v, hA', h8, o, o1, k1])
  have X0 : 0 ≤ A + val B + k := by linarith only [hA, h1, k0]
  have e2' : |val (a + B + K) - (A + val B + k)| ≤ 4 / 2 ^ 53 * (A + val B + k) := by
    have := (abs_add_le _ _).trans (add_le_add e2 e1)
    rw [vK, show val (a + B + K) - (val (a + B) + k) + (val (a + B) - (A + val B)) = val (a + B + K) - (A + val B + k) by ring] at this
    rw [vK] at v
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, v, t, hA, h1, k0]
  have r := rel h0.le X0 (by positivity) hY e2'
  rw [mul_comm y] at r
  have G0 : 0 ≤ (A + val B + k) * y := mul_nonneg X0 h0.le
  have ky : (k : ℝ) * y ≤ 61 * (13 / 25) := mul_le_mul k1 y1 h0.le (by norm_num)
  have G1 : (A + val B + k) * y ≤ 41 := by linarith only [ky, g]
  have r' : |val Y * val (a + B + K) - (A + val B + k) * y| ≤ 6 / 2 ^ 53 * 41 :=
    (r.trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (6 / 2 ^ 53 : ℝ)) G0)).trans (mul_le_mul_of_nonneg_left G1 (by norm_num))
  have r2 := abs_le.1 r'
  have v2 : |val Y * val (a + B + K)| ≤ 42 := abs_le.2 ⟨by norm_num at r2 ⊢; linarith only [r2.1, G0], by norm_num at r2 ⊢; linarith only [r2.2, G1]⟩
  obtain ⟨f3, -, e3⟩ := op_mul fY f2 (by linarith only [v2, b1000, (by norm_num : (100 : ℝ) ≤ 2 ^ 60)])
  have n : |val (Y * (a + B + K)) - (A + val B + k) * y| ≤ 300 / 2 ^ 53 := by
    have := (abs_add_le _ _).trans (add_le_add e3 r')
    rw [sub_add_sub_cancel] at this
    linarith only [this, v2, t1000]
  have n2 := abs_le.1 n
  have T2 := abs_le.1 hT
  have T1 : 61 ≤ val T := by norm_num at T2 ⊢; linarith only [T2.1, h1, k0]
  have T0 : 0 < val T := by linarith only [T1]
  obtain ⟨f4, e4⟩ := quo f3 fT (by linarith only [T1]) (by
    refine (abs_le.2 ⟨?_, ?_⟩ : _ ≤ (43 : ℝ)).trans (by norm_num) <;> norm_num at n2 ⊢ <;> linarith only [n2.1, n2.2, G0, G1])
  have R0 : 0 ≤ srr A (val B) y k := (srr_pos (by linarith only [hA]) (by linarith only [h1]) h0 k).le
  have hr : srr A (val B) y k * (val B + 1 + k) = (A + val B + k) * y := by
    unfold srr; field_simp [(by linarith only [h1, k0] : val B + 1 + (k : ℝ) ≠ 0)]
  unfold seR
  generalize Y * (a + B + K) = N at *
  generalize srr A (val B) y k = R at *
  have q : |val N / val T - R| ≤ 400 / 2 ^ 53 := by
    rw [show val N / val T - R = (val N - R * val T) / val T by field_simp, abs_div, abs_of_pos T0, div_le_iff₀ T0]
    rw [show val N - R * val T = (val N - (A + val B + k) * y) + -(R * (val T - (val B + 1 + k))) by rw [← hr]; ring]
    have m : |-(R * (val T - (val B + 1 + k)))| ≤ 3 / 5 * (1 / 2 ^ 45) := by
      rw [abs_neg, abs_mul, abs_of_nonneg R0]; exact mul_le_mul r1 hT (abs_nonneg _) (by norm_num)
    refine ((abs_add_le _ _).trans (add_le_add n m)).trans ?_
    norm_num at T1 ⊢; linarith only [T1]
  have q2 := abs_le.1 q
  have q3 : |val N / val T| ≤ 1 := abs_le.2 ⟨by norm_num at q2 ⊢; linarith only [q2.1, R0], by norm_num at q2 ⊢; linarith only [q2.2, r1]⟩
  refine ⟨f4, by positivity, by norm_num, by rw [abs_of_nonneg R0]; linarith only [r1], ?_⟩
  have := (abs_add_le _ _).trans (add_le_add e4 q)
  rw [sub_add_sub_cancel] at this
  norm_num at this q3 ⊢
  linarith only [this, q3, t1000]

/-- The high part of a normalized pair. -/
theorem Dw.hi {k X : ℝ} {p : Pair} (h : Dw k p X) (n : Nm p) (hk : k ≤ 2 ^ 10) (X0 : 0 < X) : |val p.1 - X| ≤ 10001 / 10000 / 2 ^ 53 * X := by
  have e := h.err
  rw [abs_of_pos X0] at e
  have n : |val p.2| ≤ |val p.1| / 2 ^ 53 := n
  have e' : |val p.1 + val p.2 - X| ≤ 1 / 2 ^ 90 * X := e.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hk]) X0.le)
  have a := abs_le.1 e'
  have c := abs_le.1 n
  rcases abs_cases (val p.1) with q | q <;> rw [q.1] at c <;> exact abs_le.2 ⟨by
    linarith only [a.1, a.2, c.1, c.2, X0, q.2], by linarith only [a.1, a.2, c.1, c.2, X0, q.2]⟩

/-- The start: within `2^-13` of `S_60`. -/
private theorem seP_spec {a B Y : Binary64} (fa : Fin64 a) (fB : Fin64 B) (fY : Fin64 Y) (ha : |val a - A| ≤ 10001 / 10000 / 2 ^ 53 * A) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835)
    (h1 : 1 ≤ val B) (h8 : val B ≤ 8) (h0 : 0 < y) (hY : |val Y - y| ≤ 10001 / 10000 / 2 ^ 53 * y) (y1 : y ≤ 13 / 25) (g : (A + val B) * y ≤ 9)
    (h : 2 * (A + (val B - 1) / 2) * y ≤ val B * (1 + 1 / 2 ^ 40) * (2 - y)) :
    Fin64 (seP a B Y) ∧ |val (seP a B Y) - srS A (val B) y 60| ≤ 2 ^ 40 / 2 ^ 53 * srS A (val B) y 60 := by
  have A0 : 0 < A := by linarith only [hA]
  have B0 : 0 < val B := by linarith only [h1]
  have y1' : y < 1 := by linarith only [y1]
  obtain ⟨n, r0⟩ := srP_near hA h1 h8 h0 y1' h
  have o := srS_one A0 B0 h0 y1' 60
  have r1 : srr A (val B) y 61 ≤ 3 / 5 := by
    refine le_trans ?_ r0
    unfold srr
    have p : 0 < val B + 1 + ((60 : ℕ) : ℝ) := by positivity
    have q : 0 < val B + 1 + ((61 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ q p]
    push_cast
    have := mul_nonneg (by linarith only [hA] : 0 ≤ A - 1) h0.le
    linarith only [this]
  have ds : ∀ i ∈ [1, 2], Fin64 (B + dK i + dK 60) ∧ |val (B + dK i + dK 60) - (val B + i + 60)| ≤ 1 / 2 ^ 45 := by
    intro i hi
    have i2 : i < 62 ∧ (i : ℝ) ≤ 2 := by
      rcases List.mem_cons.1 hi with h | h
      · rw [h]; norm_num
      · rw [List.mem_singleton.1 h]; norm_num
    obtain ⟨f1, v1⟩ := dK_ok i2.1
    obtain ⟨f2, v2⟩ := dK_ok (k := 60) (by norm_num)
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [Nat.cast_ofNat] at v2
    have w : |val B + val (dK i)| ≤ 10 := by rw [v1]; exact abs_le.2 ⟨by linarith only [h1, i0], by linarith only [h8, i2.2]⟩
    obtain ⟨f3, -, e3⟩ := op_add fB f1 (w.trans (le_trans (by norm_num) b1000))
    have w2 : |val (B + dK i) + val (dK 60)| ≤ 71 := by
      have := (abs_add_le _ _).trans (add_le_add e3 w)
      rw [sub_add_cancel] at this
      rw [v2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)]
      linarith only [this, w, t1000]
    obtain ⟨f4, -, e4⟩ := op_add f3 f2 (w2.trans (le_trans (by norm_num) b1000))
    refine ⟨f4, ?_⟩
    have := (abs_add_le _ _).trans (add_le_add e4 e3)
    rw [v1, v2, show val (B + dK i + dK 60) - (val (B + dK i) + 60) + (val (B + dK i) - (val B + i)) = val (B + dK i + dK 60) - (val B + i + 60) by ring] at this
    rw [v1] at w; rw [v2] at w2
    linarith only [this, w, w2, t1000]
  obtain ⟨d1, e1⟩ := ds 1 (by norm_num)
  obtain ⟨d2, e2⟩ := ds 2 (by norm_num)
  obtain ⟨f60, v60⟩ := dK_ok (k := 60) (by norm_num)
  obtain ⟨f61, v61⟩ := dK_ok (k := 61) (by norm_num)
  have R := seR_spec (k := 60) fa fB fY ha hA hA' h1 h8 h0 hY y1 g f60 v60 (by norm_num) (by norm_num) d1 (by push_cast at e1 ⊢; exact e1) r0
  have R' := seR_spec (k := 61) fa fB fY ha hA hA' h1 h8 h0 hY y1 g f61 v61 (by norm_num) (by norm_num) d2 (by
    push_cast at e2 ⊢; rwa [show val B + 1 + 61 = val B + 2 + 60 by ring]) r1
  have z := seQ_spec R R' (srr_pos A0 B0 h0 _).le r0 (srr_pos A0 B0 h0 _).le r1
  have e : 1 / (1 - srr A (val B) y 60) + (srr A (val B) y 61 - srr A (val B) y 60) * srr A (val B) y 60 * (1 / (1 - srr A (val B) y 60)) ^ 3 = srP A (val B) y 60 := rfl
  rw [e] at z
  refine ⟨z.f, ?_⟩
  have := (abs_add_le _ _).trans (add_le_add z.h n)
  rw [sub_add_sub_cancel] at this
  unfold seP
  norm_num at this o ⊢
  linarith only [this, o]

/-- **The series.** -/
theorem seF_spec (b : Bool) {ap yp : Pair} {B : Binary64} (ha : Dw 0 ap A) (na : Nm ap) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (fB : Fin64 B)
    (h1 : 1 ≤ val B) (h8 : val B ≤ 8) (hy : 1 / 2 ^ 888 ≤ y) (y1 : y ≤ 13 / 25) (hyp : Dw (2 ^ 10) yp y) (ny : Nm yp)
    (h : 2 * (A + (val B - 1) / 2) * y ≤ val B * (1 + 1 / 2 ^ 40) * (2 - y)) :
    Da ((srE A (val B) y 60 + 1 / 100) / 2 ^ 53 * srS A (val B) y 0) (seF b ap B yp) (srS A (val B) y 0) ∧ Nm (seF b ap B yp) := by
  have h0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have A0 : 0 < A := by linarith only [hA]
  have B0 : 0 < val B := by linarith only [h1]
  have y1' : y < 1 := by linarith only [y1]
  have h' : A * y ≤ val B * (1 + 1 / 2 ^ 40) - val B * y + y / 2 := by
    have := mul_pos B0 h0
    linarith only [h, this]
  have g : (A + val B) * y ≤ 9 := by linarith only [h', h8, y1]
  have ha1 := ha.hi na (by norm_num) A0
  have hy1 := hyp.hi ny le_rfl h0
  have S13 := srS_le13 hA h1 h8 h0 y1 h'
  obtain ⟨f1, v1⟩ := dK_ok (k := 1) (by norm_num)
  rw [Nat.cast_one] at v1
  obtain ⟨p1, p2⟩ := seP_spec ha.fh fB hyp.fh ha1 hA hA' h1 h8 h0 hy1 y1 g h
  obtain ⟨a1, a2⟩ := yab_spec ha.fh fB hyp.fh ha1 hA hA' h1 h8 h0 hy1 g
  have w : |val B + val (dK 1)| ≤ 9 := by rw [v1, abs_of_pos (by linarith only [B0])]; linarith only [h8]
  obtain ⟨b1, b2, -⟩ := op_add fB f1 (w.trans (le_trans (by norm_num) b1000))
  have b3 : |val (B + dK 1) - (val B + 1)| ≤ 1 / 2 ^ 53 * (val B + 1) := by
    have p : 1 ≤ |val B + 1| := by rw [abs_of_pos (by linarith only [B0])]; linarith only [B0]
    have := rn_tight (z := val B + 1) (le_trans (by norm_num) p)
    rw [abs_of_pos (by linarith only [B0] : 0 < val B + 1)] at this
    rw [b2, v1]
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [B0]))
  obtain ⟨s1, s2, s3, s4, s5⟩ := sdL_spec b (s := (seP ap.1 B yp.1, dK 1)) hA h1 h8 h0 y1 h' b1 b3 hyp.fh hy1 a1 a2
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hy) p1 f1 v1 p2 52 le_rfl
  obtain ⟨e0, e1⟩ := srE_le A0 B0 h0 y1' S13 52
  have o8 := srS_one A0 B0 h0 y1' 8
  have o13 := S13 8
  obtain ⟨z1, z2⟩ := d64_zero
  have hs : Da ((srE A (val B) y 52 + 101 / 100) / 2 ^ 53 * srS A (val B) y 8)
      (((sdL b (B + dK 1) (yp.1 * (ap.1 + B)) yp.1 (seP ap.1 B yp.1, dK 1) 52).1 / (sdL b (B + dK 1) (yp.1 * (ap.1 + B)) yp.1 (seP ap.1 B yp.1, dK 1) 52).2), d64 0)
      (srS A (val B) y 8) := by
    generalize sdL b (B + dK 1) (yp.1 * (ap.1 + B)) yp.1 (seP ap.1 B yp.1, dK 1) 52 = s at *
    rw [show 60 - 52 = 8 by norm_num] at s5
    generalize srS A (val B) y 8 = S at *
    generalize srE A (val B) y 52 = E at *
    have q0 : 0 < val s.2 := by linarith only [s3]
    have r : |val s.1 / val s.2 - S| ≤ E / 2 ^ 53 * S := by
      rw [show val s.1 / val s.2 - S = (val s.1 - val s.2 * S) / val s.2 by field_simp, abs_div, abs_of_pos q0, div_le_iff₀ q0]
      linarith only [s5]
    have m := mul_le_mul_of_nonneg_right e1 (by linarith only [o8] : 0 ≤ S)
    have r2 : |val s.1 / val s.2| ≤ (1 + 1 / 2 ^ 12) * S := by
      have := (abs_add_le _ _).trans (add_le_add r (abs_of_pos (by linarith only [o8] : 0 < S)).le)
      rw [sub_add_cancel] at this
      linarith only [this, m, o8]
    obtain ⟨f, v⟩ := div_ok s1 s2 q0.ne' (r2.trans (by norm_num; linarith only [o13]))
    refine ⟨f, z1, by change |val (d64 0)| ≤ _; rw [z2, abs_zero]; positivity, ?_⟩
    change |val (s.1 / s.2) + val (d64 0) - S| ≤ _
    rw [z2, add_zero, v]
    have := (abs_add_le _ _).trans (add_le_add (rerr (val s.1 / val s.2)) r)
    rw [sub_add_sub_cancel] at this
    norm_num at r2 this ⊢
    linarith only [this, r2, o8, t1000]
  have hq : Dw 0 (dK 1, d64 0) 1 := by have := (Dw.single f1 z1 z2).1; rwa [v1] at this
  obtain ⟨Q, q1, q2, q3, q4⟩ := spL_spec b (yp := yp) (y := y) (s := ((_, d64 0), (dK 1, d64 0))) ha na hA hA' fB h1 h8 h0 y1 h' hy hyp hs hq 8 le_rfl
  obtain ⟨e0', e1'⟩ := srE_le A0 B0 h0 y1' S13 60
  have o0 := srS_one A0 B0 h0 y1' 0
  have o0' := S13 0
  rw [ite_eq_right (by norm_num), add_zero, show 52 + 8 = 60 by norm_num, show 8 - 8 = 0 by norm_num] at q4
  change Da _ (pDivN b _ _) _ ∧ Nm (pDivN b _ _)
  generalize spL b B (spAB ap B) yp ((_, d64 0), (dK 1, d64 0)) 8 = s at *
  generalize srS A (val B) y 0 = S at *
  generalize srE A (val B) y 60 = E at *
  have Q0 : 0 < Q := by linarith only [q1]
  have r : |(val s.1.1 + val s.1.2) / Q - S| ≤ E / 2 ^ 53 * S := by
    rw [show (val s.1.1 + val s.1.2) / Q - S = (val s.1.1 + val s.1.2 - Q * S) / Q by field_simp, abs_div, abs_of_pos Q0, div_le_iff₀ Q0]
    linarith only [q4.err]
  have m := mul_le_mul_of_nonneg_right e1' (by linarith only [o0] : 0 ≤ S)
  have r' := abs_le.1 r
  have r1 : S / 2 ≤ (val s.1.1 + val s.1.2) / Q := by linarith only [m, r'.1, o0]
  have r2 : (val s.1.1 + val s.1.2) / Q ≤ 2 * S := by linarith only [m, r'.2, o0]
  have hp : Dw 0 s.1 (val s.1.1 + val s.1.2) := q4.self
  generalize val s.1.1 + val s.1.2 = P at *
  have P1 : 1 / 2 * Q ≤ P := by have := (le_div_iff₀ Q0).1 r1; nlinarith only [this, o0, Q0]
  have P2 : P ≤ 26 * Q := by have := (div_le_iff₀ Q0).1 r2; nlinarith only [this, o0', Q0]
  have P0 : 0 < P := by linarith only [P1, Q0]
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 := by norm_num
  have b2 : (2 : ℝ) ^ 60 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have q2 : Q ≤ 2 ^ 32 := q2
  have rg : ∀ {x : ℝ}, 1 / 2 ≤ x → x ≤ 2 ^ 60 → Rg x := fun {x} h1 h2 => by
    have : 0 < x := by linarith only [h1]
    exact ⟨by rw [abs_of_pos this]; exact b1.trans h1, by rw [abs_of_pos this]; exact h2.trans b2⟩
  obtain ⟨d, n⟩ := Dw.div b hp q3 (by norm_num) (by norm_num) le_rfl (by norm_num) (rg (by linarith only [P1, q1]) (by norm_num at q2 ⊢; linarith only [P2, q2]))
    (rg (by linarith only [q1]) (q2.trans (by norm_num))) (rg (by linarith only [r1, o0]) (by norm_num; linarith only [r2, o0']))
  refine ⟨(Da.to d r).mono ?_, n⟩
  rw [abs_of_pos (by linarith only [r1, o0] : 0 < P / Q)]
  norm_num
  linarith only [r2, o0]

end Mathri.Special.BetaincReg.F64
