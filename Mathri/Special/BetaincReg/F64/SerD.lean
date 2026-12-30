/-
The series of the binary64 `betainc_reg` in doubles, `p/q` near `S_60` to `p/q` near `S_8`: one step (`sdS`), its error (`sdS_spec`) and the 52 steps
(`sdL_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.SerCell
public import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The doubles 0 to 61. -/
def dKs : List ℕ := [
  0x0000000000000000, 0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000, 0x4014000000000000, 0x4018000000000000, 0x401c000000000000,
  0x4020000000000000, 0x4022000000000000, 0x4024000000000000, 0x4026000000000000, 0x4028000000000000, 0x402a000000000000, 0x402c000000000000, 0x402e000000000000,
  0x4030000000000000, 0x4031000000000000, 0x4032000000000000, 0x4033000000000000, 0x4034000000000000, 0x4035000000000000, 0x4036000000000000, 0x4037000000000000,
  0x4038000000000000, 0x4039000000000000, 0x403a000000000000, 0x403b000000000000, 0x403c000000000000, 0x403d000000000000, 0x403e000000000000, 0x403f000000000000,
  0x4040000000000000, 0x4040800000000000, 0x4041000000000000, 0x4041800000000000, 0x4042000000000000, 0x4042800000000000, 0x4043000000000000, 0x4043800000000000,
  0x4044000000000000, 0x4044800000000000, 0x4045000000000000, 0x4045800000000000, 0x4046000000000000, 0x4046800000000000, 0x4047000000000000, 0x4047800000000000,
  0x4048000000000000, 0x4048800000000000, 0x4049000000000000, 0x4049800000000000, 0x404a000000000000, 0x404a800000000000, 0x404b000000000000, 0x404b800000000000,
  0x404c000000000000, 0x404c800000000000, 0x404d000000000000, 0x404d800000000000, 0x404e000000000000, 0x404e800000000000]
def dK (k : ℕ) : Binary64 := d64 (dKs.getD k 0)

theorem dK_ok {k : ℕ} (hk : k < 62) : Fin64 (dK k) ∧ val (dK k) = k := by
  have h : ∀ k < 62, ivOK (BitVec.ofNat 64 (dKs.getD k 0)) = true ∧ (BitVec.ofNat 64 (dKs.getD k 0)).toNat = dKs.getD k 0 ∧
      iv (BitVec.ofNat 64 (dKs.getD k 0)) = k * 2 ^ 130 := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := h k hk
  have v := ivOK_spec h1
  have f := (of_decodes h1).1
  rw [h3] at v
  change Fin64 (d64 (BitVec.ofNat 64 (dKs.getD k 0)).toNat) at f
  rw [h2] at f v
  refine ⟨f, ?_⟩
  push_cast at v
  change val (d64 (dKs.getD k 0)) = k
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ 130 ≠ 0) (by rw [← v]; ring)

/-- One step on `p/q`: `K` the double `k`, `B1` near `B + 1`, `a` near `(A + B)·y`. -/
def sdS (b : Bool) (B1 a y K : Binary64) (s : Pair) : Pair :=
  let Q := (B1 + K) * s.2
  (pFm b (a + K * y) s.1 Q, Q)

/-- The steps from `k = 59` down. -/
def sdL (b : Bool) (B1 a y : Binary64) (s : Pair) : ℕ → Pair
  | 0 => s
  | j + 1 => sdS b B1 a y (dK (59 - j)) (sdL b B1 a y s j)

/-- A product added to a double, without cancellation. -/
private theorem pFm_pos (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : 0 ≤ val x * val y) (h2 : 0 ≤ val z)
    (h3 : val x * val y ≤ 2 ^ 980) (h4 : val z ≤ 2 ^ 980) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤
      1 / 2 ^ 53 * (val x * val y + val z) + (1 / 2 ^ 53 + 1 / 2 ^ 106) * (val x * val y) + 3 / 2 ^ 1000 := by
  have big : (2 : ℝ) ^ 980 * 8 ≤ 2 ^ 1000 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have t2 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have o : (1 : ℝ) ≤ 2 ^ 980 := one_le_pow₀ (by norm_num)
  cases b
  · have e : pFm false x y z = x * y + z := rfl
    rw [e]
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (by rw [abs_of_nonneg h1]; linarith only [h3, big, o])
    rw [abs_of_nonneg h1] at e1
    have a := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
    rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring, abs_of_nonneg (add_nonneg h1 h2)] at a
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (by linarith only [a, e1, h3, h4, big, t1, o])
    have d := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at d
    refine ⟨f2, ?_⟩
    rw [show (3 : ℝ) / 2 ^ 1000 = 3 * (1 / 2 ^ 1000) by ring]
    generalize (1 : ℝ) / 2 ^ 1000 = τ at *
    linarith only [d, e1, e2, a, h1, t2]
  · have e : pFm true x y z = ExecFloat.Binary.fma x y z := rfl
    rw [e]
    obtain ⟨f, e1⟩ := op_fma fx fy fz (by rw [abs_of_nonneg (add_nonneg h1 h2)]; linarith only [h3, h4, big, o])
    rw [abs_of_nonneg (add_nonneg h1 h2)] at e1
    refine ⟨f, e1.trans ?_⟩
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 106) h1
    rw [show (3 : ℝ) / 2 ^ 1000 = 3 * (1 / 2 ^ 1000) by ring]
    linarith only [this, t2]

/-- The relative error of a product. -/
theorem rel {x X y Y α β : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (α0 : 0 ≤ α) (h1 : |x - X| ≤ α * X) (h2 : |y - Y| ≤ β * Y) :
    |x * y - X * Y| ≤ (α + β + α * β) * (X * Y) := by
  have a1 : |(x - X) * Y| ≤ α * X * Y := by rw [abs_mul, abs_of_nonneg hY]; exact mul_le_mul_of_nonneg_right h1 hY
  have a2 : |X * (y - Y)| ≤ X * (β * Y) := by rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left h2 hX
  have a3 : |(x - X) * (y - Y)| ≤ α * X * (β * Y) := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg α0 hX)
  have b := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
  rw [show (x - X) * Y + X * (y - Y) + (x - X) * (y - Y) = x * y - X * Y by ring] at b
  linarith only [b]

/-- The step in real numbers: `g` for `a + k·y`, `T` for `B + 1 + k`, `Q` for the product `T·q`, `G/t = r`, `S = 1 + r·S'`. -/
private theorem step_real {g G T t Q q p p' r S' S ε : ℝ} (G0 : 0 ≤ G) (t1 : 1 ≤ t) (q1 : 1 ≤ q) (S0 : 0 ≤ S') (S1 : S' ≤ 2 ^ 10) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2 ^ 13)
    (hr : r * t = G) (hS : S = 1 + r * S') (hg : |g - G| ≤ 5001 / 1000 / 2 ^ 53 * G + 1 / 2 ^ 900) (hT : |T - t| ≤ 2001 / 1000 / 2 ^ 53 * t)
    (hQ : |Q - T * q| ≤ 1 / 2 ^ 53 * (T * q) + 1 / 2 ^ 1000) (hp : |p - q * S'| ≤ ε * (q * S'))
    (hp' : |p' - (g * p + Q)| ≤ 1 / 2 ^ 53 * (g * p + Q) + (1 / 2 ^ 53 + 1 / 2 ^ 106) * (g * p) + 3 / 2 ^ 1000) :
    |p' - Q * S| ≤ ((1 - 1 / S) * (ε + 901 / 100 / 2 ^ 53) + 101 / 100 / 2 ^ 53) * (Q * S) ∧ 1 / 2 * t * q ≤ Q ∧ Q ≤ 2 * t * q := by
  have t0 : 0 < t := by linarith only [t1]
  have q0 : 0 < q := by linarith only [q1]
  have r0 : 0 ≤ r := by
    have : 0 ≤ r * t := by rw [hr]; exact G0
    exact nonneg_of_mul_nonneg_left this t0
  have tq : 1 ≤ t * q := one_le_mul_of_one_le_of_one_le t1 q1
  have u1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have u2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the denominator
  have a1 : |T * q - t * q| ≤ 2001 / 1000 / 2 ^ 53 * (t * q) := by
    rw [← sub_mul, abs_mul, abs_of_pos q0]
    have := mul_le_mul_of_nonneg_right hT q0.le
    linarith only [this]
  have a1' := abs_le.1 a1
  have a2 : |Q - t * q| ≤ 3002 / 1000 / 2 ^ 53 * (t * q) := by
    have h := abs_le.1 hQ
    refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num at h a1' u1 tq ⊢
    · linarith only [h.1, a1'.1, a1'.2, u1, tq]
    · linarith only [h.2, a1'.1, a1'.2, u1, tq]
  obtain ⟨m, hm⟩ : ∃ m, m = t * q := ⟨_, rfl⟩
  rw [← hm] at a2 tq
  have a2' := abs_le.1 a2
  have Q0 : 0 < Q := by norm_num at a2' ⊢; linarith only [a2'.1, tq]
  -- the first term
  obtain ⟨X, hX⟩ : ∃ X, X = r * S' := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have M0 : 0 ≤ m * X := mul_nonneg (by linarith only [tq]) X0
  have b1 : |(g - G) * p| ≤ 5001 / 1000 / 2 ^ 53 * (1 + ε) * (m * X) + 1 / 2 ^ 180 * m := by
    have pb : |p| ≤ (1 + ε) * (q * S') := by
      have := (abs_sub_abs_le_abs_sub p (q * S')).trans hp
      rw [abs_of_nonneg (mul_nonneg q0.le S0)] at this
      linarith only [this]
    rw [abs_mul]
    refine (mul_le_mul hg pb (abs_nonneg _) (by positivity)).trans ?_
    have e : G * (q * S') = m * X := by rw [hm, hX, ← hr]; ring
    have c1 : q * S' ≤ m * 2 ^ 10 := by
      rw [hm]
      exact mul_le_mul (le_mul_of_one_le_left q0.le t1) S1 S0 (by positivity)
    have c2 : (1 + ε) * (q * S') ≤ 2 * (m * 2 ^ 10) := mul_le_mul (by linarith only [ε1, (by norm_num : (1 : ℝ) / 2 ^ 13 ≤ 1)]) c1 (mul_nonneg q0.le S0) (by norm_num)
    have c3 := mul_le_mul u2 c2 (by positivity) (by positivity)
    have c4 : (1 : ℝ) / 2 ^ 200 * (2 * (m * 2 ^ 10)) ≤ 1 / 2 ^ 180 * m := by
      rw [show (1 : ℝ) / 2 ^ 200 * (2 * (m * 2 ^ 10)) = 1 / 2 ^ 189 * m by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [tq])
    rw [show (5001 / 1000 / 2 ^ 53 * G + 1 / 2 ^ 900) * ((1 + ε) * (q * S')) = 5001 / 1000 / 2 ^ 53 * (1 + ε) * (G * (q * S')) + 1 / 2 ^ 900 *
      ((1 + ε) * (q * S')) by ring, e]
    exact add_le_add (le_refl _) (c3.trans c4)
  have b2 : |G * p - m * X| ≤ ε * (m * X) := by
    have e : G * p - m * X = G * (p - q * S') := by rw [hm, hX, ← hr]; ring
    rw [e, abs_mul, abs_of_nonneg G0]
    refine (mul_le_mul_of_nonneg_left hp G0).trans (le_of_eq ?_)
    rw [hm, hX, ← hr]; ring
  have b3 : |g * p - m * X| ≤ (ε + 5001 / 1000 / 2 ^ 53 * (1 + ε)) * (m * X) + 1 / 2 ^ 180 * m := by
    have := (abs_add_le ((g - G) * p) (G * p - m * X)).trans (add_le_add b1 b2)
    rw [show (g - G) * p + (G * p - m * X) = g * p - m * X by ring] at this
    linarith only [this]
  -- everything against `Q`
  have c1 : |m * X - Q * X| ≤ 3003 / 1000 / 2 ^ 53 * (Q * X) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg X0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ X0
    rw [abs_sub_comm]
    refine a2.trans ?_
    norm_num at a2' ⊢; linarith only [a2'.1, tq]
  have mQ : m ≤ 2 * Q := by norm_num at a2' ⊢; linarith only [a2'.1, tq]
  have QX : 0 ≤ Q * X := mul_nonneg Q0.le X0
  have SX : S = 1 + X := by rw [hS, hX]
  have S1 : 0 < S := by linarith only [SX, X0]
  have w : (1 - 1 / S) * (Q * S) = Q * X := by
    rw [SX]; have : 1 + X ≠ 0 := by linarith only [X0]
    field_simp; ring
  have QS : Q * S = Q + Q * X := by rw [SX]; ring
  have c1' := abs_le.1 c1
  have MX : m * X ≤ (1 + 3003 / 1000 / 2 ^ 53) * (Q * X) := by linarith only [c1'.2]
  have εQ := mul_le_mul_of_nonneg_right ε1 QX
  have d1 : (ε + 5001 / 1000 / 2 ^ 53 * (1 + ε)) * (m * X) ≤ (ε + 5003 / 1000 / 2 ^ 53) * (Q * X) := by
    refine (mul_le_mul_of_nonneg_left MX (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ QX
    norm_num at ε1 ⊢
    linarith only [ε1, ε0]
  have b4 : |g * p - Q * X| ≤ (ε + 8007 / 1000 / 2 ^ 53) * (Q * X) + 1 / 2 ^ 179 * Q := by
    have := (abs_add_le (g * p - m * X) (m * X - Q * X)).trans (add_le_add b3 c1)
    rw [show g * p - m * X + (m * X - Q * X) = g * p - Q * X by ring] at this
    refine this.trans ?_
    linarith only [d1, mQ, QX]
  have b4' := abs_le.1 b4
  have gp : g * p ≤ (1 + 1 / 2 ^ 12) * (Q * X) + 1 / 2 ^ 179 * Q := by
    norm_num at b4' εQ ⊢; linarith only [b4'.2, εQ, QX]
  refine ⟨?_, by rw [mul_assoc, ← hm]; norm_num at a2' ⊢; linarith only [a2'.1, tq], by rw [mul_assoc, ← hm]; norm_num at a2' ⊢; linarith only [a2'.2, tq]⟩
  have f := (abs_add_le (p' - (g * p + Q)) (g * p - Q * X)).trans (add_le_add hp' b4)
  rw [show p' - (g * p + Q) + (g * p - Q * X) = p' - Q * S by rw [QS]; ring] at f
  refine f.trans ?_
  rw [show ((1 - 1 / S) * (ε + 901 / 100 / 2 ^ 53) + 101 / 100 / 2 ^ 53) * (Q * S) = (ε + 901 / 100 / 2 ^ 53) * ((1 - 1 / S) * (Q * S)) + 101 / 100 / 2 ^ 53 *
    (Q * S) by ring, w, QS]
  have Q1 : 1 ≤ 2 * Q := by linarith only [mQ, tq]
  have t3 : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 190 * Q := by linarith only [u1, Q1]
  generalize (3 : ℝ) / 2 ^ 1000 = τ at *
  linarith only [gp, QX, Q1, t3, Q0]

variable {A B y : ℝ}

/-- `S_k` is not large. -/
theorem srS_le13 (hA : 8 ≤ A) (h1 : 1 ≤ B) (h8 : B ≤ 8) (h0 : 0 < y) (y1 : y ≤ 13 / 25) (h : A * y ≤ B * (1 + 1 / 2 ^ 40) - B * y + y / 2) (k : ℕ) : srS A B y
    k ≤ 13 := by
  refine (srS_le (ρ := 12 / 13) (by linarith only [hA]) (by linarith only [h1]) h0 (by linarith only [y1]) (by norm_num) fun j _ => ?_).trans (by norm_num)
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  unfold srr
  rw [div_le_div_iff₀ (by linarith only [h1, j0]) (by norm_num)]
  have := mul_le_mul_of_nonneg_left y1 j0
  linarith only [h, this, y1, h8, j0]

/-- The errors stay below their start. -/
theorem srE_le (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) (h : ∀ k, srS A B y k ≤ 13) : ∀ j, 0 ≤ srE A B y j ∧ srE A B y j ≤ 2 ^ 40
  | 0 => ⟨by rw [srE]; positivity, by rw [srE]⟩
  | j + 1 => by
    obtain ⟨e0, e1⟩ := srE_le hA hB h0 h1 h j
    have s1 := srS_one hA hB h0 h1 (59 - j)
    have w0 : 1 / srS A B y (59 - j) ≤ 1 := (div_le_one (by linarith only [s1])).2 s1
    have w1 : 1 / 13 ≤ 1 / srS A B y (59 - j) := one_div_le_one_div_of_le (by linarith only [s1]) (h _)
    have c : 0 ≤ srC j ∧ srC j ≤ 10 := by unfold srC; split_ifs <;> norm_num
    have a : 0 ≤ srA j ∧ srA j ≤ 2 := by unfold srA; split_ifs <;> norm_num
    rw [srE]
    refine ⟨add_nonneg (mul_nonneg (by linarith only [w0]) (add_nonneg e0 c.1)) a.1, ?_⟩
    have m := mul_le_mul (by linarith only [w1] : 1 - 1 / srS A B y (59 - j) ≤ 12 / 13) (add_le_add e1 c.2) (add_nonneg e0 c.1) (by norm_num)
    refine (add_le_add m a.2).trans (by norm_num)

/-- **The steps in doubles.** -/
theorem sdL_spec (b : Bool) {B1 a Y : Binary64} {s : Pair} (hA : 8 ≤ A) (h1 : 1 ≤ B) (h8 : B ≤ 8) (h0 : 0 < y) (y1 : y ≤ 13 / 25)
    (h : A * y ≤ B * (1 + 1 / 2 ^ 40) - B * y + y / 2) (fB : Fin64 B1) (hB : |val B1 - (B + 1)| ≤ 1 / 2 ^ 53 * (B + 1)) (fY : Fin64 Y)
    (hY : |val Y - y| ≤ 10001 / 10000 / 2 ^ 53 * y) (fa : Fin64 a) (ha : |val a - (A + B) * y| ≤ 40005 / 10000 / 2 ^ 53 * ((A + B) * y) + 1 / 2 ^ 950)
    (hy : 1 / 2 ^ 890 ≤ y) (f1 : Fin64 s.1) (f2 : Fin64 s.2) (s2 : val s.2 = 1) (hs : |val s.1 - srS A B y 60| ≤ 2 ^ 40 / 2 ^ 53 * srS A B y 60) : ∀ j ≤ 52,
    Fin64 (sdL b B1 a Y s j).1 ∧ Fin64 (sdL b B1 a Y s j).2 ∧ 1 ≤ val (sdL b B1 a Y s j).2 ∧ val (sdL b B1 a Y s j).2 ≤ 2 ^ (8 * j) ∧
      |val (sdL b B1 a Y s j).1 - val (sdL b B1 a Y s j).2 * srS A B y (60 - j)| ≤ srE A B y j / 2 ^ 53 * (val (sdL b B1 a Y s j).2 * srS A B y (60 - j))
  | 0, _ => by
    refine ⟨f1, f2, by rw [sdL, s2], by rw [sdL, s2]; norm_num, ?_⟩
    rw [sdL, s2, one_mul, srE]; exact hs
  | j + 1, hj => by
    have A0 : 0 < A := by linarith only [hA]
    have B0 : 0 < B := by linarith only [h1]
    have y1' : y < 1 := by linarith only [y1]
    have S13 := srS_le13 hA h1 h8 h0 y1 h
    obtain ⟨p1, p2, p3, p4, p5⟩ := sdL_spec b hA h1 h8 h0 y1 h fB hB fY hY fa ha hy f1 f2 s2 hs j (by omega)
    obtain ⟨e0, e1⟩ := srE_le A0 B0 h0 y1' S13 j
    obtain ⟨fK, vK⟩ := dK_ok (k := 59 - j) (by omega)
    have K0 : (0 : ℝ) ≤ (59 - j : ℕ) := Nat.cast_nonneg _
    have K1 : ((59 - j : ℕ) : ℝ) ≤ 59 := by exact_mod_cast Nat.sub_le 59 j
    have i1 : 60 - (j + 1) = 59 - j := by omega
    have i2 : 60 - j = 59 - j + 1 := by omega
    rw [i2] at p5
    rw [i1, sdL]
    have st := srS_step A0 B0 h0 y1' (59 - j)
    have o' := srS_one A0 B0 h0 y1' (59 - j + 1)
    have s13 := S13 (59 - j + 1)
    have r0 := (srr_pos A0 B0 h0 (59 - j)).le
    have hr : srr A B y (59 - j) * (B + 1 + (59 - j : ℕ)) = (A + B + (59 - j : ℕ)) * y := by
      unfold srr; field_simp [(by linarith only [h1, K0] : B + 1 + ((59 - j : ℕ) : ℝ) ≠ 0)]
    have e' : srE A B y (j + 1) / 2 ^ 53 = (1 - 1 / srS A B y (59 - j)) * (srE A B y j / 2 ^ 53 + 901 / 100 / 2 ^ 53) + 101 / 100 / 2 ^ 53 := by
      rw [srE, srC, srA, ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    generalize ((59 - j : ℕ) : ℝ) = k at *
    generalize dK (59 - j) = K at *
    generalize sdL b B1 a Y s j = u at *
    generalize srS A B y (59 - j + 1) = S' at *
    generalize srS A B y (59 - j) = S at *
    generalize srr A B y (59 - j) = r at *
    have big : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have t0 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 50 = 1 / 2 ^ 950 := by norm_num
    have t1 : (1 : ℝ) / 2 ^ 950 * 2 ^ 50 = 1 / 2 ^ 900 := by norm_num
    have t2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := by norm_num
    have t3 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
    have G2 : (A + B) * y ≤ 9 := by linarith only [h, h8, y1]
    have G0 : 0 ≤ (A + B) * y := by positivity
    have ky0 : 0 ≤ k * y := mul_nonneg K0 h0.le
    have ky1 : k * y ≤ 59 * 1 := mul_le_mul K1 y1'.le h0.le (by norm_num)
    have hB' := abs_le.1 hB
    -- `t`
    obtain ⟨g1, -, g2⟩ := op_add fB fK (by rw [vK]; refine (abs_le.2 ⟨?_, ?_⟩ : _ ≤ (2 : ℝ) ^ 20).trans big <;> linarith only [hB'.1, hB'.2, K0, K1, h1, h8])
    have T1 : |val (B1 + K) - (B + 1 + k)| ≤ 2001 / 1000 / 2 ^ 53 * (B + 1 + k) := by
      rw [vK] at g2
      have v : |val B1 + k| ≤ (1 + 1 / 2 ^ 53) * (B + 1 + k) := abs_le.2 ⟨by linarith only [hB'.1, K0, h1], by linarith only [hB'.2, K0]⟩
      have := (abs_add_le (val (B1 + K) - (val B1 + k)) (val B1 - (B + 1))).trans (add_le_add g2 hB)
      rw [show val (B1 + K) - (val B1 + k) + (val B1 - (B + 1)) = val (B1 + K) - (B + 1 + k) by ring] at this
      linarith only [this, v, K0, h1, t0, t1, t2, t3]
    have T1' := abs_le.1 T1
    -- `a + k·y`
    have ky2 : |k * val Y - k * y| ≤ 10001 / 10000 / 2 ^ 53 * (k * y) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg K0]
      have := mul_le_mul_of_nonneg_left hY K0
      linarith only [this]
    have ky2' := abs_le.1 ky2
    have kY : |k * val Y| ≤ (1 + 2 / 2 ^ 53) * (k * y) := abs_le.2 ⟨by linarith only [ky2'.1, ky0], by linarith only [ky2'.2, ky0]⟩
    obtain ⟨g3, -, g4⟩ := op_mul fK fY (by rw [vK]; linarith only [kY, ky1, big])
    rw [vK] at g4
    have k3 : |val (K * Y) - k * y| ≤ 20003 / 10000 / 2 ^ 53 * (k * y) + 1 / 2 ^ 1000 := by
      have := (abs_add_le (val (K * Y) - k * val Y) (k * val Y - k * y)).trans (add_le_add g4 ky2)
      rw [show val (K * Y) - k * val Y + (k * val Y - k * y) = val (K * Y) - k * y by ring] at this
      linarith only [this, kY, ky0]
    have k3' := abs_le.1 k3
    have ha' := abs_le.1 ha
    have v : |val a + val (K * Y)| ≤ (1 + 5 / 2 ^ 53) * ((A + B + k) * y) + 2 * (1 / 2 ^ 950) :=
      abs_le.2 ⟨by linarith only [ha'.1, k3'.1, ky0, G0, t0, t3], by linarith only [ha'.2, k3'.2, ky0, G0, t0, t3]⟩
    obtain ⟨g5, -, g6⟩ := op_add fa g3 (v.trans (by linarith only [G2, ky1, big, t1, t2]))
    have G1 : |val (a + K * Y) - (A + B + k) * y| ≤ 5001 / 1000 / 2 ^ 53 * ((A + B + k) * y) + 1 / 2 ^ 900 := by
      have := (abs_add_le (val (a + K * Y) - (val a + val (K * Y))) (val a - (A + B) * y + (val (K * Y) - k * y))).trans
        (add_le_add g6 ((abs_add_le _ _).trans (add_le_add ha k3)))
      rw [show val (a + K * Y) - (val a + val (K * Y)) + (val a - (A + B) * y + (val (K * Y) - k * y)) = val (a + K * Y) - (A + B + k) * y by ring] at this
      linarith only [this, v, ky0, G0, t0, t1, t3]
    have G1' := abs_le.1 G1
    -- `Q`
    have q38 : val u.2 ≤ 2 ^ 416 := p4.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have b980 : (2 : ℝ) ^ 416 * 2 ^ 20 ≤ 2 ^ 980 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have b1000 : (2 : ℝ) ^ 980 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have Tp : 1 ≤ val (B1 + K) ∧ val (B1 + K) ≤ 100 := ⟨by linarith only [T1'.1, K0, h1], by linarith only [T1'.2, K1, h8]⟩
    have q0 : 0 < val u.2 := by linarith only [p3]
    have Tq0 : 0 ≤ val (B1 + K) * val u.2 := mul_nonneg (by linarith only [Tp.1]) q0.le
    have Tq1 : val (B1 + K) * val u.2 ≤ 100 * 2 ^ 416 := mul_le_mul Tp.2 q38 q0.le (by norm_num)
    obtain ⟨g7, -, g8⟩ := op_mul g1 p2 (by rw [abs_of_nonneg Tq0]; linarith only [Tq1, b980, b1000])
    rw [abs_of_nonneg Tq0] at g8
    -- `p`
    have ε1 : srE A B y j / 2 ^ 53 ≤ 1 / 2 ^ 13 := (div_le_div_of_nonneg_right e1 (by positivity)).trans (by norm_num)
    have ε0 : 0 ≤ srE A B y j / 2 ^ 53 := by positivity
    generalize srE A B y j / 2 ^ 53 = ε at *
    have p5' := abs_le.1 p5
    have qS0 : 0 ≤ val u.2 * S' := mul_nonneg q0.le (by linarith only [o'])
    have qS1 : val u.2 * S' ≤ 2 ^ 416 * 13 := mul_le_mul q38 s13 (by linarith only [o']) (by positivity)
    have εq := mul_le_mul_of_nonneg_right ε1 qS0
    have pp : 0 ≤ val u.1 ∧ val u.1 ≤ 2 ^ 416 * 26 := ⟨by linarith only [p5'.1, εq, qS0], by linarith only [p5'.2, εq, qS1, qS0]⟩
    have t4 : (1 : ℝ) / 2 ^ 900 * 2 ^ 10 = 1 / 2 ^ 890 := by norm_num
    have gG : y ≤ (A + B + k) * y := le_mul_of_one_le_left h0.le (by linarith only [hA, h1, K0])
    have gp : 0 ≤ val (a + K * Y) ∧ val (a + K * Y) ≤ 100 :=
      ⟨by linarith only [G1'.1, gG, hy, t4, h0], by linarith only [G1'.2, G2, ky1, t2]⟩
    have m0 := mul_nonneg gp.1 pp.1
    have m1 : val (a + K * Y) * val u.1 ≤ 100 * (2 ^ 416 * 26) := mul_le_mul gp.2 pp.2 pp.1 (by norm_num)
    have g8' := abs_le.1 g8
    have Q1 : val ((B1 + K) * u.2) ≤ 2 ^ 980 := by linarith only [g8'.2, Tq0, Tq1, b980, t2, t0, t3]
    have Q0 : 0 ≤ val ((B1 + K) * u.2) := by
      have : 1 ≤ val (B1 + K) * val u.2 := one_le_mul_of_one_le_of_one_le Tp.1 p3
      linarith only [g8'.1, this, t2, t0, t3]
    obtain ⟨g9, ga⟩ := pFm_pos b g5 p1 g7 m0 Q0 (by linarith only [m1, b980]) Q1
    obtain ⟨z1, z2, z3⟩ := step_real (r := r) (S := S) (by linarith only [G0, ky0]) (by linarith only [h1, K0]) p3 (by linarith only [o']) (by linarith only [s13]) ε0 ε1
      hr st G1 T1 g8 p5 ga
    have tk : 2 ≤ B + 1 + k := by linarith only [h1, K0]
    refine ⟨g9, g7, ?_, ?_, ?_⟩
    · have := mul_le_mul tk p3 zero_le_one (by linarith only [tk])
      exact le_trans (by linarith only [this]) z2
    · refine z3.trans ?_
      have := mul_le_mul (by linarith only [K1, h8] : 2 * (B + 1 + k) ≤ 2 ^ 8) p4 q0.le (by norm_num)
      rwa [← pow_add, show 8 + 8 * j = 8 * (j + 1) by ring] at this
    · rw [e']; exact z1

end Mathri.Special.BetaincReg.F64
