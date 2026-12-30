/-
The series of the small form of the binary64 `betainc_reg` (`F64.SmallReal`): `smB`, the pair `B·H` from the pairs `S = l·y` and `y`,
within `17/25·B` units of `2^-53` (`smB_spec`). The first coefficient, `(1-A)·y = -S + y·(1+B)/2`, and `1/(1+B)` are pairs, the other 15 terms doubles.
-/
module

public import Mathri.Special.BetaincReg.F64.SmallReal
public import Mathri.Special.BetaincReg.F64.DWDiv
public import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.Special.F64.NearU
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-! ## The program -/

/-- `h ← (1/(B+k) + h)·((g + (k-1)·y)/k)`; `K`, `K1` are `k` and `k - 1`. -/
def smStep (g y B : Binary64) (h : Binary64) (K : ℕ × ℕ) : Binary64 :=
  (d64 0x3ff0000000000000 / (B + d64 K.1) + h) * ((g + d64 K.2 * y) / d64 K.1)

/-- `(k, k-1)` for `k = 16, …, 2`. -/
def smK : List (ℕ × ℕ) :=
  [(0x4030000000000000, 0x402e000000000000), (0x402e000000000000, 0x402c000000000000), (0x402c000000000000, 0x402a000000000000),
   (0x402a000000000000, 0x4028000000000000), (0x4028000000000000, 0x4026000000000000), (0x4026000000000000, 0x4024000000000000),
   (0x4024000000000000, 0x4022000000000000), (0x4022000000000000, 0x4020000000000000), (0x4020000000000000, 0x401c000000000000),
   (0x401c000000000000, 0x4018000000000000), (0x4018000000000000, 0x4014000000000000), (0x4014000000000000, 0x4010000000000000),
   (0x4010000000000000, 0x4008000000000000), (0x4008000000000000, 0x4000000000000000), (0x4000000000000000, 0x3ff0000000000000)]

/-- The first coefficient, not above `-2^-100`: so small a term of the sum is without effect. -/
def smG (b : Bool) (S y oh : Pair) : Pair :=
  let g := pAd2 (pNeg S) (pMul b y oh)
  if d64 0xb9b0000000000000 < g.1 then (d64 0xb9b0000000000000, d64 0) else g

/-- `B·H`. -/
def smB (b : Bool) (S y : Pair) (B : Binary64) : Pair :=
  let oh := t2s (d64 0x3fe0000000000000) (B * d64 0x3fe0000000000000)
  let g := smG b S y oh
  let h := smK.foldl (smStep g.1 y.1 B) (d64 0)
  pMulD b (pMul b g (pAd2 (pDivN b (d64 0x3fe0000000000000, d64 0) oh) (h, d64 0))) B

/-! ## The words -/

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
private theorem wh : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
private theorem wc : Fin64 (d64 0xb9b0000000000000) ∧ val (d64 0xb9b0000000000000) = -(1 / 2 ^ 100) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xb9b0000000000000) (q := -(1 / 2 ^ 100)) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩

/-- The words of `l` are `(k, k-1), (k-1, k-2), …, (2, 1)`. -/
private def okK : List (ℕ × ℕ) → ℕ → Bool
  | [], k => k == 1
  | K :: l, k => decide (2 ≤ k) && decodes K.1 k && decodes K.2 (k - 1) && okK l (k - 1)

private theorem smK_ok : okK smK 16 = true := by decide +kernel

/-! ## One step -/

/-- An operation, for values of moderate size. -/
private abbrev Op (x X : ℝ) : Prop := |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 1000

private theorem hst {D d Sg s h δ e1 σ e2 : ℝ} (hD : |D| ≤ δ) (hd : |d - D| ≤ e1) (hS : |Sg| ≤ σ) (hs : |s - Sg| ≤ e2) (hh : Op h (s * d)) :
    |h - Sg * D| ≤ σ * e1 + e2 * δ + e2 * e1 + 1 / 2 ^ 53 * ((σ + e2) * (δ + e1)) + 1 / 2 ^ 1000 := by
  have a := T hs hS
  have b := T hd hD
  rw [sub_add_cancel] at a b
  have p := P a b
  have q := T (T (T hh (P hS hd)) (P hs hD)) (P hs hd)
  rw [show h - s * d + Sg * (d - D) + (s - Sg) * D + (s - Sg) * (d - D) = h - Sg * D by ring] at q
  linarith only [q, p]

private theorem hst_sum {A a b δ u η : ℝ} (A1 : A ≤ 2) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b1 : b ≤ 8) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2 ^ 20) (hη : η ≤ 1 / 2 ^ 20 * u) :
    A * (a * u) + b * u * δ + b * u * (a * u) + u * ((A + b * u) * (δ + a * u)) + η ≤ (A * a + δ * b + δ * A + 1 / 1000) * u := by
  have e1 : b * a ≤ 8 * 1 := mul_le_mul b1 a1 a0 (by norm_num)
  have e2 : b * δ ≤ 8 * 1 := mul_le_mul b1 d1 d0 (by norm_num)
  have e3 : A * a ≤ 2 * 1 := mul_le_mul A1 a1 a0 (by norm_num)
  have c : b * a * (1 + u) + b * δ + A * a ≤ 32 := by
    have := mul_le_mul e1 (by linarith only [u1] : 1 + u ≤ 2) (by linarith only [u0]) (by norm_num)
    linarith only [this, e2, e3]
  have c0 := mul_le_mul (mul_le_mul_of_nonneg_left c u0) u1 u0 (by positivity)
  linarith only [c0, hη, u0]

/-- A step, for `κ = 1/k`: the coefficient. -/
private theorem coef_err {G K κ m f d y t y1 : ℝ} (y0 : 0 ≤ y) (yb : y ≤ 65 / 1000) (hK : 2 ≤ K) (hK' : K ≤ 16) (hκ : κ * K = 1)
    (hG : |t - G| ≤ 53 / 100 / 2 ^ 53) (hy : |y1 - y| ≤ 101 / 100 / 2 ^ 53 * y) (hD : |G + (K - 1) * y| ≤ 13 / 25)
    (o1 : Op m ((K - 1) * y1)) (o2 : Op f (t + m)) (o3 : Op d (f * κ)) :
    |d - (G + (K - 1) * y) * κ| ≤ (145 / 100 * κ + 132 / 1000) / 2 ^ 53 := by
  have κ0 : 0 < κ := by by_contra h; have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (by linarith only [hK] : 0 ≤ K); linarith only [this, hκ]
  have κ1 : 1 / 16 ≤ κ := by have := mul_le_mul_of_nonneg_left hK' κ0.le; linarith only [this, hκ]
  have κ2 : κ ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_left hK κ0.le; linarith only [this, hκ]
  have K1 : |K - 1| = K - 1 := abs_of_nonneg (by linarith only [hK])
  have q := P (le_refl |K - 1|) hy
  rw [K1] at q
  have Ky : (K - 1) * y ≤ (K - 1) * (65 / 1000) := mul_le_mul_of_nonneg_left yb (by linarith only [hK])
  have Ky0 : 0 ≤ (K - 1) * y := mul_nonneg (by linarith only [hK]) y0
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have q1 : |(K - 1) * y1| ≤ (1 + 1 / 2 ^ 50) * ((K - 1) * y) := by
    have := T q (abs_of_nonneg Ky0).le
    rw [show (K - 1) * (y1 - y) + (K - 1) * y = (K - 1) * y1 by ring] at this; linarith only [this, Ky0]
  have q2 : |m - (K - 1) * y| ≤ 202 / 100 / 2 ^ 53 * ((K - 1) * y) + 1 / 2 ^ 200 := by
    have := T o1 q
    rw [show m - (K - 1) * y1 + (K - 1) * (y1 - y) = m - (K - 1) * y by ring] at this; linarith only [this, q1, Ky0, t1]
  have q3 := T hG q2
  rw [show t - G + (m - (K - 1) * y) = t + m - (G + (K - 1) * y) by ring] at q3
  have Kb : (K - 1) * y ≤ 1 := by linarith only [Ky, hK']
  have q4 := T q3 hD
  rw [sub_add_cancel] at q4
  have q5 := T o2 q3
  rw [show f - (t + m) + (t + m - (G + (K - 1) * y)) = f - (G + (K - 1) * y) by ring] at q5
  have q6 : |f - (G + (K - 1) * y)| ≤ (1051 / 1000 + 2025 / 1000 * ((K - 1) * y)) / 2 ^ 53 := by linarith only [q5, q4, t1, Kb, Ky0]
  have q7 := P q6 (abs_of_pos κ0).le
  have q8 := P (T q6 hD) (abs_of_pos κ0).le
  rw [sub_add_cancel] at q8
  have q9 := T o3 q7
  rw [show d - f * κ + (f - (G + (K - 1) * y)) * κ = d - (G + (K - 1) * y) * κ by ring] at q9
  have r1 : (K - 1) * y * κ ≤ 65 / 1000 * (1 - κ) := by
    have := mul_le_mul_of_nonneg_right Ky κ0.le; linarith only [this, hκ]
  linarith only [q9, q8, r1, t1, κ1, κ2]

/-- A step: the factor `1/(B+k) + h`. -/
private theorem sum_err {B K κ bk ik s h H e α : ℝ} (B0 : 0 ≤ B) (hK : 2 ≤ K) (hK' : K ≤ 16) (hκ : κ * K = 1) (e1 : e ≤ 2)
    (hH : |H| ≤ α) (hh : |h - H| ≤ e / 2 ^ 53) (o1 : Op bk (B + K)) (o2 : Op ik (1 / bk)) (o3 : Op s (ik + h)) :
    |1 / (B + K) + H| ≤ κ + α ∧ |s - (1 / (B + K) + H)| ≤ (32 / 10 * κ + e + α + 1 / 1000) / 2 ^ 53 := by
  have κ0 : 0 < κ := by by_contra h; have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (by linarith only [hK] : 0 ≤ K); linarith only [this, hκ]
  have κ1 : 1 / 16 ≤ κ := by have := mul_le_mul_of_nonneg_left hK' κ0.le; linarith only [this, hκ]
  have κ2 : κ ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_left hK κ0.le; linarith only [this, hκ]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have bK : 0 < B + K := by linarith only [B0, hK]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / (B + K) := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have Zk : Z ≤ κ := by
    rw [hZ, div_le_iff₀ bK]; have := mul_nonneg κ0.le B0; linarith only [this, hκ]
  have o1' : |bk - (B + K)| ≤ 101 / 100 / 2 ^ 53 * (B + K) := by
    have o : |bk - (B + K)| ≤ 1 / 2 ^ 53 * |B + K| + 1 / 2 ^ 1000 := o1
    rw [abs_of_pos bK] at o; linarith only [o, t1, bK, hK, B0]
  have b1 := (abs_le.1 o1').1
  have b0 : 0 < bk := by linarith only [b1, bK]
  have i1 : |1 / bk - Z| ≤ 102 / 100 / 2 ^ 53 * Z := by
    rw [hZ, show 1 / bk - 1 / (B + K) = -(bk - (B + K)) / bk * (1 / (B + K)) by field_simp; ring, abs_mul, abs_of_pos (by positivity : 0 < 1 / (B + K)),
      abs_div, abs_neg, abs_of_pos b0]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ b0]; linarith only [o1', b1, bK]
  have i2 := T i1 (abs_of_pos Z0).le
  rw [sub_add_cancel] at i2
  have i3 := T o2 i1
  rw [show ik - 1 / bk + (1 / bk - Z) = ik - Z by ring] at i3
  have S1 : |Z + H| ≤ κ + α := T ((abs_of_pos Z0).trans_le Zk) hH
  have i4 : |ik + h - (Z + H)| ≤ (21 / 10 * κ + e) / 2 ^ 53 := by
    have := T i3 hh
    rw [show ik - Z + (h - H) = ik + h - (Z + H) by ring] at this
    linarith only [this, i2, Zk, κ1, t1]
  have i5 := T i4 S1
  rw [sub_add_cancel] at i5
  have i6 := T o3 i4
  rw [show s - (ik + h) + (ik + h - (Z + H)) = s - (Z + H) by ring] at i6
  rw [← hZ]
  have i7 : |ik + h| ≤ κ + α + 1 / 2 ^ 40 := by linarith only [i5, κ2, e1]
  exact ⟨S1, by linarith only [i6, i7, t1, κ0]⟩

/-! ## The operations -/

private theorem op_div {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (y0 : val y ≠ 0) (h : |val x / val y| ≤ 2 ^ 1000) :
    Fin64 (x / y) ∧ Op (val (x / y)) (val x / val y) := by
  have f := div_fin fx fy y0 (h.trans big900)
  exact ⟨f, by rw [div_val fy f]; exact rerr _⟩

private theorem near {x X M : ℝ} (h : Op x X) (hX : |X| ≤ M) (hM : 1 / 2 ^ 100 ≤ M) : |x| ≤ 2 * M := by
  have := T h hX
  rw [sub_add_cancel] at this
  linarith only [this, hX, hM, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900), (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 * (1 / 2 ^ 100))]

/-- **A step of the program.** -/
private theorem step_ok {g y1 B h : Binary64} {K : ℕ × ℕ} {G y H κ k e α : ℝ} (fg : Fin64 g) (fy : Fin64 y1) (fB : Fin64 B) (fh : Fin64 h)
    (B0 : 0 ≤ val B) (B1 : val B ≤ 1) (f1 : Fin64 (d64 K.1)) (v1 : val (d64 K.1) = k) (f2 : Fin64 (d64 K.2)) (v2 : val (d64 K.2) = k - 1)
    (y0 : 0 ≤ y) (yb : y ≤ 65 / 1000) (hK : 2 ≤ k) (hK' : k ≤ 16) (hκ : κ * k = 1) (hG : |val g - G| ≤ 53 / 100 / 2 ^ 53)
    (hy : |val y1 - y| ≤ 101 / 100 / 2 ^ 53 * y) (hD : |G + (k - 1) * y| ≤ 13 / 25) (a1 : α ≤ 1) (e1 : e ≤ 2) (hH : |H| ≤ α) (hh : |val h - H| ≤ e / 2 ^ 53) :
    Fin64 (smStep g y1 B h K) ∧ |val (smStep g y1 B h K) - (1 / (val B + k) + H) * ((G + (k - 1) * y) * κ)| ≤
      ((κ + α) * (145 / 100 * κ + 132 / 1000) + 13 / 25 * κ * (32 / 10 * κ + e + α + 1 / 1000) + 13 / 25 * κ * (κ + α) + 1 / 1000) / 2 ^ 53 := by
  have B9 : (32 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num : (32 : ℝ) ≤ 2 ^ 5) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have κ0 : 0 < κ := by by_contra h; have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (by linarith only [hK] : 0 ≤ k); linarith only [this, hκ]
  have κ2 : κ ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_left hK κ0.le; linarith only [this, hκ]
  have a0 : 0 ≤ α := (abs_nonneg _).trans hH
  have e0 : 0 ≤ e / 2 ^ 53 := (abs_nonneg _).trans hh
  have small : e / 2 ^ 53 ≤ 1 := by linarith only [e1]
  obtain ⟨fo, vo⟩ := w1
  -- the factor
  have h1 : |val B + val (d64 K.1)| ≤ 17 := by rw [v1, abs_of_nonneg (by linarith only [B0, hK])]; linarith only [B1, hK']
  obtain ⟨g1, -, o1⟩ := op_add fB f1 (h1.trans (by linarith only [B9]))
  have o1' := o1
  rw [v1] at o1'
  have b0 : 1 ≤ val (B + d64 K.1) := by
    have := (abs_le.1 o1').1
    rw [abs_of_nonneg (by linarith only [B0, hK])] at this
    linarith only [this, B0, B1, hK, hK', (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4)]
  have h2 : |val (d64 0x3ff0000000000000) / val (B + d64 K.1)| ≤ 1 := by
    rw [vo, abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith only [b0])).2 b0
  obtain ⟨g2, o2⟩ := op_div fo g1 (by linarith only [b0]) (h2.trans (by linarith only [B9]))
  have n2 := near o2 h2 (by norm_num)
  have nh := T hh hH
  rw [sub_add_cancel] at nh
  have h3 := T n2 nh
  obtain ⟨g3, -, o3⟩ := op_add g2 fh (h3.trans (by linarith only [B9, a1, small]))
  rw [vo] at o2
  obtain ⟨S1, S2⟩ := sum_err B0 hK hK' hκ e1 hH hh o1' o2 o3
  -- the coefficient
  have ny : |val y1| ≤ 1 := by
    have := T hy (abs_of_nonneg y0).le
    rw [sub_add_cancel] at this; linarith only [this, yb]
  have h4 : |val (d64 K.2) * val y1| ≤ 15 := by
    rw [v2]; refine (P (show |k - 1| ≤ 15 by rw [abs_of_nonneg (by linarith only [hK])]; linarith only [hK']) ny).trans (by norm_num)
  obtain ⟨g4, -, o4⟩ := op_mul f2 fy (h4.trans (by linarith only [B9]))
  have n4 := near o4 h4 (by norm_num)
  have nG : |G| ≤ 2 := by
    have := T hD (show |-((k - 1) * y)| ≤ 1 by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by linarith only [hK]) y0)]
      have := mul_le_mul_of_nonneg_left yb (by linarith only [hK] : 0 ≤ k - 1); linarith only [this, hK'])
    rw [add_neg_cancel_right] at this; linarith only [this]
  have ng := T hG nG
  rw [sub_add_cancel] at ng
  have h5 := T ng n4
  obtain ⟨g5, -, o5⟩ := op_add fg g4 (h5.trans (by linarith only [B9]))
  have n5 := near o5 h5 (by norm_num)
  have ek : val (g + d64 K.2 * y1) / val (d64 K.1) = val (g + d64 K.2 * y1) * κ := by
    rw [v1, div_eq_iff (by linarith only [hK]), mul_assoc, hκ, mul_one]
  have h6 := P n5 ((abs_of_pos κ0).trans_le κ2)
  obtain ⟨g6, o6⟩ := op_div g5 f1 (by rw [v1]; linarith only [hK]) (by rw [ek]; exact h6.trans (by linarith only [B9]))
  rw [ek] at o6
  rw [v2] at o4
  have C := coef_err y0 yb hK hK' hκ hG hy hD o4 o5 o6
  have n6 := near o6 h6 (by norm_num)
  have n3 := near o3 h3 (by linarith only [a0, e0, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 2)])
  have h7 := (P n3 n6).trans (show _ ≤ (32 : ℝ) ^ 4 by linarith only [a1, small])
  obtain ⟨g7, -, o7⟩ := op_mul g3 g6 (h7.trans (le_trans (by norm_num : (32 : ℝ) ^ 4 ≤ 2 ^ 20) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨g7, ?_⟩
  have D1 : |(G + (k - 1) * y) * κ| ≤ 13 / 25 * κ := P hD (abs_of_pos κ0).le
  refine (hst D1 C S1 S2 o7).trans ?_
  have := hst_sum (A := κ + α) (a := 145 / 100 * κ + 132 / 1000) (b := 32 / 10 * κ + e + α + 1 / 1000) (δ := 13 / 25 * κ) (u := 1 / 2 ^ 53) (η := 1 / 2 ^ 1000)
    (by linarith only [κ2, a1]) (by linarith only [κ0]) (by linarith only [κ2])
    (by linarith only [κ2, a1, e1]) (by linarith only [κ0]) (by linarith only [κ2]) (by norm_num) (by norm_num) (by norm_num)
  linarith only [this]

/-- All steps. -/
private theorem fold_ok {A y : ℝ} {B g y1 : Binary64} (h : Sm A (val B) y) (fg : Fin64 g) (fy : Fin64 y1) (fB : Fin64 B)
    (hG : |val g - (1 - A) * y| ≤ 53 / 100 / 2 ^ 53) (hy : |val y1 - y| ≤ 101 / 100 / 2 ^ 53 * y) :
    ∀ (l : List (ℕ × ℕ)) (k : ℕ) (h0 : Binary64), okK l k = true → 2 ≤ k → k ≤ 16 → Fin64 h0 → |smH A (val B) y (16 - k)| ≤ 8 / 100 →
      |val h0 - smH A (val B) y (16 - k)| ≤ 7 / 10 / 2 ^ 53 → Fin64 (l.foldl (smStep g y1 B) h0) ∧ |smH A (val B) y 15| ≤ 151 / 1000 ∧
        |val (l.foldl (smStep g y1 B) h0) - smH A (val B) y 15| ≤ 13 / 10 / 2 ^ 53
  | [], k, _, ok, k2, _, _, _, _ => by simp only [okK, beq_iff_eq] at ok; omega
  | K :: l, k, h0, ok, k2, k16, f0, a0, e0 => by
    simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨-, d1⟩, d2⟩, ok⟩ := ok
    obtain ⟨f1, v1⟩ := of_decodes d1
    obtain ⟨f2, v2⟩ := of_decodes d2
    push_cast at v1 v2
    have k2' : (2 : ℝ) ≤ k := by exact_mod_cast k2
    have k16' : (k : ℝ) ≤ 16 := by exact_mod_cast k16
    have kp : (0 : ℝ) < k := by linarith only [k2']
    have hκ : 1 / (k : ℝ) * k = 1 := by field_simp
    have hD := sm_d2 h k2 k16
    rw [show ((k : ℝ) - A) * y = (1 - A) * y + (k - 1) * y by ring] at hD
    obtain ⟨g1, g2⟩ := step_ok fg fy fB f0 h.b0.le h.b1 f1 v1 f2 v2 h.y0.le h.y1 k2' k16' hκ hG hy hD (by norm_num) (by norm_num) a0 e0
    have e : (1 / (val B + k) + smH A (val B) y (16 - k)) * (((1 - A) * y + (k - 1) * y) * (1 / k)) = smH A (val B) y (16 - (k - 1)) := by
      rw [show 16 - (k - 1) = (16 - k) + 1 by omega, smH, show 16 - (16 - k) = k by omega]; ring
    have hk0 : 0 ≤ 1 / (k : ℝ) := by positivity
    have n1 : |smH A (val B) y (16 - (k - 1))| ≤ (1 / k + 8 / 100) * (13 / 25 * (1 / k)) := by
      rw [← e]
      refine P (T ?_ a0) (P hD (abs_of_nonneg hk0).le)
      have b0 := h.b0
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le kp (by linarith only [b0])
    rw [e] at g2
    rw [List.foldl_cons]
    rcases Nat.lt_or_ge 2 k with c | c
    · have k3 : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast c)
      have sq := mul_le_mul k3 k3 hk0 (by norm_num)
      exact fold_ok h fg fy fB hG hy l (k - 1) _ ok (by omega) (by omega) g1 (n1.trans (by linarith only [sq, k3]))
        (g2.trans (by linarith only [sq, k3]))
    · obtain rfl : k = 2 := by omega
      cases l with
      | nil => exact ⟨g1, n1.trans (by norm_num), g2.trans (by norm_num)⟩
      | cons a l => simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at ok; omega

/-! ## The pairs -/

/-- The first coefficient. -/
private theorem smG_ok (b : Bool) {A k y : ℝ} {B : Binary64} {S Y oh : Pair} (h : Sm A (val B) y) (hS : Dw k S ((A + (val B - 1) / 2) * y)) (hY : Dw k Y y)
    (hk : k ≤ 2 ^ 10) (y0 : 1 / 2 ^ 885 ≤ y) (ho : Dw 0 oh (1 / 2 + val B / 2)) :
    ∃ V, Dw 0 (smG b S Y oh) V ∧ |V - (1 - A) * y| ≤ 1 / 2 ^ 80 ∧ -1 ≤ V ∧ V ≤ -(1 / 2 ^ 101) ∧ |val (smG b S Y oh).1 - (1 - A) * y| ≤ 53 / 100 / 2 ^ 53 := by
  have b0 := h.b0
  have b1 := h.b1
  have yp := h.y0
  have y1 := h.y1
  obtain ⟨eG, s1, s2⟩ := sm_g h
  obtain ⟨s, hs⟩ : ∃ s, s = (A + (val B - 1) / 2) * y := ⟨_, rfl⟩
  rw [← hs] at eG s1 s2 hS
  have s0 : 0 < s := by linarith only [s2, yp]
  obtain ⟨m, hm⟩ : ∃ m, m = y * (1 / 2 + val B / 2) := ⟨_, rfl⟩
  have m0 : 1 / 2 * y ≤ m := by rw [hm]; have := mul_pos yp b0; linarith only [this]
  have m1 : m ≤ y := by rw [hm]; have := mul_nonneg yp.le (by linarith only [b1] : 0 ≤ 1 - val B); linarith only [this]
  have ry : Rg y := by
    constructor <;> rw [abs_of_pos yp]
    · exact le_trans (by norm_num) y0
    · linarith only [y1, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 890)]
  have ro : Rg (1 / 2 + val B / 2) := by
    constructor <;> rw [abs_of_pos (by linarith only [b0])]
    · linarith only [b0, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2)]
    · linarith only [b1, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 890)]
  have rm : Rg (y * (1 / 2 + val B / 2)) := by
    rw [← hm]
    constructor <;> rw [abs_of_pos (by linarith only [m0, yp])]
    · linarith only [m0, y0, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 * (1 / 2 ^ 885))]
    · linarith only [m1, y1, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 890)]
  obtain ⟨M, -⟩ := Dw.mul b hY ho (hk.trans (by norm_num)) (by norm_num) ry ro rm
  rw [← hm] at M eG
  have k0 : ∀ {j X : ℝ}, 0 ≤ X → j ≤ 2 ^ 11 → j / 2 ^ 100 * X ≤ 1 / 2 ^ 89 * X := fun {j X} hX hj => by
    refine mul_le_mul_of_nonneg_right ?_ hX
    rw [div_le_iff₀ (by positivity)]; exact hj.trans (by norm_num)
  have big : (4 : ℝ) ≤ 2 ^ 899 := le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have mp : 0 < m := by linarith only [m0, yp]
  have hS' : Da (1 / 2 ^ 89 * s) (pNeg S) (-s) := (Da.neg hS).mono (by rw [abs_of_pos s0]; exact k0 s0.le (hk.trans (by norm_num)))
  have hM' : Da (1 / 2 ^ 89 * m) (pMul b Y oh) m := Da.mono M (by rw [abs_of_pos mp]; exact k0 mp.le (by linarith only [hk]))
  obtain ⟨a1, a2⟩ := Da.add hS' hM' (by rw [abs_neg, abs_of_pos s0]; linarith only [s1, s0, big]) (by rw [abs_of_pos mp]; linarith only [m1, y1, big])
  have G1 : |-s + m| = s - m := by rw [abs_of_neg (by linarith only [m1, s2, s0])]; ring
  rw [abs_neg, abs_of_pos s0, abs_of_pos mp] at a1 a2
  rw [G1] at a2
  have n := a2 (by linarith only [m1, s2, s0]) (by linarith only [m1, s2, s0])
  rw [← eG] at a1
  have G0 : (1 - A) * y ≤ -(13 / 15 * s) := by rw [eG]; linarith only [m1, s2]
  have G2 : -(501 / 1000) ≤ (1 - A) * y := by rw [eG]; linarith only [s1, mp]
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - A) * y := ⟨_, rfl⟩
  rw [← hG] at a1 G0 G2 ⊢
  have a3 : Da (1 / 2 ^ 88 * s) (pAd2 (pNeg S) (pMul b Y oh)) G := a1.mono (by linarith only [m1, s2, s0])
  obtain ⟨g, hg⟩ : ∃ g, g = pAd2 (pNeg S) (pMul b Y oh) := ⟨_, rfl⟩
  rw [← hg] at a3 n
  have n' : |val g.2| ≤ |val g.1| / 2 ^ 53 := n
  have hd := T a3.err ((abs_neg _).trans_le n')
  rw [show val g.1 + val g.2 - G + -val g.2 = val g.1 - G by ring] at hd
  have hd1 := abs_le.1 hd
  have gn : val g.1 ≤ 0 := by
    by_contra c
    rw [abs_of_pos (not_le.1 c)] at hd1; linarith only [hd1.2, G0, s0, not_le.1 c]
  rw [abs_of_nonpos gn] at hd n' hd1
  have g1 : -(502 / 1000) ≤ val g.1 := by linarith only [hd1.1, G2, gn, s1]
  have n1 := abs_le.1 n'
  have e1 := abs_le.1 a3.err
  obtain ⟨fc, vc⟩ := wc
  obtain ⟨f0, v0⟩ := w0
  unfold smG
  rw [← hg]
  by_cases c : d64 0xb9b0000000000000 < g.1
  · simp only [c, ite_true]
    have c' := (lt_iff fc a3.fh).1 c
    rw [vc] at c'
    have sG := (Dw.single fc f0 v0).1
    rw [vc] at sG
    have e : |-(1 / 2 ^ 100) - G| ≤ 1 / 2 ^ 80 := by
      rw [abs_le]; constructor <;> linarith only [hd1.1, hd1.2, c', gn, G0, s0, s1]
    exact ⟨_, sG, e, by norm_num, by norm_num, by rw [vc]; exact e.trans (by norm_num)⟩
  · simp only [c, ite_false]
    have c' : val g.1 ≤ -(1 / 2 ^ 100) := by
      rw [← vc]; exact not_lt.1 fun x => c ((lt_iff fc a3.fh).2 x)
    exact ⟨_, Da.self a3, a3.err.trans (by linarith only [s1]), by linarith only [g1, n1.1], by linarith only [c', n1.2],
      hd.trans (by linarith only [g1, s1])⟩

/-- **`B·H`.** -/
theorem smB_spec (b : Bool) {A k y : ℝ} {B : Binary64} {S Y : Pair} (h : Sm A (val B) y) (fB : Fin64 B) (hB : 1 / 2 ^ 780 ≤ val B)
    (hS : Dw k S ((A + (val B - 1) / 2) * y)) (hY : Dw k Y y) (nY : Nm Y) (hk : k ≤ 2 ^ 10) (y0 : 1 / 2 ^ 885 ≤ y) :
    Da (17 / 25 / 2 ^ 53 * val B) (smB b S Y B) (val B * smH A (val B) y 16) := by
  have b0 := h.b0
  have b1 := h.b1
  have big : (4 : ℝ) ≤ 2 ^ 890 := le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big' : (2 : ℝ) ^ 890 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fh, vh⟩ := wh
  obtain ⟨f0, v0⟩ := w0
  -- `(1+B)/2`
  obtain ⟨fb2, vb2⟩ : Fin64 (B * d64 0x3fe0000000000000) ∧ val (B * d64 0x3fe0000000000000) = val B / 2 :=
    half_exact fB (by rw [abs_of_pos b0]; exact le_trans (by norm_num) hB) (by rw [abs_of_pos b0]; exact b1.trans (one_le_pow₀ (by norm_num)))
  have ho := (Dw.two fh fb2 (by rw [vh, abs_of_pos (by norm_num)]; exact le_trans (by norm_num) (one_le_pow₀ (by norm_num)))
    (by rw [vb2, abs_of_pos (by linarith only [b0])]; exact le_trans (by linarith only [b1]) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 900))).1
  rw [vh, vb2] at ho
  obtain ⟨V, hV, V1, V2, V3, hg⟩ := smG_ok b h hS hY hk y0 ho
  -- the head of `y`
  have hy : |val Y.1 - y| ≤ 101 / 100 / 2 ^ 53 * y := by
    have h1 := Dw.head hY (hk.trans (by norm_num))
    have n : |val Y.2| ≤ |val Y.1| / 2 ^ 53 := nY
    have e : k / 2 ^ 100 * y ≤ 1 / 2 ^ 90 * y := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; exact hk.trans (by norm_num)) h.y0.le
    have t := T hY.err ((abs_neg _).trans_le n)
    rw [show val Y.1 + val Y.2 - y + -val Y.2 = val Y.1 - y by ring] at t
    rw [abs_of_pos h.y0] at t h1
    linarith only [t, h1.1, e, h.y0]
  -- the sum of the doubles
  obtain ⟨fH, H1, H2⟩ := fold_ok h hV.fh hY.fh fB hg hy smK 16 (d64 0) smK_ok (by norm_num) le_rfl f0 (by norm_num [smH]) (by rw [v0]; norm_num [smH])
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = smK.foldl (smStep (smG b S Y (t2s (d64 0x3fe0000000000000) (B * d64 0x3fe0000000000000))).1 Y.1 B) (d64 0) := ⟨_, rfl⟩
  rw [← hh0] at fH H2
  -- `1/(1+B)`
  have oh0 : (1 : ℝ) / 2 + val B / 2 ≠ 0 := by linarith only [b0]
  have eR : 1 / 2 / (1 / 2 + val B / 2) = 1 / (val B + 1) := by have := b0; field_simp; ring
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / (val B + 1) := ⟨_, rfl⟩
  have R0 : 1 / 2 ≤ R := by rw [hR]; exact one_div_le_one_div_of_le (by linarith only [b0]) (by linarith only [b1])
  have R1 : R ≤ 1 := by rw [hR]; exact (div_le_one (by linarith only [b0])).2 (by linarith only [b0])
  have rg : ∀ {x : ℝ}, 1 / 4 ≤ x → x ≤ 4 → Rg x := fun {x} h1 h2 => by
    constructor <;> rw [abs_of_pos (by linarith only [h1])]
    · exact le_trans (by norm_num) h1
    · linarith only [h2, big]
  have hr := (Dw.div b (Dw.single fh f0 v0).1 ho (by norm_num) (by norm_num) le_rfl le_rfl (by rw [vh]; exact rg (by norm_num) (by norm_num))
    (rg (by linarith only [b0]) (by linarith only [b1])) (by rw [vh, eR, ← hR]; exact rg (by linarith only [R0]) (by linarith only [R1]))).1
  rw [vh, eR, ← hR] at hr
  have hr' : Da (6 / 2 ^ 100) _ R := Da.mono hr (by rw [abs_of_pos (by linarith only [R0])]; linarith only [R1])
  -- the second factor
  have nh := T H2 H1
  rw [sub_add_cancel] at nh
  have hH := (Dw.single fH f0 v0).1
  have hH' : Da 0 (h0, d64 0) (val h0) := Da.mono hH (by linarith only)
  have hq := (Da.add hr' hH' (by rw [abs_of_pos (by linarith only [R0])]; linarith only [R1, big, big']) (by linarith only [nh, big, big'])).1
  rw [abs_of_pos (by linarith only [R0] : 0 < R)] at hq
  have hQ := T (hq.mono (show _ ≤ (1 : ℝ) / 2 ^ 90 by linarith only [R1, nh])).err H2
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = val (pAd2 (pDivN b (d64 0x3fe0000000000000, d64 0) (t2s (d64 0x3fe0000000000000) (B * d64 0x3fe0000000000000))) (h0, d64 0)).1 +
    val (pAd2 (pDivN b (d64 0x3fe0000000000000, d64 0) (t2s (d64 0x3fe0000000000000) (B * d64 0x3fe0000000000000))) (h0, d64 0)).2 := ⟨_, rfl⟩
  have hq0 := Da.self hq
  rw [← eQ] at hQ hq0
  obtain ⟨H, eH⟩ : ∃ H, H = smH A (val B) y 15 := ⟨_, rfl⟩
  rw [← eH] at hQ H1
  rw [show Q - (R + val h0) + (val h0 - H) = Q - (R + H) by ring] at hQ
  have H1' := abs_le.1 H1
  have hQ' := abs_le.1 hQ
  have Q0 : 1 / 4 ≤ Q := by linarith only [hQ'.1, H1'.1, R0]
  have Q1 : Q ≤ 2 := by linarith only [hQ'.2, H1'.2, R1]
  have aV : |V| = -V := abs_of_neg (by linarith only [V3, (by norm_num : (0 : ℝ) < 1 / 2 ^ 101)])
  have rV : Rg V := by
    constructor <;> rw [aV]
    · linarith only [V3, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 101)]
    · linarith only [V2, big]
  have aVQ : |V * Q| = -V * Q := by rw [abs_mul, aV, abs_of_pos (by linarith only [Q0])]
  have l1 : 1 / 2 ^ 101 * (1 / 4) ≤ -V * Q := mul_le_mul (by linarith only [V3]) Q0 (by norm_num) (by linarith only [V3, (by norm_num : (0 : ℝ) < 1 / 2 ^ 101)])
  have l2 : -V * Q ≤ 1 * 2 := mul_le_mul (by linarith only [V2]) Q1 (by linarith only [Q0]) (by norm_num)
  have rVQ : Rg (V * Q) := by
    constructor <;> rw [aVQ]
    · linarith only [l1, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 101 * (1 / 4))]
    · linarith only [l2, big]
  have hm := (Dw.mul b hV hq0 (by norm_num) (by norm_num) rV (rg Q0 (by linarith only [Q1])) rVQ).1
  have rB : Rg (val B) := by
    constructor <;> rw [abs_of_pos b0]
    · exact le_trans (by norm_num) hB
    · linarith only [b1, big]
  have l3 := mul_le_mul l1 hB (by norm_num) (by linarith only [l1, (by norm_num : (0 : ℝ) < 1 / 2 ^ 101)])
  have l4 := mul_le_mul l2 b1 b0.le (by norm_num)
  have aP : |V * Q * val B| = -V * Q * val B := by rw [abs_mul, aVQ, abs_of_pos b0]
  have hf := (Dw.mulD b hm fB (by norm_num) rVQ rB (by
    constructor <;> rw [aP]
    · exact le_trans (by norm_num) l3
    · linarith only [l4, big])).1
  -- against the series
  have hE : smB b S Y B = pMulD b (pMul b (smG b S Y (t2s (d64 0x3fe0000000000000) (B * d64 0x3fe0000000000000)))
      (pAd2 (pDivN b (d64 0x3fe0000000000000, d64 0) (t2s (d64 0x3fe0000000000000) (B * d64 0x3fe0000000000000))) (h0, d64 0))) B := by
    rw [hh0]; rfl
  rw [hE]
  obtain ⟨g1, g2, -⟩ := sm_g h
  have G0 : |(1 - A) * y| ≤ 501 / 1000 := by
    have a := mul_nonneg (by linarith only [h.a8] : 0 ≤ A - 1) h.y0.le
    have c := mul_pos h.y0 (by linarith only [b0] : 0 < 1 / 2 + val B / 2)
    rw [abs_of_nonpos (by linarith only [a])]; linarith only [g1, g2, c, (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1 / 10 ^ 6)]
  have t1 := T (P V1 (abs_of_pos (by linarith only [Q0] : 0 < Q)).le) (P G0 hQ)
  rw [show (V - (1 - A) * y) * Q + (1 - A) * y * (Q - (R + H)) = V * Q - (R + H) * ((1 - A) * y) by ring] at t1
  have t2 := P (t1.trans (show _ ≤ (67 : ℝ) / 100 / 2 ^ 53 by linarith only [Q1])) (abs_of_pos b0).le
  refine (Da.to hf (Y := val B * smH A (val B) y 16) (F := 67 / 100 / 2 ^ 53 * val B) (by
    rw [show V * Q * val B - val B * smH A (val B) y 16 = (V * Q - (R + H) * ((1 - A) * y)) * val B by
      rw [show smH A (val B) y 16 = (1 / (val B + (16 - 15 : ℕ)) + smH A (val B) y 15) * (((16 - 15 : ℕ) - A) * y / (16 - 15 : ℕ)) from rfl, ← eH, hR]
      norm_num; ring]
    exact t2)).mono ?_
  rw [aP]
  have := mul_le_mul_of_nonneg_right l2 b0.le
  linarith only [this, b0]

/-- For a tiny `y` the program runs on a larger `y'`: both sums are without effect. -/
theorem smB_tiny {A y y' : ℝ} {B : Binary64} {h : Pair} (hs : Sm A (val B) y) (hs' : Sm A (val B) y') (t : A * y ≤ 1 / 2 ^ 100) (t' : A * y' ≤ 1 / 2 ^ 100)
    (hh : Da (17 / 25 / 2 ^ 53 * val B) h (val B * smH A (val B) y' 16)) : Da (69 / 100 / 2 ^ 53 * val B) h (val B * smH A (val B) y 16) := by
  have e := P (le_refl |val B|) (T ((smH_small hs').trans (mul_le_mul_of_nonneg_left t' two_pos.le))
    ((abs_neg _).trans_le ((smH_small hs).trans (mul_le_mul_of_nonneg_left t two_pos.le))))
  rw [abs_of_pos hs.b0] at e
  exact Da.to (Y := val B * smH A (val B) y 16) hh (F := val B * (2 * (1 / 2 ^ 100) + 2 * (1 / 2 ^ 100)))
    (by refine le_trans (le_of_eq ?_) e; congr 1; ring) |>.mono (by linarith only [hs.b0])

end Mathri.Special.BetaincReg.F64
