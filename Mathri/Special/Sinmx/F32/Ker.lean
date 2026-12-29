/-
The kernel of `sinmxf` in binary64, in round-to-nearest, with FMA or without: `uV b X`, for `|X| ≤ 2^24`, is

    -2πk + r³·U(r²),    r = X - 2πk,  k = round(X/(2π)),  U near (sin r - r)/r³

within `2^-26` of `sin X - X`, relatively (`uV_err`). For `|X| ≤ 3`, `k = 0` and `r = X` exactly, so nothing
cancels; beyond, the result is above `2` and absolute errors are small.
-/
module

public import Mathri.F64.MulAdd
public import Mathri.Special.Sinmx.Data
public import Mathri.Special.Sinmx.Spec
import Mathri.Special.Sinmx.Real
import Mathri.F64.EFT
import Mathri.F64.Tight
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Sinmx.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-! ## The programs -/

/-- `k`. -/
def mK (b : Bool) (X : Binary64) : Binary64 := ma b X (d64 wIP) (d64 wSh) - d64 wSh

/-- `r = X - 2πk`. -/
def mR (b : Bool) (X : Binary64) : Binary64 := ma b (-(mK b X)) (d64 wTP) X

/-- The first two terms of `U`. -/
def pP (b : Bool) (z : Binary64) : Binary64 := ma b (d64 wU1) z (d64 wU0)

/-- The others, over `z²`. -/
def pT (b : Bool) (z : Binary64) : Binary64 :=
  ma b (z * z) (ma b (d64 wU5) z (d64 wU4)) (ma b (d64 wU3) z (d64 wU2))

/-- `D + r·z·P + r·z·z²·T`, `z = r²`. -/
def rV (b : Bool) (r D : Binary64) : Binary64 :=
  ma b (r * (r * r) * (r * r * (r * r))) (pT b (r * r)) (ma b (r * (r * r)) (pP b (r * r)) D)

/-- `-2πk`. -/
def mD (b : Bool) (X : Binary64) : Binary64 := -(mK b X) * d64 wTP

/-- The kernel. -/
def uV (b : Bool) (X : Binary64) : Binary64 := rV b (mR b X) (mD b X)

/-- `uV` in the context `[X, …]`. -/
def uIR {Γ : List Ty} (b : Bool) : Exp (.f64 :: Γ) .f64 :=
  .let_ "k" (.note (.rem "k = round(X/(2*pi)), r = X - k*2*pi: sin X - X = (sin r - r) - k*2*pi. For |X| < 3, k = 0.")
    (.sub64 (maIR b (v# 0) (.f64 wIP) (.f64 wSh)) (.f64 wSh)))
  (.let_ "r" (maIR b (.neg64 (v# 0)) (.f64 wTP) (v# 1))
  (.let_ "d" (.mul64 (.neg64 (v# 1)) (.f64 wTP))
  -- [d, r, k, X, …]
  (.let_ "z" (.note (.rem "sin r - r = r^3*(p + z^2*t), z = r^2. Adding p first saves a step.") (.mul64 (v# 1) (v# 1)))
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
  (.let_ "rz" (.mul64 (v# 3) (v# 1))
  -- [rz, z2, z, d, r, k, X, …]
  (.let_ "p" (maIR b (.f64 wU1) (v# 2) (.f64 wU0))
  (.let_ "t" (maIR b (v# 2) (maIR b (.f64 wU5) (v# 3) (.f64 wU4)) (maIR b (.f64 wU3) (v# 3) (.f64 wU2)))
  -- [t, p, rz, z2, z, d, r, k, X, …]
    (maIR b (.mul64 (v# 2) (v# 3)) (v# 0) (maIR b (v# 2) (v# 1) (v# 5))))))))))

theorem uIR_eval {Γ : List Ty} (b : Bool) (X : Binary64) (ρ : Env Γ) :
    (uIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X ρ) = uV b X := by
  cases b <;> rfl

/-! ## The polynomial -/

private theorem coef {w : ℕ} {q : ℚ} (h : decodes w q = true) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  exact_mod_cast hB

/-- The roundings of `z²` and of the two halves of `U`. -/
private theorem pU_err (b : Bool) {z : Binary64} {Z : ℝ} (fz : Fin64 z) (hz : |val z - Z| ≤ 1 / 2 ^ 49)
    (h0 : |Z| ≤ 99 / 10) : (Fin64 (z * z) ∧ |val (z * z) - Z * Z| ≤ 1 / 2 ^ 44) ∧
    (Fin64 (pP b z) ∧ |val (pP b z) - ((qU1 : ℝ) * Z + qU0)| ≤ 1 / 2 ^ 46) ∧
    (Fin64 (pT b z) ∧ |val (pT b z) - (Z * Z * ((qU5 : ℝ) * Z + qU4) + ((qU3 : ℝ) * Z + qU2))| ≤ 1 / 2 ^ 46) ∧
    |(qU1 : ℝ) * Z + qU0| ≤ 26 / 100 ∧
    |Z * Z * ((qU5 : ℝ) * Z + qU4) + ((qU3 : ℝ) * Z + qU2)| ≤ 1 / 1000 := by
  obtain ⟨f0, e0, b0⟩ := coef qU0_ok (167 / 1000) (by unfold qU0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef qU1_ok (1 / 118) (by unfold qU1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef qU2_ok (1 / 5000) (by unfold qU2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef qU3_ok (1 / 300000) (by unfold qU3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef qU4_ok (1 / 30000000) (by unfold qU4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef qU5_ok (1 / 1000000000) (by unfold qU5; norm_num [abs_le])
  push_cast at b0 b1 b2 b3 b4 b5
  have hzb : |val z| ≤ 99 / 10 + 1 / 2 ^ 49 := (abs_le_of_sub hz).trans (add_le_add_left h0 _)
  have k2 : |Z * Z| ≤ 981 / 10 := (pm h0 h0).trans (by norm_num)
  obtain ⟨g2, h2, -⟩ := rn_mul fz fz hzb hzb (by norm_num)
  have h2' : |val (z * z) - Z * Z| ≤ 1 / 2 ^ 44 := by
    rw [show val (z * z) - Z * Z = (val (z * z) - val z * val z) +
      ((val z - Z) * (val z - Z) + 2 * (Z * (val z - Z))) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h2 (abs_add_le _ _)).trans ?_)
    rw [abs_mul 2]
    have k1 := mul_le_mul_of_nonneg_left (pm hzb hzb) (by norm_num [u] : (0 : ℝ) ≤ u)
    exact (add_le_add (add_le_add_left k1 _) (add_le_add (pm hz hz)
      (mul_le_mul_of_nonneg_left (pm h0 hz) (abs_nonneg _)))).trans (by norm_num [u, η])
  obtain ⟨p1, q1⟩ := maE b f1 fz f0 e1 hz e0 b1 h0 b0 (by norm_num)
  have r1 := (abs_add_le _ _).trans ((add_le_add (pm b1 h0) b0).trans (show _ ≤ (26 / 100 : ℝ) by norm_num))
  obtain ⟨p3, q3⟩ := maE b f3 fz f2 e3 hz e2 b3 h0 b2 (by norm_num)
  replace q3 := q3.trans (show _ ≤ (1 : ℝ) / 2 ^ 52 by norm_num)
  have r3 := (abs_add_le _ _).trans ((add_le_add (pm b3 h0) b2).trans (show _ ≤ (1 / 4000 : ℝ) by norm_num))
  obtain ⟨p5, q5⟩ := maE b f5 fz f4 e5 hz e4 b5 h0 b4 (by norm_num)
  replace q5 := q5.trans (show _ ≤ (1 : ℝ) / 2 ^ 60 by norm_num)
  have r5 := (abs_add_le _ _).trans ((add_le_add (pm b5 h0) b4).trans (show _ ≤ (1 / 20000000 : ℝ) by norm_num))
  obtain ⟨p6, q6⟩ := maE b g2 p5 p3 h2' q5 q3 k2 r5 r3 (by norm_num)
  exact ⟨⟨g2, h2'⟩, ⟨p1, q1.trans (by norm_num)⟩, ⟨p6, q6.trans (by norm_num)⟩, r1,
    (abs_add_le _ _).trans ((add_le_add (pm k2 r5) r3).trans (by norm_num))⟩

private theorem tay_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 9) : 8 / 100 ≤ |tay z| := by
  have k : ∀ i : ℕ, 0 ≤ z ^ i ∧ z ^ i ≤ 9 ^ i := fun i => ⟨pow_nonneg h0 i, pow_le_pow_left₀ h0 h1 i⟩
  have a1 := k 1
  have a2 := k 2
  have a3 := k 3
  have a4 := k 4
  have a5 := k 5
  have a6 := k 6
  have a7 := k 7
  have a8 := k 8
  have a9 := k 9
  have a10 := k 10
  norm_num at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have : tay z ≤ -(8 / 100) := by
    unfold tay
    linarith only [a1.2, a2.1, a3.2, a4.1, a5.2, a6.1, a7.2, a8.1, a9.2, a10.1]
  rw [abs_of_nonpos (this.trans (by norm_num))]
  linarith only [this]

/-! ## The reduction and the sum -/

/-- The roundings of the products and the sums. -/
private theorem sum_real {R z Z z2 rz w p t P T D q y n : ℝ} (hR : |R| ≤ 32 / 10)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 99 / 10) (n0 : 0 ≤ n)
    (hz : |z - Z| ≤ 1 / 2 ^ 53 * Z + n) (h2 : |z2 - Z * Z| ≤ 1 / 2 ^ 44)
    (hrz : |rz - R * z| ≤ 1 / 2 ^ 53 * |R * z| + n) (hw : |w - rz * z2| ≤ 1 / 2 ^ 53 * |rz * z2| + n)
    (hp : |p - P| ≤ 1 / 2 ^ 46) (hP : |P| ≤ 26 / 100) (ht : |t - T| ≤ 1 / 2 ^ 46) (hT : |T| ≤ 1 / 1000)
    (hq : |q - (rz * p + D)| ≤ 1 / 2 ^ 53 * (2 * |rz * p| + |rz * p + D|) + n)
    (hy : |y - (w * t + q)| ≤ 1 / 2 ^ 53 * (2 * |w * t| + |w * t + q|) + n) :
    |y - (R * Z * (P + Z * Z * T) + D)| ≤ 1 / 2 ^ 36 * (|R| * Z) + 1 / 2 ^ 51 * |D| + 2000 * n := by
  have R0 := abs_nonneg R
  have eA : |R * Z| = |R| * Z := by rw [abs_mul, abs_of_nonneg hZ0]
  have A0 : 0 ≤ |R| * Z := mul_nonneg R0 hZ0
  -- `r·z`
  have c1 : |R * z - R * Z| ≤ 1 / 2 ^ 53 * (|R| * Z) + 32 / 10 * n := by
    rw [← mul_sub, abs_mul]
    have a := mul_le_mul_of_nonneg_left hz R0
    have b := mul_le_mul_of_nonneg_right hR n0
    linarith only [a, b]
  have c2 := abs_le_of_sub c1
  rw [eA] at c2
  have c3 : |rz - R * Z| ≤ 1 / 2 ^ 51 * (|R| * Z) + 5 * n := by
    have := abs_sub_le rz (R * z) (R * Z)
    linarith only [this, hrz, c1, c2, A0, n0]
  -- `r·z·z²`
  have hZZ : |Z * Z| ≤ 981 / 10 := by
    rw [abs_of_nonneg (mul_self_nonneg Z)]
    exact (mul_le_mul hZ1 hZ1 hZ0 (by norm_num)).trans (by norm_num)
  have d0 : |z2| ≤ 99 := by have := abs_le_of_sub h2; linarith only [this, hZZ]
  have d1 : |rz * z2 - R * Z * (Z * Z)| ≤ 1 / 2 ^ 43 * (|R| * Z) + 495 * n := by
    rw [show rz * z2 - R * Z * (Z * Z) = (rz - R * Z) * z2 + R * Z * (z2 - Z * Z) by ring]
    have a := pm c3 d0
    have b := pm eA.le h2
    have := abs_add_le ((rz - R * Z) * z2) (R * Z * (z2 - Z * Z))
    linarith only [this, a, b, A0]
  have d2 : |R * Z * (Z * Z)| ≤ 981 / 10 * (|R| * Z) := (pm eA.le hZZ).trans (mul_comm _ _).le
  have d3 := abs_le_of_sub d1
  have d4 : |w - R * Z * (Z * Z)| ≤ 1 / 2 ^ 42 * (|R| * Z) + 500 * n := by
    have := abs_sub_le w (rz * z2) (R * Z * (Z * Z))
    linarith only [this, hw, d1, d2, d3, A0, n0]
  -- the two products
  have t1 : |t| ≤ 2 / 1000 := by have := abs_le_of_sub ht; linarith only [this, hT]
  have p1 : |p| ≤ 27 / 100 := by have := abs_le_of_sub hp; linarith only [this, hP]
  have e1 : |w * t - R * Z * (Z * Z) * T| ≤ 1 / 2 ^ 38 * (|R| * Z) + 2 * n := by
    rw [show w * t - R * Z * (Z * Z) * T = (w - R * Z * (Z * Z)) * t + R * Z * (Z * Z) * (t - T) by ring]
    have a := pm d4 t1
    have b := pm d2 ht
    have := abs_add_le ((w - R * Z * (Z * Z)) * t) (R * Z * (Z * Z) * (t - T))
    linarith only [this, a, b, A0, n0]
  have e2 : |rz * p - R * Z * P| ≤ 1 / 2 ^ 45 * (|R| * Z) + 2 * n := by
    rw [show rz * p - R * Z * P = (rz - R * Z) * p + R * Z * (p - P) by ring]
    have a := pm c3 p1
    have b := pm eA.le hp
    have := abs_add_le ((rz - R * Z) * p) (R * Z * (p - P))
    linarith only [this, a, b, A0, n0]
  have g1 : |R * Z * (Z * Z) * T| ≤ 1 / 10 * (|R| * Z) := by
    have := pm d2 hT; linarith only [this, A0]
  have g2 : |R * Z * P| ≤ 26 / 100 * (|R| * Z) := (pm eA.le hP).trans (mul_comm _ _).le
  have i1 := abs_le_of_sub e1
  have i2 := abs_le_of_sub e2
  have i3 := abs_add_le (rz * p) D
  have i4 := abs_add_le (w * t) q
  have i5 := abs_le_of_sub hq
  have D0 := abs_nonneg D
  -- the sum
  have s1 := abs_sub_le y (w * t + q) (R * Z * (P + Z * Z * T) + D)
  have s2 : |w * t + q - (R * Z * (P + Z * Z * T) + D)| ≤
      |w * t - R * Z * (Z * Z) * T| + (|q - (rz * p + D)| + |rz * p - R * Z * P|) := by
    rw [show w * t + q - (R * Z * (P + Z * Z * T) + D) = (w * t - R * Z * (Z * Z) * T) +
      ((q - (rz * p + D)) + (rz * p - R * Z * P)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [abs_add_le (q - (rz * p + D)) (rz * p - R * Z * P)]
  linarith only [s1, s2, hy, hq, e1, e2, g1, g2, i1, i2, i3, i4, i5, A0, D0, n0]

/-- `ma` on larger numbers. -/
private theorem maG (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z)
    (h1 : |val x * val y| ≤ 2 ^ 60) (h2 : |val z| ≤ 2 ^ 60) :
    Fin64 (ma b x y z) ∧ |val (ma b x y z) - (val x * val y + val z)| ≤
      1 / 2 ^ 53 * (2 * |val x * val y| + |val x * val y + val z|) + 1 / 2 ^ 400 := by
  have hη : 4 * η ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 4 * 2 ^ (-402 : ℤ) by
      rw [show (2 : ℝ) ^ (-402 : ℤ) = 1 / 2 ^ 402 by rw [zpow_neg, one_div]; norm_cast]; norm_num]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  have n0 : (0 : ℝ) < η := by positivity
  have n1 : η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have hs := abs_add_le (val x * val y) (val z)
  have hv := abs_nonneg (val x * val y)
  have hw := abs_nonneg (val x * val y + val z)
  cases b with
  | true =>
    have f : Fin64 (ExecFloat.Binary.fma x y z) := fma_fin fx fy fz (big64 (by
      linarith only [hs, h1, h2]))
    refine ⟨f, ?_⟩
    have e := roundAt_err (val x * val y + val z)
    rw [← fma_val f, u0] at e
    change |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    generalize (1 : ℝ) / 2 ^ 400 = q at *
    generalize η = n at *
    linarith only [e, hη, n0, hv]
  | false =>
    obtain ⟨f1, v1⟩ := mul_ok fx fy (h1.trans (by norm_num))
    have e1 := roundAt_err (val x * val y)
    rw [← v1, u0] at e1
    have a1 := abs_le_of_sub e1
    have t1 := abs_add_le (val (x * y)) (val z)
    obtain ⟨f2, v2⟩ := add_ok f1 fz (by
      linarith only [t1, a1, h1, h2, n1])
    refine ⟨f2, ?_⟩
    have e2 := roundAt_err (val (x * y) + val z)
    rw [← v2, u0] at e2
    change |val (x * y + z) - _| ≤ _
    have t2 := abs_sub_le (val (x * y + z)) (val (x * y) + val z) (val x * val y + val z)
    rw [add_sub_add_right_eq_sub] at t2
    have t3 := abs_sub_abs_le_abs_sub (val (x * y) + val z) (val x * val y + val z)
    rw [add_sub_add_right_eq_sub] at t3
    generalize (1 : ℝ) / 2 ^ 400 = q at *
    generalize η = n at *
    linarith only [t2, e2, e1, t3, hη, n0, hv, hw]

/-- `2π` and its reciprocal, rounded. -/
private theorem pi_consts : (Fin64 (d64 wIP) ∧ |val (d64 wIP) * (2 * Real.pi) - 1| ≤ 1 / 2 ^ 50 ∧
    |val (d64 wIP)| ≤ 1592 / 10000) ∧ (Fin64 (d64 wTP) ∧ |val (d64 wTP) - 2 * Real.pi| ≤ 25 / 10 ^ 17 ∧
    |val (d64 wTP)| ≤ 63 / 10) ∧ (Fin64 (d64 wSh) ∧ val (d64 wSh) = 6755399441055744) := by
  obtain ⟨f1, v1⟩ := of_decodes qIP_ok
  obtain ⟨f2, v2⟩ := of_decodes qTP_ok
  obtain ⟨f3, v3⟩ := of_decodes qSh_ok
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  unfold qIP at v1; unfold qTP at v2; unfold qSh at v3
  push_cast at v1 v2 v3
  refine ⟨⟨f1, ?_, ?_⟩, ⟨f2, ?_, ?_⟩, f3, by rw [v3]; norm_num⟩
  · rw [v1, abs_le]; constructor <;> linarith only [p1, p2]
  · rw [v1]; norm_num [abs_le]
  · rw [v2, abs_le]; constructor <;> linarith only [p1, p2]
  · rw [v2]; norm_num [abs_le]

/-- `k`: an integer near `X/(2π)`. -/
private theorem mK_spec (b : Bool) {X : Binary64} (fX : Fin64 X) (h2 : |val X| ≤ 2 ^ 24) :
    ∃ k : ℤ, Fin64 (mK b X) ∧ val (mK b X) = k ∧ |(k : ℝ)| ≤ 2700000 ∧
      |val X - k * (2 * Real.pi)| ≤ 31417 / 10000 := by
  obtain ⟨⟨f1, e1, b1⟩, -, ⟨f3, v3⟩⟩ := pi_consts
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  norm_num at p1 p2
  have hm : |val X * val (d64 wIP)| ≤ 2671000 := (pm h2 b1).trans (by norm_num)
  have hm' := abs_le.1 hm
  -- the rounding of the sum, to an integer
  have key : Fin64 (ma b X (d64 wIP) (d64 wSh)) ∧
      |val (ma b X (d64 wIP) (d64 wSh)) - (val X * val (d64 wIP) + 6755399441055744)| ≤ 1 / 2 + 1 / 2 ^ 30 := by
    have big : ∀ v : ℝ, |v| ≤ 2 ^ 53 → |v| ≤ 2 ^ 64 := fun v h => h.trans (by norm_num)
    cases b with
    | true =>
      have hz : |val X * val (d64 wIP) + val (d64 wSh)| ≤ 2 ^ 53 := by
        rw [v3, abs_le]; norm_num; constructor <;> linarith only [hm'.1, hm'.2]
      have f := fma_fin fX f1 f3 (big64 (big _ hz))
      refine ⟨f, ?_⟩
      have := rn_half 53 (by norm_num) (by exact_mod_cast hz)
      rw [← fma_val f, v3] at this
      norm_num at this ⊢
      exact this.trans (by norm_num)
    | false =>
      obtain ⟨g, v⟩ := mul_ok fX f1 (hm.trans (by norm_num))
      have h22 := rn_half (z := val X * val (d64 wIP)) 22 (by norm_num) (hm.trans (by norm_num))
      rw [← v] at h22
      norm_num at h22
      have h22' := abs_le.1 h22
      have hz : |val (X * d64 wIP) + val (d64 wSh)| ≤ 2 ^ 53 := by
        rw [v3, abs_le]; norm_num; constructor <;> linarith only [hm'.1, hm'.2, h22'.1, h22'.2]
      obtain ⟨f, w⟩ := add_ok g f3 (big _ hz)
      refine ⟨f, ?_⟩
      have := rn_half 53 (by norm_num) (by exact_mod_cast hz)
      rw [← w, v3] at this
      have t := abs_sub_le (val (X * d64 wIP + d64 wSh)) (val (X * d64 wIP) + 6755399441055744)
        (val X * val (d64 wIP) + 6755399441055744)
      rw [add_sub_add_right_eq_sub] at t
      change |val (X * d64 wIP + d64 wSh) - _| ≤ _
      norm_num at this ⊢
      linarith only [this, t, h22]
  obtain ⟨ft, et⟩ := key
  unfold mK
  generalize ma b X (d64 wIP) (d64 wSh) = t at *
  have et' := abs_le.1 et
  norm_num at et'
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ft) 52 (by
    refine le_trans ?_ (le_abs_self _); norm_num; linarith only [et'.1, hm'.1])
  norm_num at hn
  have hk : val t - val (d64 wSh) = ((n - 6755399441055744 : ℤ) : ℝ) := by rw [hn, v3]; push_cast; ring
  have hkb : |((n - 6755399441055744 : ℤ) : ℝ)| ≤ 2700000 := by
    rw [← hk, v3, abs_le]; constructor <;> linarith only [et'.1, et'.2, hm'.1, hm'.2]
  obtain ⟨fk, vk⟩ := sub_ex ft f3 (by
    rw [hk]; refine onGrid_int _ ?_
    have : |((n - 6755399441055744 : ℤ) : ℝ)| < 2 ^ 53 := hkb.trans_lt (by norm_num)
    exact_mod_cast this) (by rw [hk]; exact hkb.trans (by norm_num))
  refine ⟨n - 6755399441055744, fk, by rw [vk, hk], hkb, ?_⟩
  rw [← hk, v3]
  -- `X - 2πk = 2π·(X·ip - k) + X·(1 - 2π·ip)`
  rw [show val X - (val t - 6755399441055744) * (2 * Real.pi) =
    -(val X * (val (d64 wIP) * (2 * Real.pi) - 1)) -
      (val t - (val X * val (d64 wIP) + 6755399441055744)) * (2 * Real.pi) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul (val t - _), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have a1 := (pm h2 e1).trans (show _ ≤ (1 / 10000000 : ℝ) by norm_num)
  have a2 := mul_le_mul et (show 2 * Real.pi ≤ 2 * (3927 / 1250) by linarith only [p2]) (by positivity)
    (by positivity)
  norm_num at a1 a2 ⊢
  linarith only [a1, a2]

/-- `r`: within `2^-27` of `X - 2πk`. -/
private theorem mR_spec (b : Bool) {X : Binary64} (fX : Fin64 X) (h2 : |val X| ≤ 2 ^ 24) :
    Fin64 (mR b X) ∧ |val (mR b X)| ≤ 31418 / 10000 ∧
      |Real.sin (val X) - Real.sin (val (mR b X))| ≤ 1 / 2 ^ 27 := by
  obtain ⟨k, fk, vk, bk, hk⟩ := mK_spec b fX h2
  obtain ⟨-, ⟨f2, e2, b2⟩, -⟩ := pi_consts
  have vn := val_neg fk
  have fn := neg_fin fk
  have hp : |val (-(mK b X)) * val (d64 wTP)| ≤ 2700000 * (63 / 10) :=
    pm (by rw [vn, vk, abs_neg]; exact bk) b2
  obtain ⟨fr, er⟩ := maG b fn f2 fX (hp.trans (by norm_num)) (h2.trans (by norm_num))
  unfold mR
  have d1 : val (-(mK b X)) * val (d64 wTP) + val X - (val X - k * (2 * Real.pi)) =
      -(k * (val (d64 wTP) - 2 * Real.pi)) := by rw [vn, vk]; ring
  have d2 : |val (-(mK b X)) * val (d64 wTP) + val X - (val X - k * (2 * Real.pi))| ≤ 7 / 10 ^ 10 := by
    rw [d1, abs_neg]; exact (pm bk e2).trans (by norm_num)
  have d3 := abs_le_of_sub d2
  generalize val (ma b (-(mK b X)) (d64 wTP) X) = r at *
  generalize val (-(mK b X)) * val (d64 wTP) = m at *
  have q0 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 10 ^ 100 := by norm_num
  generalize (1 : ℝ) / 2 ^ 400 = q at *
  have d4 : |r - (val X - k * (2 * Real.pi))| ≤ 1 / 2 ^ 27 := by
    have t := abs_sub_le r (m + val X) (val X - k * (2 * Real.pi))
    norm_num at hp er d2 d3 hk q0 ⊢
    linarith only [t, er, d2, d3, hk, hp, q0]
  refine ⟨fr, ?_, ?_⟩
  · have := abs_le_of_sub d4; norm_num at this ⊢; linarith only [this, hk]
  · have e : Real.sin (val X) = Real.sin (val X - k * (2 * Real.pi)) :=
      (Real.sin_sub_int_mul_two_pi _ _).symm
    rw [e]
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [abs_sub_comm]; exact d4

/-- A product by `0` disappears. -/
private theorem ma0 (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z)
    (h : val x = 0) (h2 : |val z| ≤ 2 ^ 60) : val (ma b x y z) = val z := by
  have e0 : val x * val y = 0 := by rw [h, zero_mul]
  have g := roundAt_of_onGrid (onGrid_val fz)
  cases b with
  | true =>
    have f : Fin64 (ExecFloat.Binary.fma x y z) := fma_fin fx fy fz (big64 (by
      rw [e0, zero_add]; exact h2.trans (by norm_num)))
    change val (ExecFloat.Binary.fma x y z) = _
    rw [fma_val f, e0, zero_add, g]
  | false =>
    obtain ⟨f1, v1⟩ := mul_ok fx fy (by rw [e0, abs_zero]; norm_num)
    have v0 : val (x * y) = 0 := by
      rw [v1, e0]; exact_mod_cast roundAt_of_onGrid (onGrid_int 0 (by norm_num))
    obtain ⟨f2, v2⟩ := add_ok f1 fz (by rw [v0, zero_add]; exact h2.trans (by norm_num))
    change val (x * y + z) = _
    rw [v2, v0, zero_add, g]

/-- For `|X| ≤ 3`, `r = X` and `-2πk = 0`. -/
private theorem red_small (b : Bool) {X : Binary64} (fX : Fin64 X) (h : |val X| ≤ 3) :
    val (mR b X) = val X ∧ val (mD b X) = 0 := by
  obtain ⟨k, fk, vk, -, hk⟩ := mK_spec b fX (h.trans (by norm_num))
  obtain ⟨-, ⟨f2, -, -⟩, -⟩ := pi_consts
  have p1 := Real.pi_gt_d4
  norm_num at p1
  have k0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have a := abs_sub_abs_le_abs_sub (k * (2 * Real.pi)) (val X)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at a
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.pi)
    linarith only [a, this, hk, h, p1]
  have vn : val (-(mK b X)) = 0 := by rw [val_neg fk, vk, k0]; simp
  refine ⟨ma0 b (neg_fin fk) f2 fX vn (h.trans (by norm_num)), ?_⟩
  unfold mD
  obtain ⟨-, v⟩ := mul_ok (neg_fin fk) f2 (by rw [vn, zero_mul, abs_zero]; norm_num)
  rw [v, vn, zero_mul]
  exact_mod_cast roundAt_of_onGrid (onGrid_int 0 (by norm_num))

/-- `r = X - 2πk`, nearly, with the rounded `-2πk`. -/
private theorem red_sum (b : Bool) {X : Binary64} (fX : Fin64 X) (h2 : |val X| ≤ 2 ^ 24) :
    Fin64 (mD b X) ∧ |val (mD b X)| ≤ |val X| + 4 ∧
      |val (mD b X) + val X - val (mR b X)| ≤ 1 / 2 ^ 50 * (|val X| + 4) := by
  obtain ⟨-, br, -⟩ := mR_spec b fX h2
  obtain ⟨k, fk, vk, bk, -⟩ := mK_spec b fX h2
  obtain ⟨-, ⟨f2, -, b2⟩, -⟩ := pi_consts
  have fn := neg_fin fk
  have bn : |val (-(mK b X))| ≤ 2700000 := by rw [val_neg fk, vk, abs_neg]; exact bk
  have hp := pm bn b2
  obtain ⟨-, er⟩ := maG b fn f2 fX (hp.trans (by norm_num)) (h2.trans (by norm_num))
  obtain ⟨fd, ed, -⟩ := rn_mul fn f2 bn b2 (by norm_num)
  have hη : η ≤ 1 / 2 ^ 300 := by
    rw [show (1 : ℝ) / 2 ^ 300 = 2 ^ (-300 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at ed
  change |val (mR b X) - _| ≤ _ at er
  change |val (mD b X) - _| ≤ _ at ed
  refine ⟨fd, ?_⟩
  have q0 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 10 ^ 80 := by norm_num
  have q1 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 10 ^ 80 := by norm_num
  generalize (1 : ℝ) / 2 ^ 400 = n1 at *
  generalize (1 : ℝ) / 2 ^ 300 = n2 at *
  generalize η = n3 at *
  generalize val (mR b X) = r at *
  generalize val (mD b X) = d at *
  generalize val (-(mK b X)) * val (d64 wTP) = m at *
  generalize val X = x at *
  have a1 := abs_sub_le (m + x) r 0
  rw [abs_sub_comm (m + x) r, sub_zero, sub_zero] at a1
  have a2 := abs_sub (m + x) x
  rw [add_sub_cancel_right] at a2
  have a3 := abs_le_of_sub ed
  have a4 := abs_sub_le (d + x) (m + x) r
  rw [add_sub_add_right_eq_sub, abs_sub_comm (m + x) r] at a4
  have x0 := abs_nonneg x
  norm_num at q0 q1 ⊢
  constructor
  · linarith only [a1, a2, a3, er, ed, br, q0, q1, hη, x0, h2]
  · linarith only [a1, a2, a4, er, ed, br, q0, q1, hη, x0]

/-- `rV` against its polynomial. -/
private theorem rV_err (b : Bool) {r D : Binary64} (fr : Fin64 r) (fD : Fin64 D) (br : |val r| ≤ 31418 / 10000)
    (bD : |val D| ≤ 2 ^ 25) : Fin64 (rV b r D) ∧
      |val (rV b r D) - (val r * (val r * val r) * polyU (val r * val r) + val D)| ≤
        1 / 2 ^ 36 * (|val r| * (val r * val r)) + 1 / 2 ^ 51 * |val D| + 1 / 2 ^ 380 := by
  have bZ : |val r * val r| ≤ 99 / 10 := (pm br br).trans (by norm_num)
  have Z0 := mul_self_nonneg (val r)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fz, ez, kz⟩ := rn_mul fr fr br br (by norm_num)
  have ez' : |val (r * r) - val r * val r| ≤ 1 / 2 ^ 49 := ez.trans (by
    have := mul_le_mul_of_nonneg_left bZ (by norm_num [u] : (0 : ℝ) ≤ u)
    exact (add_le_add_left this _).trans (by norm_num [u, η]))
  obtain ⟨⟨f2, e2⟩, ⟨fP, eP⟩, ⟨fT, eT⟩, bP, bT⟩ := pU_err b fz ez' bZ
  have k2 : |val (r * r * (r * r))| ≤ 100 := by
    have := abs_le_of_sub e2
    have h := pm bZ bZ
    norm_num at this h ⊢; linarith only [this, h]
  obtain ⟨g1, h1, l1⟩ := rn_mul fr fz br kz (by norm_num)
  obtain ⟨g2, h2, l2⟩ := rn_mul g1 f2 l1 k2 (by norm_num)
  have kP := abs_le_of_sub eP
  have kT := abs_le_of_sub eT
  have kP1 : |val (pP b (r * r))| ≤ 1 := by norm_num at kP bP ⊢; linarith only [kP, bP]
  have kT1 : |val (pT b (r * r))| ≤ 1 := by norm_num at kT bT ⊢; linarith only [kT, bT]
  obtain ⟨g3, h3⟩ := maG b g1 fP fD ((pm l1 kP1).trans (by norm_num)) (bD.trans (by norm_num))
  have l3 : |val (ma b (r * (r * r)) (pP b (r * r)) D)| ≤ 2 ^ 60 := by
    have a := abs_le_of_sub h3
    have c := abs_add_le (val (r * (r * r)) * val (pP b (r * r))) (val D)
    have e := pm l1 kP1
    linarith only [a, c, e, bD]
  obtain ⟨g4, h4⟩ := maG b g2 fT g3 ((pm l2 kT1).trans (by norm_num)) l3
  refine ⟨g4, ?_⟩
  rw [hu] at ez h1 h2
  rw [abs_of_nonneg Z0] at ez bZ
  have key := sum_real (n := 1 / 2 ^ 400) (br.trans (by norm_num)) Z0 bZ (by positivity)
    (ez.trans (by linarith only [hη])) e2 (h1.trans (by linarith only [hη])) (h2.trans (by linarith only [hη]))
    eP bP eT bT h3 h4
  rw [show polyU (val r * val r) = (qU1 : ℝ) * (val r * val r) + qU0 + val r * val r * (val r * val r) *
    (val r * val r * (val r * val r) * ((qU5 : ℝ) * (val r * val r) + qU4) + ((qU3 : ℝ) * (val r * val r) + qU2)) by
      unfold polyU; ring]
  have k : 2000 * ((1 : ℝ) / 2 ^ 400) ≤ 1 / 2 ^ 380 := by norm_num
  generalize (1 : ℝ) / 2 ^ 380 = n1 at *
  generalize (1 : ℝ) / 2 ^ 400 = n2 at *
  exact key.trans (by linarith only [k])

/-- `r³·U(r²)` against `sin r - r`. -/
private theorem polyU_sin {r : ℝ} (h : |r| ≤ 31418 / 10000) :
    |r * (r * r) * polyU (r * r) - sinmxR r| ≤ 101 / 100 / 2 ^ 31 * (|r| * (r * r)) := by
  have h0 := mul_self_nonneg r
  have hz : r * r ≤ 99 / 10 := (le_abs_self _).trans ((pm h h).trans (by norm_num))
  obtain ⟨S, hS, hT⟩ := sinmx_S r
  rw [sq] at hT
  have hP := polyU_tay h0 hz
  have hr : (r * r) ^ 11 / 15511210043330985984000000 ≤ 1 / 2 ^ 45 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hz 11) (by norm_num)).trans (by norm_num)
  have d : |polyU (r * r) - S| ≤ 101 / 100 / 2 ^ 31 := by
    have a := abs_sub_le (polyU (r * r)) (tay (r * r)) S
    rw [abs_sub_comm (tay _) S] at a
    norm_num at hP hr ⊢; linarith only [a, hP, hT, hr]
  rw [hS, show r * (r * r) * polyU (r * r) - r ^ 3 * S = r * (r * r) * (polyU (r * r) - S) by ring, abs_mul,
    abs_mul r, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right d (mul_nonneg (abs_nonneg _) h0)

/-- `|sin r - r|` against `|r|³`. -/
private theorem sinmx_cube {r : ℝ} (h : |r| ≤ 3) : 79 / 1000 * (|r| * (r * r)) ≤ |sinmxR r| := by
  have h0 := mul_self_nonneg r
  have hz : r * r ≤ 9 := (le_abs_self _).trans ((pm h h).trans (by norm_num))
  obtain ⟨S, hS, hT⟩ := sinmx_S r
  rw [sq] at hT
  have hr : (r * r) ^ 11 / 15511210043330985984000000 ≤ 1 / 1000 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hz 11) (by norm_num)).trans (by norm_num)
  have a := abs_sub_abs_le_abs_sub (tay (r * r)) S
  rw [abs_sub_comm (tay _) S] at a
  have b := tay_le h0 hz
  have hS1 : 79 / 1000 ≤ |S| := by linarith only [a, b, hT, hr]
  rw [hS, show r ^ 3 * S = r * (r * r) * S by ring, abs_mul, abs_mul r, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_left hS1 (mul_nonneg (abs_nonneg _) h0)

/-- **The kernel.** -/
theorem uV_err (b : Bool) {X : Binary64} (fX : Fin64 X) (h : |val X| ≤ 2 ^ 24) :
    Fin64 (uV b X) ∧ |val (uV b X) - sinmxR (val X)| ≤ 1 / 2 ^ 26 * |sinmxR (val X)| + 1 / 2 ^ 300 := by
  obtain ⟨fr, br, er⟩ := mR_spec b fX h
  obtain ⟨fD, bD, eD⟩ := red_sum b fX h
  obtain ⟨fy, ey⟩ := rV_err b fr fD br (bD.trans (by norm_num at h ⊢; linarith only [h]))
  refine ⟨fy, ?_⟩
  change |val (uV b X) - _| ≤ _ at ey
  have hP := polyU_sin br
  have q0 : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 300 := by norm_num
  have t1 := abs_sub_le (val (uV b X)) (val (mR b X) * (val (mR b X) * val (mR b X)) *
    polyU (val (mR b X) * val (mR b X)) + val (mD b X)) (sinmxR (val X))
  rcases le_total |val X| 3 with h3 | h3
  · obtain ⟨vr, vD⟩ := red_small b fX h3
    rw [vr] at hP
    rw [vr, vD, add_zero] at t1
    rw [vr, vD, add_zero, abs_zero] at ey
    have hc := sinmx_cube h3
    have A0 := mul_nonneg (abs_nonneg (val X)) (mul_self_nonneg (val X))
    generalize (1 : ℝ) / 2 ^ 380 = n1 at *
    generalize (1 : ℝ) / 2 ^ 300 = n2 at *
    linarith only [t1, ey, hP, hc, A0, q0]
  · have hF := sinmx_ge (val X)
    have t2 : |val (mR b X) * (val (mR b X) * val (mR b X)) * polyU (val (mR b X) * val (mR b X)) + val (mD b X) -
        sinmxR (val X)| ≤ |val (mR b X) * (val (mR b X) * val (mR b X)) * polyU (val (mR b X) * val (mR b X)) -
          sinmxR (val (mR b X))| + (|Real.sin (val X) - Real.sin (val (mR b X))| +
            |val (mD b X) + val X - val (mR b X)|) := by
      generalize val (mR b X) * (val (mR b X) * val (mR b X)) * polyU (val (mR b X) * val (mR b X)) = Y
      rw [show Y + val (mD b X) - sinmxR (val X) = (Y - sinmxR (val (mR b X))) +
          (-(Real.sin (val X) - Real.sin (val (mR b X))) + (val (mD b X) + val X - val (mR b X))) by
            unfold sinmxR; ring]
      have a := abs_add_le (Y - sinmxR (val (mR b X)))
        (-(Real.sin (val X) - Real.sin (val (mR b X))) + (val (mD b X) + val X - val (mR b X)))
      have c := abs_add_le (-(Real.sin (val X) - Real.sin (val (mR b X)))) (val (mD b X) + val X - val (mR b X))
      rw [abs_neg] at c
      linarith only [a, c]
    have bA : |val (mR b X)| * (val (mR b X) * val (mR b X)) ≤ 3102 / 100 := by
      have := pm br (pm br br)
      rw [abs_mul, abs_of_nonneg (mul_self_nonneg (val (mR b X)))] at this
      exact this.trans (by norm_num)
    have q1 : (1 : ℝ) / 2 ^ 380 ≤ 1 / 10 ^ 50 := by norm_num
    have q2 : (0 : ℝ) ≤ 1 / 2 ^ 300 := by positivity
    generalize (1 : ℝ) / 2 ^ 380 = n1 at *
    generalize (1 : ℝ) / 2 ^ 300 = n2 at *
    norm_num at q1
    linarith only [t1, t2, ey, hP, er, eD, bD, bA, hF, h3, q1, q2]

end Mathri.Special.Sinmx.F32
