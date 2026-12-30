/-
One step of the fraction for two parameters of at least 8 in doubles (`f2S`), and its elementary parts: a product added to a double (`pFm_any`), and a small
integer times the scale added to a parameter (`ma_ex`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowD
public import Mathri.Special.BetaincReg.F64.SerD
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `p`, `q` and `1/((a+2n-1)·e)`. -/
structure F2V where
  p : Binary64
  q : Binary64
  iv : Binary64

/-- What the steps share: the scale, the scaled parameters, `x`, `x·e`, `(a - L)·e`, `is`, `is/e`, `L` and `1 + y`. -/
structure F2C where
  e : Binary64
  as : Binary64
  bs : Binary64
  X : Binary64
  Xe : Binary64
  rx : Binary64
  is : Binary64
  isf : Binary64
  L : Binary64
  Y1 : Binary64

/-- `α_n·is²`, `n` the double `k`. -/
def f2A (b : Bool) (c : F2C) (k iv : Binary64) : Binary64 :=
  (pFm b (k - dK 1) c.e c.as * iv * (pFm b (k - dK 1) c.Xe c.rx * iv)) * (k * (pFm b (-k) c.e c.bs * c.X * c.is * c.isf))

/-- `β_(n-1)·is`. -/
def f2B (b : Bool) (c : F2C) (k iv iv1 : Binary64) : Binary64 :=
  (k - dK 1 + (k - dK 1) * (pFm b (-(k - dK 1)) c.e c.bs * c.X * iv1) + pFm b (k - dK 1) c.e c.as * iv * (c.L + dK 1 + (k - dK 1) * c.Y1)) * c.is

/-- The step from `n` to `n - 1`. -/
def f2S (b : Bool) (c : F2C) (k : Binary64) (s : F2V) : F2V :=
  let iv1 := dK 1 / pFm b (dK 2 * (k - dK 1) - dK 1) c.e c.as
  ⟨pFm b (f2B b c k s.iv iv1) s.p (f2A b c k s.iv * s.q), s.p, iv1⟩

/-- One rounding of a product and a sum. -/
private theorem fma_any {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h : |val x * val y + val z| ≤ 2 ^ 1000) :
    Fin64 (pFm true x y z) ∧ val (pFm true x y z) = Model.roundAt fmt (val x * val y + val z) := by
  have e : pFm true x y z = ExecFloat.Binary.fma x y z := rfl
  have f : Fin64 (ExecFloat.Binary.fma x y z) := fma_fin fx fy fz
    (h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [e]
  exact ⟨f, fma_val f⟩

/-- **A product added to a double.** -/
theorem pFm_any (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ 2 ^ 990) (h2 : |val z| ≤ 2 ^ 990) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤
      1 / 2 ^ 53 * |val x * val y + val z| + (1 / 2 ^ 53 + 1 / 2 ^ 106) * |val x * val y| + 1 / 2 ^ 1073 := by
  have big : (2 : ℝ) ^ 990 * 8 ≤ 2 ^ 1000 := by norm_num
  have B0 : (1 : ℝ) ≤ 2 ^ 990 := one_le_pow₀ (by norm_num)
  have s0 := abs_add_le (val x * val y) (val z)
  have p0 := abs_nonneg (val x * val y)
  cases b with
  | true =>
    obtain ⟨f, v⟩ := fma_any fx fy fz (by linarith)
    refine ⟨f, ?_⟩
    have e := u_eta (val x * val y + val z)
    rw [← v] at e
    refine le_trans e ?_
    have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1073 := by norm_num
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 106 by positivity) p0]
  | false =>
    obtain ⟨f1, v1, -⟩ := op_mul fx fy (by linarith)
    have e1 := u_eta (val x * val y)
    rw [← v1] at e1
    have t1 := abs_add_le (val (x * y) - val x * val y) (val x * val y)
    rw [sub_add_cancel] at t1
    have t2 := abs_add_le (val (x * y)) (val z)
    have n1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    obtain ⟨f2, v2, -⟩ := op_add f1 fz (by linarith)
    refine ⟨f2, ?_⟩
    have e2 := u_eta (val (x * y) + val z)
    rw [← v2] at e2
    change |val (x * y + z) - (val x * val y + val z)| ≤ _
    have t3 := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
    rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at t3
    have t4 := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at t4
    have m := mul_le_mul_of_nonneg_left (t3.trans (add_le_add_left e1 _)) (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have k1 : (1 : ℝ) / 2 ^ 1073 = 4 * (1 / 2 ^ 1075) := by norm_num
    have k2 : (1 : ℝ) / 2 ^ 106 = 1 / 2 ^ 53 * (1 / 2 ^ 53) := by norm_num
    have k3 : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    have et0 : (0 : ℝ) < 1 / 2 ^ 1075 := by positivity
    rw [k1, k2]
    have k4 := mul_le_mul_of_nonneg_right k3 et0.le
    generalize (1 : ℝ) / 2 ^ 1075 = η at *
    generalize (1 : ℝ) / 2 ^ 53 = ν at *
    linarith

/-- The scale. -/
def Scl (s : ℝ) : Prop := s = 1 ∨ s = 1 / 2 ^ 400

theorem Scl.pos {s : ℝ} (h : Scl s) : 1 / 2 ^ 400 ≤ s ∧ s ≤ 1 := by
  rcases h with rfl | rfl
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩

/-- **A small integer times the scale, added to a double**: one rounding. -/
theorem ma_ex (b : Bool) {k e z : Binary64} {n : ℤ} {s : ℝ} (fk : Fin64 k) (vk : val k = n) (hn : |n| ≤ 60) (fe : Fin64 e) (ve : val e = s) (hs : Scl s) (fz : Fin64 z)
    (hz : |val z| ≤ 2 ^ 700) : Fin64 (pFm b k e z) ∧ |val (pFm b k e z) - (n * s + val z)| ≤ 1 / 2 ^ 53 * |n * s + val z| + 1 / 2 ^ 1075 := by
  have n60 : |(n : ℝ)| ≤ 60 := by exact_mod_cast hn
  obtain ⟨s0, s1⟩ := hs.pos
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have m : |(n : ℝ) * s| ≤ 60 := by rw [abs_mul, abs_of_pos sp]; exact (mul_le_mul n60 s1 sp.le (by norm_num)).trans (by norm_num)
  have big : (2 : ℝ) ^ 700 + 60 ≤ 2 ^ 1000 := by norm_num
  have t := abs_add_le ((n : ℝ) * s) (val z)
  have er := u_eta (n * s + val z)
  cases b with
  | true =>
    obtain ⟨f, v⟩ := fma_any fk fe fz (by rw [vk, ve]; linarith)
    refine ⟨f, ?_⟩
    rw [vk, ve] at v
    rw [v]; exact er
  | false =>
    obtain ⟨f1, v1, -⟩ := op_mul fk fe (by rw [vk, ve]; linarith [show (0 : ℝ) ≤ 2 ^ 700 by positivity])
    have g : OnGrid ((n : ℝ) * s) := by
      have h53 : |n| < 2 ^ 53 := lt_of_le_of_lt hn (by norm_num)
      rcases hs with rfl | rfl
      · rw [mul_one]; exact onGrid_int n h53
      · exact ⟨n, -400, by rw [zpow_neg, one_div]; norm_cast, h53, by norm_num⟩
    rw [vk, ve, roundAt_of_onGrid g] at v1
    obtain ⟨f2, v2, -⟩ := op_add f1 fz (by rw [v1]; linarith)
    refine ⟨f2, ?_⟩
    change |val (k * e + z) - _| ≤ _
    rw [v2, v1]; exact er

end Mathri.Special.BetaincReg.F64
