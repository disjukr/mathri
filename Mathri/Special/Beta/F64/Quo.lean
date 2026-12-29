/-
A quotient and its rest with FMA (`b`) or without: `q = RN(x/y)` and `x - q·y` (`quoR`, `quo_spec`), for the binary64 `beta` and
`lbeta` (docs/beta64.md).
-/
module

public import Mathri.Special.Beta.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `x - q·y`. -/
def quoR (b : Bool) (q x y : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (-q) y x else (x - q * y) - mulE b q y (q * y)

/-- `quoR` on `[q, …]`. -/
def quoRIR (b : Bool) {Γ : List Ty} (x y : Var Γ .f64) : Exp (.f64 :: Γ) .f64 :=
  if b then .fma64 (.neg64 (v# 0)) (.var y.succ) (.var x.succ)
  else .let_ "p" (.mul64 (v# 0) (.var y.succ)) <|
    .sub64 (.sub64 (.var x.succ.succ) (v# 0)) (mulEIR b (v# 1) (.var y.succ.succ) (v# 0))

theorem quoRIR_eval (b : Bool) {Γ : List Ty} (x y : Var Γ .f64) (pool : ℕ → Binary32) (q : Binary64) (ρ : Env Γ) :
    (quoRIR b x y).evalP pool (.cons q ρ) = quoR b q (ρ.get x) (ρ.get y) := by
  cases b
  · simp only [quoRIR, quoR, Bool.false_eq_true, ite_false, Exp.evalP, mulEIR_eval, Env.get]
  · simp only [quoRIR, quoR, ite_true, Exp.evalP, Env.get]

private theorem zc (n : ℕ) : (2 : ℝ) ^ (n : ℤ) = 2 ^ n := zpow_natCast 2 n
private theorem zi (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = 1 / 2 ^ n := by rw [zpow_neg, zpow_natCast, one_div]

/-- **The quotient and its rest**. -/
theorem quo_spec (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx0 : 1 / 2 ^ 160 ≤ val x) (hx1 : val x ≤ 2 ^ 80)
    (hy0 : 1 / 2 ^ 484 ≤ val y) (hy1 : val y ≤ 2 ^ 500) (h0 : 1 / 2 ^ 483 ≤ val x / val y) (h1 : val x / val y ≤ 2 ^ 499) :
    Fin64 (x / y) ∧ |val (x / y) - val x / val y| ≤ val x / val y * (1 / 2 ^ 53 + 1 / 2 ^ 400) ∧
      Fin64 (quoR b (x / y) x y) ∧ |val (quoR b (x / y) x y) - (val x - val (x / y) * val y)| ≤ val x / 2 ^ 101 ∧
        |val x - val (x / y) * val y| ≤ val x * (9 / 8 / 2 ^ 53) := by
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy0
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) hx0
  have Q0 : 0 < val x / val y := by positivity
  have hQ : val x / val y * val y = val x := by field_simp
  have b1 : (2 : ℝ) ^ 499 ≤ 2 ^ (1023 : ℤ) := by rw [← zc]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fq := div_fin fx fy y0.ne' (by rw [abs_of_pos Q0]; exact h1.trans b1)
  have eq := rerr (val x / val y)
  rw [← div_val fy fq, abs_of_pos Q0] at eq
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 483 * (1 / 2 ^ 400) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t2 := mul_le_mul_of_nonneg_right h0 (show (0 : ℝ) ≤ 1 / 2 ^ 400 by positivity)
  have t3 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 120 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have eq2 : |val (x / y) - val x / val y| ≤ val x / val y * (1 / 2 ^ 53 + 1 / 2 ^ 400) := by linarith only [eq, t1, t2]
  refine ⟨fq, eq2, ?_⟩
  have eq3 : |val (x / y) - val x / val y| ≤ val x / val y * (17 / 16 / 2 ^ 53) :=
    eq2.trans (mul_le_mul_of_nonneg_left (by linarith only [t3]) Q0.le)
  set q := x / y
  have eq' := abs_le.1 eq3
  have E1 : |val x - val q * val y| ≤ val x * (17 / 16 / 2 ^ 53) := by
    rw [show val x - val q * val y = -((val q - val x / val y) * val y) by rw [sub_mul, hQ]; ring, abs_neg, abs_mul, abs_of_pos y0]
    have := mul_le_mul_of_nonneg_right eq3 y0.le
    rwa [mul_right_comm, hQ] at this
  have E1' := abs_le.1 E1
  have hqa : |val q * val y| ≤ val x * (1 + 1 / 2 ^ 52) := by
    rw [abs_le]; constructor <;> linarith only [E1'.1, E1'.2, x0]
  have X0 : (1 : ℝ) / 2 ^ 1000 ≤ val x / 2 ^ 120 := by
    have := div_le_div_of_nonneg_right hx0 (show (0 : ℝ) ≤ 2 ^ 120 by positivity)
    refine le_trans ?_ this
    rw [div_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have t9 : (1 : ℝ) / 2 ^ 999 = 2 * (1 / 2 ^ 1000) := by norm_num
  have B : (2 : ℝ) ^ 90 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  suffices h : Fin64 (quoR b q x y) ∧ |val (quoR b q x y) - (val x - val q * val y)| ≤ val x / 2 ^ 101 from
    ⟨h.1, h.2, E1.trans (mul_le_mul_of_nonneg_left (by norm_num) x0.le)⟩
  unfold quoR
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have q0 : 0 < val q := by linarith only [eq'.1, Q0]
    obtain ⟨fp, fe, ep, ee⟩ := mulE_wide false fq fy
        (by rw [abs_of_pos q0, show (-484 : ℤ) = -((484 : ℕ) : ℤ) by norm_num, zi]
            have : (1 : ℝ) / 2 ^ 483 = 2 * (1 / 2 ^ 484) := by norm_num
            linarith only [eq'.1, h0, this, Q0])
        (by rw [abs_of_pos q0, show (500 : ℤ) = ((500 : ℕ) : ℤ) by norm_num, zc]
            have : (2 : ℝ) ^ 500 = 2 * 2 ^ 499 := by norm_num
            linarith only [eq'.2, h1, this, Q0])
        (by rw [abs_of_pos y0, show (-484 : ℤ) = -((484 : ℕ) : ℤ) by norm_num, zi]; exact hy0)
        (by rw [abs_of_pos y0, show (500 : ℤ) = ((500 : ℕ) : ℤ) by norm_num, zc]; exact hy1)
        (by rw [show (900 : ℤ) = ((900 : ℕ) : ℤ) by norm_num, zc]
            have : (2 : ℝ) ^ 90 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            linarith only [this, hqa, hx1])
    rw [t9] at ee
    have ep' := abs_le.1 ep
    have s1 : |val x - val (q * y)| ≤ val x * (3 / 2 ^ 53) := by
      rw [abs_le]; constructor <;> linarith only [ep'.1, ep'.2, hqa, E1'.1, E1'.2, X0, x0]
    obtain ⟨g1, -, r1⟩ := op_sub fx fp (by linarith only [s1, B, hx1])
    have r1' := abs_le.1 r1
    have ee' := abs_le.1 ee
    have hb1 : |val (x - q * y) - val (mulE false q y (q * y)) - (val x - val q * val y)| ≤ val x / 2 ^ 103 := by
      rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, ee'.1, ee'.2, s1, hqa, X0, x0]
    have hb1' := abs_le.1 hb1
    have s2 : |val (x - q * y) - val (mulE false q y (q * y))| ≤ val x * (2 / 2 ^ 53) := by
      rw [abs_le]; constructor <;> linarith only [hb1'.1, hb1'.2, E1'.1, E1'.2, x0]
    obtain ⟨g2, -, r2⟩ := op_sub g1 fe (by linarith only [s2, B, hx1])
    have r2 := abs_le.1 r2
    refine ⟨g2, ?_⟩
    rw [abs_le]; constructor <;> linarith only [r2.1, r2.2, s2, hb1'.1, hb1'.2, X0, x0]
  · simp only [ite_true]
    have fn : Fin64 (-q) := neg_fin fq
    have vn : val (-q) = -val q := val_neg fq
    have s : |val (-q) * val y + val x| ≤ val x * (17 / 16 / 2 ^ 53) := by
      rw [vn, show -val q * val y + val x = val x - val q * val y by ring]; exact E1
    have g := fma_fin fn fy fx (s.trans (by have := big900; linarith only [this, B, hx1]))
    have r := rerr (val (-q) * val y + val x)
    rw [← fma_val g] at r
    refine ⟨g, ?_⟩
    rw [show val x - val q * val y = val (-q) * val y + val x by rw [vn]; ring]
    linarith only [r, s, X0, x0]

end Mathri.Special.Beta.F64
