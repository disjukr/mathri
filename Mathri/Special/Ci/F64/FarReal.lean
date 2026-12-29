/-
The errors of `Ci(a)`, `a ≥ 8`, over the reals (`far_real`): the products of the pairs of `a·f(a)`, `a·g(a)`, `sin a` and `cos a`,
the change of `a·f` and `a·g` from `1/u` to `a`, and the residual of `u = RN(1/a)`.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.Ci.F64

private theorem mb {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem A3 {x y z A B C : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z| ≤ C) : |x + y + z| ≤ A + B + C :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)

/-- The products of the pairs. -/
private theorem prods {U F S0 N C0 f0 g0 X Y : ℝ} (U0 : 0 < U) (U1 : U ≤ 1 / 2 ^ 60) (hF : |F - f0| ≤ U) (hN : |N + g0| ≤ U)
    (hS : |X - S0| ≤ 41 * U) (hC : |Y - C0| ≤ 41 * U) (S1 : |S0| ≤ 1) (C1 : |C0| ≤ 1) (f1 : |f0| ≤ 129 / 128) (g1 : |g0| ≤ 5 / 32) :
    |F * X + N * Y - (f0 * S0 - g0 * C0)| ≤ 50 * U := by
  have UU : U * U ≤ 1 / 2 ^ 60 * U := mul_le_mul_of_nonneg_right U1 U0.le
  rw [show F * X + N * Y - (f0 * S0 - g0 * C0) =
    ((F - f0) * (X - S0) + (N + g0) * (Y - C0)) + ((F - f0) * S0 + (N + g0) * C0) + (f0 * (X - S0) + -(g0 * (Y - C0))) by ring]
  refine (A3 ((abs_add_le _ _).trans (add_le_add (mb hF hS) (mb hN hC))) ((abs_add_le _ _).trans (add_le_add (mb hF S1) (mb hN C1)))
    ((abs_add_le _ _).trans (add_le_add (mb f1 hS) ((abs_neg _).le.trans (mb g1 hC))))).trans ?_
  norm_num at UU ⊢; linarith only [UU, U0]

/-- The correction. -/
private theorem corr {q u e e' S0 C0 X Y : ℝ} (q0 : 0 < q) (q1 : q ≤ 1 / 8) (u0 : 0 < u) (u1 : u ≤ 1 / 8) (hq : q - u = q * e)
    (he : |e| ≤ 1 / 2 ^ 52) (he' : |e' - e| ≤ 1 / 2 ^ 100) (S1 : |S0| ≤ 1) (C1 : |C0| ≤ 1) (hX : |X - S0| ≤ 1 / 2 ^ 50) (hY : |Y - C0| ≤ 1 / 2 ^ 50) :
    |13 / 8 * (q ^ 2 - u ^ 2) * S0 + 57 / 64 * (q - u) * C0 - u * e' * (13 / 4 * (u * X) + 57 / 64 * Y)| ≤ 1 / 2 ^ 90 := by
  have aq : |q| ≤ 1 / 8 := by rwa [abs_of_pos q0]
  have au : |u| ≤ 1 / 8 := by rwa [abs_of_pos u0]
  have d : |q - u| ≤ 1 / 8 * (1 / 2 ^ 52) := by rw [hq]; exact mb aq he
  have a1 := mb (mb d he) (mb (show |(13 / 8 : ℝ) * (q + 2 * u)| ≤ 1 by
    rw [abs_of_pos (by positivity)]; linarith only [q1, u1]) S1)
  have a2 := mb (mb d he) (mb (show |(57 / 64 : ℝ)| ≤ 1 by rw [abs_of_pos] <;> norm_num) C1)
  have e2 : |e'| ≤ 1 / 2 ^ 51 := by
    have := abs_add_le (e' - e) e; rw [sub_add_cancel] at this; norm_num at this he he' ⊢; linarith only [this, he, he']
  have b0 : |13 / 4 * (u * S0) + 57 / 64 * C0| ≤ 2 := by
    refine (abs_add_le _ _).trans ((add_le_add (mb (le_of_eq (abs_of_pos (by norm_num))) (mb au S1)) (mb (le_of_eq (abs_of_pos (by norm_num))) C1)).trans ?_)
    norm_num
  have b1 : |13 / 4 * (u * (X - S0)) + 57 / 64 * (Y - C0)| ≤ 2 * (1 / 2 ^ 50) := by
    refine (abs_add_le _ _).trans ((add_le_add (mb (le_of_eq (abs_of_pos (by norm_num))) (mb au hX)) (mb (le_of_eq (abs_of_pos (by norm_num))) hY)).trans ?_)
    norm_num
  have a3 := mb (mb au he') b0
  have a4 := mb (mb au e2) b1
  rw [show 13 / 8 * (q ^ 2 - u ^ 2) * S0 + 57 / 64 * (q - u) * C0 - u * e' * (13 / 4 * (u * X) + 57 / 64 * Y) =
    ((q - u) * e * (13 / 8 * (q + 2 * u) * S0) + (q - u) * e * (57 / 64 * C0)) + -(u * (e' - e) * (13 / 4 * (u * S0) + 57 / 64 * C0)) +
      -(u * e' * (13 / 4 * (u * (X - S0)) + 57 / 64 * (Y - C0))) by
    have h2 : q ^ 2 - u ^ 2 = (q - u) * e * (q + 2 * u) + 2 * u * (u * e) := by linear_combination (q + u) * hq
    have h3 : q - u = (q - u) * e + u * e := by linear_combination hq
    linear_combination 13 / 8 * S0 * h2 + 57 / 64 * C0 * h3]
  refine (A3 ((abs_add_le _ _).trans (add_le_add a1 a2)) ((abs_neg _).le.trans (a3)) ((abs_neg _).le.trans (a4))).trans ?_
  norm_num

/-- **`(1 - e)·(H + k)` against `a·Ci(a)`**, in `U = 2^-64`: `l` is what is beside `H`, `k = l + H·e`. -/
theorem far_real {U q u e e' F f N n S s C c S0 C0 f0 g0 fq gq X Y P1 P2 e1 e2 H E ls lc cr l k : ℝ} (hU : U = 1 / 2 ^ 64)
    (q0 : 0 < q) (q1 : q ≤ 1 / 8) (u0 : 0 < u) (u1 : u ≤ 1 / 8) (hq : q - u = q * e)
    (he : |e| ≤ 1 / 2 ^ 53 * (1001 / 1000)) (he' : |e' - e| ≤ 1 / 2 ^ 100)
    (hF : |F + f - f0| ≤ U) (hN : |N + n + g0| ≤ U) (hf : |f| ≤ 1 / 2 ^ 14) (hn : |n| ≤ 1 / 2 ^ 14)
    (hS : |S + s - S0| ≤ 41 * U) (hC : |C + c - C0| ≤ 41 * U) (S1 : |S0| ≤ 1) (C1 : |C0| ≤ 1) (f1 : |f0| ≤ 129 / 128) (g1 : |g0| ≤ 5 / 32)
    (Lf : |fq - f0 + 13 / 8 * (q ^ 2 - u ^ 2)| ≤ 27 / 512 * |q - u| + 1 / 2 ^ 85)
    (Lg : |gq - g0 - 57 / 64 * (q - u)| ≤ 113 / 1024 * |q - u| + 1 / 2 ^ 85)
    (hX : |X - (S + s)| ≤ 1 / 2 ^ 53 * (1001 / 1000)) (hY : |Y - (C + c)| ≤ 1 / 2 ^ 53 * (1001 / 1000))
    (h1 : |e1 - (F * S - P1)| ≤ 1 / 2 ^ 100) (h2 : |e2 - (N * C - P2)| ≤ 1 / 2 ^ 100) (hE : H + E = P1 + P2)
    (hls : |ls - (F * s + f * X)| ≤ 4.5 * U) (hlc : |lc - (N * c + n * Y)| ≤ 1.2 * U)
    (hcr : |cr - u * e' * (13 / 4 * (u * X) + 57 / 64 * Y)| ≤ 1 / 2 ^ 90)
    (hl : |l - (E + e1 + e2 - cr + (ls + lc))| ≤ 5.6 * U) (hk : |k - (l + H * e')| ≤ 2.8 * U)
    (bH : |H| ≤ 2) (bk : |k| ≤ 1.4 / 1024) :
    |u * (H + k) - q * (fq * S0 - gq * C0)| ≤ q * (118 * U) := by
  have U0 : 0 < U := by rw [hU]; positivity
  have T1 : (1 : ℝ) / 2 ^ 100 ≤ U / 1000 := by rw [hU]; norm_num
  have T2 : (1 : ℝ) / 2 ^ 90 ≤ U / 1000 := by rw [hU]; norm_num
  have T3 : (1 : ℝ) / 2 ^ 85 ≤ U / 1000 := by rw [hU]; norm_num
  have T4 : (1 : ℝ) / 2 ^ 53 = 2048 * U := by rw [hU]; norm_num
  have he2 : |e| ≤ 1 / 2 ^ 52 := he.trans (by norm_num)
  have Xs : |X - S0| ≤ 1 / 2 ^ 50 := by
    have := abs_add_le (X - (S + s)) (S + s - S0); rw [sub_add_sub_cancel] at this
    rw [hU] at hS; norm_num at this hX hS ⊢; linarith only [this, hX, hS]
  have Ys : |Y - C0| ≤ 1 / 2 ^ 50 := by
    have := abs_add_le (Y - (C + c)) (C + c - C0); rw [sub_add_sub_cancel] at this
    rw [hU] at hC; norm_num at this hY hC ⊢; linarith only [this, hY, hC]
  have k1 := prods U0 (by rw [hU]; norm_num) hF hN hS hC S1 C1 f1 g1
  have k2 := corr q0 q1 u0 u1 hq he2 he' S1 C1 Xs Ys
  have dq : |q - u| ≤ 257 * U := by
    rw [hq]; refine (mb (show |q| ≤ 1 / 8 by rwa [abs_of_pos q0]) he).trans ?_; rw [T4]; linarith only [U0]
  have k3 := mb Lf S1
  have k4 := mb Lg C1
  have k5 := mb hf hX
  have k6 := mb hn hY
  rw [T4] at k5 k6 he
  -- what is beside `H + k`
  have key : |H + k - H * e' - (fq * S0 - gq * C0)| ≤ 114.5 * U := by
    rw [show H + k - H * e' - (fq * S0 - gq * C0) =
      ((k - (l + H * e')) + (l - (E + e1 + e2 - cr + (ls + lc))) + (e1 - (F * S - P1))) +
      ((e2 - (N * C - P2)) + (ls - (F * s + f * X)) + (lc - (N * c + n * Y))) +
      ((f * (X - (S + s)) + n * (Y - (C + c)) + -(cr - u * e' * (13 / 4 * (u * X) + 57 / 64 * Y))) +
      (((F + f) * (S + s) + (N + n) * (C + c) - (f0 * S0 - g0 * C0)) +
        (13 / 8 * (q ^ 2 - u ^ 2) * S0 + 57 / 64 * (q - u) * C0 - u * e' * (13 / 4 * (u * X) + 57 / 64 * Y)) +
        (-((fq - f0 + 13 / 8 * (q ^ 2 - u ^ 2)) * S0) + (gq - g0 - 57 / 64 * (q - u)) * C0))) by linear_combination hE]
    refine (A3 (A3 hk hl h1) (A3 h2 hls hlc) ((abs_add_le _ _).trans (add_le_add (A3 k5 k6 ((abs_neg _).le.trans (hcr)))
      (A3 k1 k2 ((abs_add_le _ _).trans (add_le_add ((abs_neg _).le.trans (k3)) k4)))))).trans ?_
    norm_num at dq T1 T2 T3 ⊢; linarith only [dq, T1, T2, T3, U0]
  have hu : u = q * (1 - e) := by linear_combination -hq
  rw [hu, show q * (1 - e) * (H + k) - q * (fq * S0 - gq * C0) =
    q * ((H + k - H * e' - (fq * S0 - gq * C0)) + H * (e' - e) + -(e * k)) by ring, abs_mul, abs_of_pos q0]
  refine mul_le_mul_of_nonneg_left ((A3 key (mb bH he') ((abs_neg _).le.trans (mb he bk))).trans ?_) q0.le
  norm_num at T1 ⊢; linarith only [T1, U0]

end Mathri.Special.Ci.F64
