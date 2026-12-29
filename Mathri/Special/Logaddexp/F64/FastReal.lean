/-
Real estimates of the fast path of the binary64 `logaddexp`: the two forms of `G = log(1 + E)` (`far_real`,
`near_real`), the sum `M + G` (`sum_real`), and what a small sum says about the inputs (`cancel_real`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathri.Log1p.Real
import Mathri.Real.Log2
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

/-- `E/(1 + E) ≤ log(1 + E) ≤ E`, and `E/2` below for `E ≤ 1`. -/
theorem G_bounds {E : ℝ} (h0 : 0 < E) (h1 : E ≤ 1) :
    E ≤ Real.log (1 + E) * (1 + E) ∧ Real.log (1 + E) ≤ E ∧ E / 2 ≤ Real.log (1 + E) := by
  have a := Real.one_sub_inv_le_log_of_pos (by linarith only [h0] : 0 < 1 + E)
  have b := Real.log_le_sub_one_of_pos (by linarith only [h0] : 0 < 1 + E)
  have e : 1 - (1 + E)⁻¹ = E / (1 + E) := by
    have : 1 + E ≠ 0 := by linarith only [h0]
    field_simp; ring
  rw [e, div_le_iff₀ (by linarith only [h0])] at a
  refine ⟨a, by linarith only [b], ?_⟩
  have : 0 ≤ Real.log (1 + E) := Real.log_nonneg (by linarith only [h0])
  have := mul_le_mul_of_nonneg_left (show 1 + E ≤ 2 by linarith only [h1]) this
  linarith only [this, a]

/-- **`e^d ≤ 2^-34`**: `Eh + (El - Eh²/2)`. -/
theorem far_real {E Eh El q1 q g h : ℝ} (h0 : 0 < E) (h1 : E ≤ 1 / 2 ^ 34) (hh1 : h ≤ E / 2 ^ 75)
    (e1 : |Eh + El - E| ≤ E / 2 ^ 61) (e2 : |El| ≤ E / 2 ^ 40) (e3 : |q1 - Eh / 2| ≤ |Eh / 2| / 2 ^ 53 + h)
    (e4 : |q - q1 * Eh| ≤ |q1 * Eh| / 2 ^ 53 + h) (e5 : |g - (El - q)| ≤ |El - q| / 2 ^ 53 + h) :
    |Eh + g - Real.log (1 + E)| ≤ Real.log (1 + E) * (5 / 4) / 2 ^ 60 ∧ |g| ≤ Real.log (1 + E) / 2 ^ 10 := by
  have hs := Mathri.Log1p.log1p_ser (x := E) (by rw [abs_of_pos h0]; exact h1.trans (by norm_num))
  rw [abs_of_pos h0] at hs
  obtain ⟨-, g2, g1⟩ := G_bounds h0 (h1.trans (by norm_num))
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have Eh1 : |Eh - E| ≤ E / 2 ^ 39 := by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, h0]
  have a3 := abs_le.1 Eh1
  have Eh0 : 0 < Eh := by linarith only [a3.1, h0]
  rw [abs_of_pos (by linarith only [Eh0] : 0 < Eh / 2)] at e3
  have b3 := abs_le.1 e3
  have q10 : |q1 - E / 2| ≤ E / 2 ^ 38 := by
    rw [abs_le]; constructor <;> linarith only [a3.1, a3.2, b3.1, b3.2, hh1, h0]
  have b4 := abs_le.1 q10
  -- `q1·Eh` against `E²/2`
  have p1 : |q1 * Eh - E ^ 2 / 2| ≤ E / 2 ^ 70 := by
    rw [show q1 * Eh - E ^ 2 / 2 = (q1 - E / 2) * Eh + E / 2 * (Eh - E) by ring]
    have k1 : |(q1 - E / 2) * Eh| ≤ E / 2 ^ 38 * (1 / 2 ^ 33) := by
      rw [abs_mul, abs_of_pos Eh0]
      exact mul_le_mul q10 (by linarith only [a3.2, h1, h0]) Eh0.le (by positivity)
    have k2 : |E / 2 * (Eh - E)| ≤ 1 / 2 ^ 34 * (E / 2 ^ 39) := by
      rw [abs_mul, abs_of_pos (by linarith only [h0] : 0 < E / 2)]
      exact mul_le_mul (by linarith only [h1, h0]) Eh1 (abs_nonneg _) (by positivity)
    have := abs_add_le ((q1 - E / 2) * Eh) (E / 2 * (Eh - E))
    linarith only [this, k1, k2, h0]
  have p2 : E ^ 2 ≤ E / 2 ^ 34 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le; linarith only [this]
  have p3 : 0 ≤ E ^ 3 ∧ E ^ 3 ≤ E / 2 ^ 68 := by
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_left p2 h0.le; linarith only [this, p2]
  have p4 : E ^ 4 ≤ E / 2 ^ 68 := by
    have := mul_le_mul_of_nonneg_left p3.2 h0.le; linarith only [this, p2, h0]
  have c1 := abs_le.1 p1
  have q3 : |q1 * Eh| ≤ E / 2 ^ 34 := by
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, p2, h0, sq_nonneg E]
  have c4 := abs_le.1 (e4.trans (by linarith only [q3] :
    |q1 * Eh| / 2 ^ 53 + h ≤ E / 2 ^ 34 / 2 ^ 53 + h))
  have q4 : |El - q| ≤ E / 2 ^ 33 := by
    rw [abs_le]; constructor <;>
      linarith only [c1.1, c1.2, c4.1, c4.2, a2.1, a2.2, p2, h0, sq_nonneg E, hh1]
  have c5 := abs_le.1 (e5.trans (by linarith only [q4] :
    |El - q| / 2 ^ 53 + h ≤ E / 2 ^ 33 / 2 ^ 53 + h))
  have d := abs_le.1 hs
  have d1 := abs_le.1 q4
  constructor
  · rw [abs_le]; constructor <;>
      linarith only [a1.1, a1.2, c1.1, c1.2, c4.1, c4.2, c5.1, c5.2, d.1, d.2, p2, p3.1, p3.2, p4, h0, hh1, g2, g1]
  · rw [abs_le]; constructor <;> linarith only [d1.1, d1.2, c5.1, c5.2, g1, h0, hh1]

/-- **`e^d > 2^-35`**: `log X + (T + El)/X`, `X + T = 1 + Eh`. -/
theorem near_real {E Eh El X T n q g r1 r2 h : ℝ} (h0 : 1 / 2 ^ 35 ≤ E) (h1 : E ≤ 1)
    (hh1 : h ≤ 1 / 2 ^ 120) (e1 : |Eh + El - E| ≤ E / 2 ^ 61) (e2 : |El| ≤ E / 2 ^ 40) (hX : X + T = 1 + Eh)
    (hT : |T| ≤ 1 / 2 ^ 51) (l1 : |r1 + r2 - Real.log X| ≤ |Real.log X| / 2 ^ 61)
    (l2 : |r2| ≤ |Real.log X| / 2 ^ 11) (e3 : |n - (T + El)| ≤ |T + El| / 2 ^ 53 + h)
    (e4 : |q - n / X| ≤ |n / X| / 2 ^ 53 + h) (e5 : |g - (r2 + q)| ≤ |r2 + q| / 2 ^ 53 + h) :
    |r1 + g - Real.log (1 + E)| ≤ Real.log (1 + E) * (5 / 4) / 2 ^ 60 ∧ |g| ≤ Real.log (1 + E) / 2 ^ 10 := by
  have E0 : 0 < E := lt_of_lt_of_le (by positivity) h0
  obtain ⟨g3, -, g1⟩ := G_bounds E0 h1
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 hT
  have X1 : (1 + E) * (1 - 1 / 2 ^ 38) ≤ X := by linarith only [a1.1, a2.2, a3.2, hX, h1, E0]
  have X0 : 1 ≤ X := by linarith only [a1.1, a2.2, a3.2, hX, h0]
  have Xp : 0 < X := by linarith only [X0]
  -- `1 + E = X·(1 + ρ)`
  set z := T + El with hz
  set δ := E - Eh - El with hδ
  have dδ : |δ| ≤ E / 2 ^ 61 := by rw [← abs_neg]; convert e1 using 2; rw [hδ]; ring
  have z1 : |z| ≤ E / 2 ^ 15 := by
    have a := abs_add_le T El
    linarith only [a, hT, e2, h0]
  set ρ := (z + δ) / X with hρ
  have small : ∀ y : ℝ, |y / X| ≤ |y| := fun y => by
    rw [abs_div, abs_of_pos Xp]; exact div_le_self (abs_nonneg _) X0
  have hG : Real.log (1 + E) = Real.log X + Real.log (1 + ρ) := by
    have r0 : |ρ| ≤ 1 / 2 := (small _).trans ((abs_add_le _ _).trans (by linarith only [z1, dδ, h1, E0]))
    rw [← Real.log_mul Xp.ne' (by have := (abs_le.1 r0).1; intro c; linarith only [this, c])]
    congr 1
    rw [hρ]; field_simp; linarith only [hX, hz, hδ]
  have hzT : |z + δ| ≤ 1 / 2 ^ 51 + E / 2 ^ 39 := by
    have a := abs_add_le z δ
    have b := abs_add_le T El
    linarith only [a, b, hT, e2, dδ, E0]
  have r1' : |ρ| ≤ 1 / 2 ^ 51 + E / 2 ^ 39 := (small _).trans hzT
  have r3 := Mathri.Log1p.log1p_lin (x := ρ) (r1'.trans (by linarith only [h1]))
  have r4 : 2 * ρ ^ 2 ≤ E * (9 / 8) / 2 ^ 66 := by
    rw [← sq_abs]
    have k := mul_le_mul r1' r1' (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul_of_nonneg_left h1 E0.le
    linarith only [k, k2, h0, E0]
  have r5 : |ρ| ≤ E / 2 ^ 15 := by linarith only [r1', h0]
  -- the error of `δ`
  have dX : |δ / X| ≤ Real.log (1 + E) * (1 + 1 / 2 ^ 37) / 2 ^ 61 := by
    rw [abs_div, abs_of_pos Xp, div_le_iff₀ Xp]
    refine dδ.trans ?_
    have G0 : 0 ≤ Real.log (1 + E) := by linarith only [g1, E0]
    have k := mul_le_mul_of_nonneg_left X1 G0
    have k' := mul_le_mul_of_nonneg_left (show 1 + E ≤ 2 by linarith only [h1]) G0
    have kp := mul_nonneg G0 (by linarith only [E0] : 0 ≤ 1 + E)
    linarith only [k, g3, kp, E0]
  have hlX : |Real.log X| ≤ Real.log (1 + E) * (1 + 1 / 2 ^ 13) := by
    have a := abs_sub_abs_le_abs_sub (Real.log (1 + ρ)) ρ
    have G0 : 0 ≤ Real.log (1 + E) := by linarith only [g1, E0]
    have b := abs_sub (Real.log (1 + E)) (Real.log (1 + ρ))
    rw [show Real.log (1 + E) - Real.log (1 + ρ) = Real.log X by rw [hG]; ring, abs_of_nonneg G0] at b
    linarith only [a, b, r3, r4, r5, g1, E0]
  have hzX : z / X = ρ - δ / X := by rw [hρ]; ring
  have n1 := (small (n - z)).trans e3
  rw [sub_div] at n1
  have n2 := abs_sub_abs_le_abs_sub (n / X) (z / X)
  have n3 := small z
  have n4 := abs_sub_abs_le_abs_sub q (n / X)
  have hq : |q| ≤ E / 2 ^ 14 := by linarith only [n1, n2, n3, n4, z1, e4, h0, hh1, E0]
  have n5 := abs_add_le r2 q
  have hG' : 0 ≤ Real.log (1 + E) := by linarith only [g1, E0]
  have key : r1 + g - Real.log (1 + E) = (r1 + r2 - Real.log X) + (g - (r2 + q)) + (q - n / X) +
      (n / X - z / X) - δ / X - (Real.log (1 + ρ) - ρ) := by rw [hG, hzX]; ring
  constructor
  · rw [key]
    have t1 := abs_sub ((r1 + r2 - Real.log X) + (g - (r2 + q)) + (q - n / X) + (n / X - z / X) - δ / X)
      (Real.log (1 + ρ) - ρ)
    have t2 := abs_sub ((r1 + r2 - Real.log X) + (g - (r2 + q)) + (q - n / X) + (n / X - z / X)) (δ / X)
    have t3 := abs_add_le ((r1 + r2 - Real.log X) + (g - (r2 + q)) + (q - n / X)) (n / X - z / X)
    have t4 := abs_add_le ((r1 + r2 - Real.log X) + (g - (r2 + q))) (q - n / X)
    have t5 := abs_add_le (r1 + r2 - Real.log X) (g - (r2 + q))
    linarith only [t1, t2, t3, t4, t5, l1, l2, hlX, e5, n5, hq, e4, n1, n2, n3, z1, dX, r3, r4, g1, h0, hh1, E0]
  · have t := abs_sub_abs_le_abs_sub g (r2 + q)
    linarith only [t, e5, n5, l2, hlX, hq, g1, h0, hh1, E0]

/-- **The sum.** `s1 + s2 = M + g1` exactly, `w` the rounded `s2 + g2`, `R` the rounded `s1 + w`, `c` the
rounded `2^-5·g1`: `s1 + w` against `L = M + G`, which is not much below `G` where `R` is not below `c`, and below
`G/31` otherwise. -/
theorem sum_real {M G g1 g2 s1 s2 w R c h : ℝ} (hG : 0 < G) (hh1 : h ≤ G / 2 ^ 70)
    (e1 : |g1 + g2 - G| ≤ G * (5 / 4) / 2 ^ 60) (e2 : |g2| ≤ G / 2 ^ 10) (hs : s1 + s2 = M + g1)
    (hs2 : |s2| ≤ |M + g1| / 2 ^ 53 + h) (hw : |w - (s2 + g2)| ≤ |s2 + g2| / 2 ^ 53 + h)
    (hR : |R - (s1 + w)| ≤ |s1 + w| / 2 ^ 53 + h) (hc : |c - g1 / 2 ^ 5| ≤ |g1 / 2 ^ 5| / 2 ^ 53 + h) :
    |s1 + w - (M + G)| ≤ |g1 + g2 - G| + |g2| / 2 ^ 53 + |M + G| / 2 ^ 100 + G / 2 ^ 68 ∧
      (¬ |R| < c → G ≤ 33 * |M + G|) ∧ (|R| < c → |M + G| ≤ G / 31) := by
  set L := M + G with hL
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have g0 : 0 < g1 := by linarith only [a1.1, a2.2, hG]
  have g3 : g1 ≤ G * (1 + 1 / 2 ^ 9) := by linarith only [a1.2, a2.1, hG]
  have g4 : G * (1 - 1 / 2 ^ 9) ≤ g1 := by linarith only [a1.1, a2.2, hG]
  have hMg : |M + g1| ≤ |L| + G / 2 ^ 9 := by
    have := abs_add_le L (g1 - G)
    rw [show L + (g1 - G) = M + g1 by rw [hL]; ring] at this
    have b : |g1 - G| ≤ G / 2 ^ 9 := by rw [abs_le]; constructor <;> linarith only [g3, g4]
    linarith only [this, b]
  have hsg : |s2 + g2| ≤ |L| / 2 ^ 53 + G / 2 ^ 60 + |g2| := by
    have := abs_add_le s2 g2; linarith only [this, hs2, hMg, hh1, hG]
  have hv' : |s1 + w - L| ≤ |g1 + g2 - G| + |g2| / 2 ^ 53 + |L| / 2 ^ 100 + G / 2 ^ 68 := by
    have := abs_add_le (w - (s2 + g2)) (g1 + g2 - G)
    rw [show w - (s2 + g2) + (g1 + g2 - G) = s1 + w - L by rw [hL]; linear_combination -hs] at this
    linarith only [this, hw, hsg, hh1, hG, abs_nonneg L]
  have hv : |s1 + w - L| ≤ G * (13 / 8) / 2 ^ 60 + |L| / 2 ^ 100 := by linarith only [hv', e1, e2, hG]
  have b1 := abs_sub_abs_le_abs_sub (s1 + w) L
  have b2 := abs_sub_abs_le_abs_sub L (s1 + w)
  rw [abs_sub_comm L] at b2
  have b3 := abs_sub_abs_le_abs_sub R (s1 + w)
  have b4 := abs_sub_abs_le_abs_sub (s1 + w) R
  rw [abs_sub_comm (s1 + w) R] at b4
  rw [abs_of_pos (by positivity : 0 < g1 / 2 ^ 5)] at hc
  have c1 := abs_le.1 hc
  refine ⟨hv', fun hlt => ?_, fun hlt => ?_⟩
  · have hlt := not_lt.1 hlt
    linarith only [hlt, c1.1, b3, hR, b1, hv, g4, hh1, hG, abs_nonneg L]
  · linarith only [hlt, c1.2, b4, hR, b2, hv, g3, hh1, hG, abs_nonneg L]

/-- `log(e^m + e^M) = M + log(1 + e^(m - M))`. -/
theorem value_eq (m M : ℝ) : Real.log (Real.exp m + Real.exp M) = M + Real.log (1 + Real.exp (m - M)) := by
  have p := Real.exp_pos (m - M)
  rw [show Real.exp m + Real.exp M = Real.exp M * (1 + Real.exp (m - M)) by
    rw [mul_add, ← Real.exp_add, mul_one, add_comm]; congr 2; ring, Real.log_mul (Real.exp_pos _).ne'
    (by linarith only [p]), Real.log_exp]

/-- **What a small sum says**: `a = -M`, `G = log(1 + e^(m + a))`. -/
theorem cancel_real {m a G : ℝ} (hd : m + a ≤ 0) (hG : G = Real.log (1 + Real.exp (m + a)))
    (hL : |G - a| ≤ G / 31) :
    0 < a ∧ G * (30 / 31) ≤ a ∧ a ≤ 3 / 4 ∧ a / 2 ≤ Real.exp m ∧ Real.exp m ≤ 2 * a ∧ m ≤ -(1 / 4) ∧
      |Real.exp m - (1 - Real.exp (-a))| ≤ 1 / 40 := by
  have p := Real.exp_pos (m + a)
  have p1 : Real.exp (m + a) ≤ 1 := Real.exp_le_one_iff.2 hd
  obtain ⟨-, -, g1⟩ := G_bounds p p1
  rw [← hG] at g1
  have g2 : G ≤ 6932 / 10000 := by
    have h := Real.log_le_log (by linarith only [p] : 0 < 1 + Real.exp (m + a)) (by linarith only [p1] : _ ≤ (2 : ℝ))
    have := Real.log_two_lt_d9
    rw [hG]; linarith only [h, this]
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have a0 : 0 < a := by linarith only [l1, l2, g1, p]
  have a1 : a ≤ 716 / 1000 := by linarith only [l1, g2]
  -- `S = e^L - 1`
  have hS : Real.exp m - (1 - Real.exp (-a)) = Real.exp (G - a) - 1 := by
    rw [sub_eq_add_neg G a, Real.exp_add, hG, Real.exp_log (by linarith only [p]), add_mul, ← Real.exp_add]
    ring_nf
  have hS1 : |Real.exp (G - a) - 1| ≤ a * (345 / 10000) := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := G - a) (hL.trans (by linarith only [g2]))
    have h1 := abs_sub_abs_le_abs_sub (Real.exp (G - a) - 1) (G - a)
    have h2 : (G - a) ^ 2 ≤ G / 31 * (1 / 44) := by
      rw [← sq_abs, sq]
      exact mul_le_mul hL (hL.trans (by linarith only [g2])) (abs_nonneg _) (by linarith only [g1, p])
    linarith only [h, h1, h2, hL, l1, l2, a0]
  have ea := Real.add_one_le_exp (-a)
  have eb : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
    have h := Real.quadratic_le_exp_of_nonneg a0.le
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith only [a0, a1])]
    refine le_trans ?_ h
    rw [inv_le_iff_one_le_mul₀ (by nlinarith only [a0, a1])]
    nlinarith only [a0, a1, sq_nonneg (a ^ 2)]
  obtain ⟨s1, s2⟩ := abs_le.1 hS1
  rw [← hS] at s1 s2
  have a2 : a ^ 2 ≤ a * (716 / 1000) := by
    have := mul_le_mul_of_nonneg_left a1 a0.le; linarith only [this]
  have em := Real.add_one_le_exp m
  refine ⟨a0, by linarith only [l1, l2], by linarith only [a1], by linarith only [s1, eb, a2, a0],
    by linarith only [s2, ea, a0], by linarith only [em, s2, ea, a1], ?_⟩
  rw [hS]; exact hS1.trans (by linarith only [a1])

end Mathri.Special.Logaddexp.F64
