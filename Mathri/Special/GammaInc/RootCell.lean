/-
The value of Temme's form at `a = ∞`: `(1 - g(λ))·(1 - w)/(2w)`, `w = (λ-1)/(λ+1) = (α + β·z)/N`, by a row `s` in `z` over `2^q`
(`root_cell`). With `H = 1 - (1-w)·w·A(w)`, `A = 1/3 + w²/5 + …` cut after `n` terms, the kernel compares

    ((1-w) - 2w·S₀)²·H   with   1 - w.
-/
module

public import Mathri.Special.GammaInc.Cheb
public import Mathri.Special.GammaInc.Centre

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real Cheb

/-- `2^q·N^(2n)` times `n` terms of `A` from `1/(2k+3)` on, their coefficients rounded down. -/
def aR (α β N : Int) (q : ℕ) : ℕ → ℕ → Row
  | _, 0 => []
  | k, n + 1 => radd [(2 ^ q / (2 * k + 3) : ℕ) * N ^ (2 * (n + 1))] (rprod [α, β] (rprod [α, β] (aR α β N q (k + 1) n)))

/-- `2^q·N^(2n+2)·H`. -/
def hR (α β N : Int) (q n : ℕ) : Row :=
  radd [2 ^ q * N ^ (2 * n + 2)] (rsc (-1) (rprod [N - α, -β] (rprod [α, β] (aR α β N q 0 n))))

/-- `2^q·N·((1-w) - 2w·S₀)`. -/
def qR (α β N : Int) (q : ℕ) (s : Row) : Row := radd (rsc (2 ^ q) [N - α, -β]) (rsc (-2) (rprod [α, β] s))

/-- `2^(3q)·N^(2n+4)·(((1-w) - 2w·S₀)²·H - (1-w))`. -/
def rR (α β N : Int) (q n : ℕ) (s : Row) : Row :=
  radd (rprod (qR α β N q s) (rprod (qR α β N q s) (hR α β N q n))) (rsc (-(2 ^ (3 * q) * N ^ (2 * n + 3))) [N - α, -β])

theorem rv_lin (α β : Int) (z : ℝ) : rv [α, β] z = α + β * z := by simp only [rv]; ring

/-- The terms of `A` as `aR` has them. -/
noncomputable def aS (w : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 => 1 / (2 * k + 3) + w ^ 2 * aS w (k + 1) n

theorem aS_eq (w : ℝ) : ∀ n k, aS w k n = ∑ j ∈ Finset.range n, 1 / (2 * ((k + j : ℕ) : ℝ) + 3) * (w ^ 2) ^ j
  | 0, k => by simp [aS]
  | n + 1, k => by
    rw [aS, aS_eq w n (k + 1), Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = k + (j + 1) by ring, pow_succ]; ring
    · simp

theorem aR_near {α β N : Int} {q : ℕ} {z w : ℝ} (hN : (N : ℝ) ≠ 0) (hw : w = (α + β * z) / N) (w1 : w ^ 2 ≤ 1) :
    ∀ n k, |rv (aR α β N q k n) z / (2 ^ q * N ^ (2 * n)) - aS w k n| ≤ n / 2 ^ q
  | 0, k => by simp [aR, aS, rv]
  | n + 1, k => by
    have ih := aR_near (q := q) hN hw w1 n (k + 1)
    have q0 : (0 : ℝ) < 2 ^ q := by positivity
    have c : |((2 ^ q / (2 * k + 3) : ℕ) : ℝ) / 2 ^ q - 1 / (2 * k + 3)| ≤ 1 / 2 ^ q := by
      have d0 : (0 : ℝ) < 2 * k + 3 := by positivity
      have l := Nat.div_mul_le_self (2 ^ q) (2 * k + 3)
      have u := Nat.lt_div_mul_add (a := 2 ^ q) (b := 2 * k + 3) (by omega)
      have l' : ((2 ^ q / (2 * k + 3) : ℕ) : ℝ) * (2 * k + 3) ≤ 2 ^ q := by exact_mod_cast l
      have u' : (2 ^ q : ℝ) < ((2 ^ q / (2 * k + 3) : ℕ) : ℝ) * (2 * k + 3) + (2 * k + 3) := by exact_mod_cast u
      generalize ((2 ^ q / (2 * k + 3) : ℕ) : ℝ) = m at *
      have e : m / 2 ^ q - 1 / (2 * k + 3) = (m * (2 * k + 3) - 2 ^ q) / (2 * k + 3) / 2 ^ q := by field_simp
      rw [e, abs_div, abs_of_pos q0]
      refine div_le_div_of_nonneg_right ?_ q0.le
      rw [abs_le, le_div_iff₀ d0, div_le_iff₀ d0]
      constructor <;> linarith only [l', u', d0]
    have hw' : (α + β * z : ℝ) = w * N := by rw [hw]; field_simp
    have e : rv (aR α β N q k (n + 1)) z / (2 ^ q * N ^ (2 * (n + 1))) - aS w k (n + 1) =
        (((2 ^ q / (2 * k + 3) : ℕ) : ℝ) / 2 ^ q - 1 / (2 * k + 3)) +
          w ^ 2 * (rv (aR α β N q (k + 1) n) z / (2 ^ q * N ^ (2 * n)) - aS w (k + 1) n) := by
      simp only [aR, rv_radd, rv_rprod, rv_lin, hw', aS]
      simp only [rv, mul_zero, add_zero]
      generalize 2 ^ q / (2 * k + 3) = m
      push_cast
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    have := mul_le_mul w1 ih (abs_nonneg _) zero_le_one
    push_cast
    rw [add_div]
    linarith only [this, c]

/-- **`S₀` on an interval of `w`.** -/
theorem root_cell {α β N : Int} {q n : ℕ} {s : Row} {l z r h0 p0 p1 d e : ℝ} (hN : 0 < N) (l0 : 0 < l) (h1 : l ≠ 1)
    (hz : |z| ≤ 2) (hw : cw l = (α + β * z) / N) (hr : |cw l| ≤ r) (r1 : r < 1)
    (he : 2 * (n / 2 ^ q + (r ^ 2) ^ n / (1 - r ^ 2)) ≤ e)
    (Kd : (rmag (rE (rR α β N q n s)) : ℝ) ≤ d * (2 ^ (3 * q) * N ^ (2 * n + 4)))
    (Kh : (h0 + e) * (2 ^ q * N ^ (2 * n + 2)) ≤ (rlow (rE (hR α β N q n)) : ℝ)) (hh0 : 0 < h0)
    (Kp : p0 * (2 ^ q * N) ≤ (rlow (rE (qR α β N q s)) : ℝ)) (hp0 : 0 < p0)
    (K1 : (rmag (rE (qR α β N q s)) : ℝ) ≤ p1 * (2 ^ q * N)) :
    |(1 - cw l) * gg l - (1 - cw l) + 2 * cw l * (rv s z / 2 ^ q)| ≤ (d + p1 ^ 2 * e) / (h0 * p0) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have q0 : (0 : ℝ) < 2 ^ q := by positivity
  obtain ⟨g1, g2⟩ := gg_centre l0 h1
  obtain ⟨-, -, w0, w1⟩ := phi_centre l0 h1
  set w := cw l
  have wa : |w| ≤ 1 := hr.trans r1.le
  have w2 : w ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) wa
  have A1 := aR_near (q := q) N0.ne' hw w2 n 0
  have A2 := atA_near n w0 hr r1
  have eA : pv (atT n) (w ^ 2) = aS w 0 n := by
    rw [aS_eq]; unfold atT; rw [pv_map_range]
    exact Finset.sum_congr rfl fun i _ => by push_cast; rw [zero_add]
  rw [eA] at A2
  have hw' : (α + β * z : ℝ) = w * N := by rw [hw]; field_simp
  set T := rv (aR α β N q 0 n) z / (2 ^ q * N ^ (2 * n)) with hT
  have eT : rv (aR α β N q 0 n) z = T * (2 ^ q * N ^ (2 * n)) := by rw [hT]; field_simp
  have eM : rv [N - α, -β] z = (1 - w) * N := by rw [rv_lin]; push_cast; linear_combination -hw'
  -- `H`
  set H' := 1 - (1 - w) * (w * T) with hH'
  have eH : rv (hR α β N q n) z = H' * (2 ^ q * N ^ (2 * n + 2)) := by
    simp only [hR, rv_radd, rv_rsc, rv_rprod, eM, eT, rv_lin, hw']
    simp only [rv, mul_zero, add_zero]
    push_cast
    rw [hH', pow_add]; ring
  have dH : |H' - cH w| ≤ e := by
    have : H' - cH w = (1 - w) * w * ((atA w - aS w 0 n) - (T - aS w 0 n)) := by rw [hH']; unfold cH; ring
    rw [this, abs_mul]
    have b1 : |(1 - w) * w| ≤ 2 := by
      rw [abs_mul]
      have k1 := abs_sub 1 w
      rw [abs_one] at k1
      have := mul_le_mul (by linarith only [k1, wa] : |1 - w| ≤ 2) wa (abs_nonneg _) (by norm_num)
      linarith only [this]
    have b2 := (abs_sub (atA w - aS w 0 n) (T - aS w 0 n)).trans (add_le_add A2 A1)
    refine (mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [he]
  have hH0 : h0 ≤ cH w := by
    have k := rlow_le hz (hR α β N q n)
    rw [eH] at k
    have k2 := le_of_mul_le_mul_right (Kh.trans k) (by positivity)
    linarith only [k2, (abs_le.1 dH).2]
  -- `(1-w) - 2w·S₀`
  set p := (1 - w) - 2 * w * (rv s z / 2 ^ q) with hp
  have eQ : rv (qR α β N q s) z = p * (2 ^ q * N) := by
    simp only [qR, rv_radd, rv_rsc, rv_rprod, eM, rv_lin, hw']
    push_cast
    rw [hp]; field_simp; ring
  have hpl : p0 ≤ p := by
    have k := rlow_le hz (qR α β N q s)
    rw [eQ] at k
    exact le_of_mul_le_mul_right (Kp.trans k) (by positivity)
  have hpu : |p| ≤ p1 := by
    have k := (abs_rv_le hz (qR α β N q s)).trans K1
    rw [eQ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q * N)] at k
    exact le_of_mul_le_mul_right k (by positivity)
  have R : |p ^ 2 * H' - (1 - w)| ≤ d := by
    have k := (abs_rv_le hz (rR α β N q n s)).trans Kd
    have : rv (rR α β N q n s) z = (p ^ 2 * H' - (1 - w)) * (2 ^ (3 * q) * N ^ (2 * n + 4)) := by
      simp only [rR, rv_radd, rv_rsc, rv_rprod, eQ, eH, eM]
      push_cast
      rw [show 3 * q = q + q + q by ring, show 2 * n + 4 = 2 * n + 2 + 2 by ring, show 2 * n + 3 = 2 * n + 2 + 1 by ring]
      simp only [pow_add]; ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (3 * q) * N ^ (2 * n + 4))] at k
    exact le_of_mul_le_mul_right k (by positivity)
  have e0 : 0 ≤ e := (abs_nonneg _).trans dH
  have D : |p ^ 2 * cH w - ((1 - w) * gg l) ^ 2 * cH w| ≤ d + p1 ^ 2 * e := by
    rw [g1, show p ^ 2 * cH w - (1 - w) = (p ^ 2 * H' - (1 - w)) - p ^ 2 * (H' - cH w) by ring]
    refine (abs_sub _ _).trans (add_le_add R ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hpu 2) dH (abs_nonneg _) (by positivity)
  have key := root_near (mul_nonneg w1.le (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) : 0 ≤ (1 - w) * gg l) hp0 hpl hh0 hH0 D
  rw [show (1 - w) * gg l - (1 - w) + 2 * w * (rv s z / 2 ^ q) = -(p - (1 - w) * gg l) by rw [hp]; ring, abs_neg]
  exact key

/-- What the kernel checks of `s` over `2^86`, `|w| ≤ 3/5`. -/
def okR (α β N : Int) (s : Row) : Bool :=
  decide (0 < N ∧ 0 < β ∧ 5 * (α + 2 * β) ≤ 3 * N ∧ 5 * (2 * β - α) ≤ 3 * N ∧
    rmag (rE (rR α β N 86 64 s)) * 2 ^ 74 ≤ 2 ^ 258 * N ^ 132 ∧ 730 * (2 ^ 86 * N ^ 130) ≤ 1000 * rlow (rE (hR α β N 86 64)) ∧
    66 * (2 ^ 86 * N) ≤ 100 * rlow (rE (qR α β N 86 s)) ∧ 100 * rmag (rE (qR α β N 86 s)) ≤ 121 * (2 ^ 86 * N))

set_option exponentiation.threshold 300 in
theorem root_ok {α β N : Int} {s : Row} (H : okR α β N s = true) {l z : ℝ} (l0 : 0 < l) (h1 : l ≠ 1) (hz : |z| ≤ 2)
    (hw : cw l = (α + β * z) / N) : |(1 - cw l) * gg l - (1 - cw l) + 2 * cw l * (rv s z / 2 ^ 86)| ≤ 1 / 2 ^ 70 := by
  obtain ⟨n0, b0, r1, r2, k1, k2, k3, k4⟩ := of_decide_eq_true H
  have N0 : (0 : ℝ) < N := by exact_mod_cast n0
  have B0 : (0 : ℝ) < β := by exact_mod_cast b0
  have r1' : (5 : ℝ) * (α + 2 * β) ≤ 3 * N := by exact_mod_cast r1
  have r2' : (5 : ℝ) * (2 * β - α) ≤ 3 * N := by exact_mod_cast r2
  have k1' : (rmag (rE (rR α β N 86 64 s)) : ℝ) * 2 ^ 74 ≤ 2 ^ 258 * N ^ 132 := by exact_mod_cast k1
  have k2' : (730 : ℝ) * (2 ^ 86 * N ^ 130) ≤ 1000 * (rlow (rE (hR α β N 86 64)) : ℝ) := by exact_mod_cast k2
  have k3' : (66 : ℝ) * (2 ^ 86 * N) ≤ 100 * (rlow (rE (qR α β N 86 s)) : ℝ) := by exact_mod_cast k3
  have k4' : (100 : ℝ) * (rmag (rE (qR α β N 86 s)) : ℝ) ≤ 121 * (2 ^ 86 * N) := by exact_mod_cast k4
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hr : |cw l| ≤ 3 / 5 := by
    have u := mul_le_mul_of_nonneg_left z2 B0.le
    have v := mul_le_mul_of_nonneg_left z1 B0.le
    rw [hw, abs_le, le_div_iff₀ N0, div_le_iff₀ N0]
    constructor <;> linarith only [u, v, r1', r2']
  refine (root_cell (n := 64) (r := 3 / 5) (h0 := 729 / 1000) (p0 := 66 / 100) (p1 := 121 / 100) (d := 1 / 2 ^ 74) (e := 1 / 2 ^ 78)
    n0 l0 h1 hz hw hr (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num) ?_).trans (by norm_num)
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact k1'
  · have P : (0 : ℝ) < 2 ^ 86 * N ^ 130 := by positivity
    have e : (729 / 1000 + 1 / 2 ^ 78 : ℝ) ≤ 730 / 1000 := by norm_num
    have := mul_le_mul_of_nonneg_right e P.le
    change (729 / 1000 + 1 / 2 ^ 78 : ℝ) * (2 ^ 86 * N ^ 130) ≤ _
    linarith only [this, k2']
  · linarith only [k3']
  · linarith only [k4']

end Mathri.Special.GammaInc
