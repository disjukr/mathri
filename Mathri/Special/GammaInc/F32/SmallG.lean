/-
The sum `g = a·Σ_{k≥1} (-x)^k/(k!(a+k))` for `a ≤ 1`, `x ≤ 4`: its evaluation as one quotient (`gF_near`), and `P = x^a/Γ(a+1)·(1 + g)`
with the terms after the 25th left out (`P_series`).
-/
module

public import Mathri.Special.GammaInc.F32.Fn
public import Mathri.Special.GammaInc.LoopsErr
import Mathri.Special.GammaInc.Top

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 FloatLib.Floats FloatLib.Numerics Finset

/-- `Σ_{i=1}^{k} y^i/(i!(a+i))`. -/
noncomputable def gS (a y : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, y ^ (i + 1) / ((i + 1).factorial * (a + (i + 1 : ℕ)))

private theorem gS_step {a y n d : ℝ} (ha : 0 < a) (hd : 0 < d) (k : ℕ) :
    gS a y k + y ^ k / k.factorial * (y * (d + n * (a + (k + 1 : ℕ))) / (d * ((k + 1 : ℕ) * (a + (k + 1 : ℕ))))) =
      gS a y (k + 1) + y ^ (k + 1) / (k + 1).factorial * (n / d) := by
  have k0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have f0 : (0 : ℝ) < k.factorial := by positivity
  have s0 : 0 < a + (k + 1 : ℕ) := by linarith only [ha, k0]
  unfold gS
  rw [sum_range_succ, Nat.factorial_succ, pow_succ]
  push_cast at *
  field_simp
  ring

private theorem p10 {j l : ℕ} (h : j ≤ l) : (2 : ℝ) ^ (10 * j) ≤ 2 ^ (10 * l) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem gG_near {A Y : Binary64} {x : ℝ} (hA : Fin64 A) (hY : Fin64 Y ∧ val Y = -x) (a0 : 0 < val A) (a1 : val A ≤ 1)
    (x0 : 1 / 2 ^ 150 ≤ x) (x4 : x ≤ 4) : ∀ (k n j : ℕ) {N D : Binary64} {nn nb d : ℝ}, k ≤ 25 → j + k ≤ 30 → n + 4 * k ≤ 1000 →
      Ab n N nn nb → Nr n D d → 1 ≤ d → d ≤ 2 ^ (10 * j) → 1 / 2 ^ 150 ≤ nb → nb ≤ 2 ^ (10 * j) →
      Ab (2 * (n + 4 * k) + 1) (gG A Y k N D) (gS (val A) (-x) k + (-x) ^ k / k.factorial * (nn / d))
        (gS (val A) x k + x ^ k / k.factorial * (nb / d))
  | 0, n, j, N, D, nn, nb, d, _, hj, hn, hN, hD, d1, d2, b1, b2 => by
    have dp : 0 < d := by linarith only [d1]
    have := hN.div hD dp (mid_of (n := 450) (by norm_num) (by
      rw [le_div_iff₀ dp]
      refine le_trans ?_ b1
      have := mul_le_mul_of_nonneg_left (d2.trans (p10 (by omega : j ≤ 30))) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 450)
      refine this.trans (by norm_num)) ((div_le_self (by have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
                                                         linarith only [this, b1]) d1).trans
        (b2.trans ((p10 (by omega : j ≤ 30)).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))))) (by omega)
    simp only [gS, range_zero, sum_empty, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, gG]
    exact this.mono (by omega) le_rfl
  | k + 1, n, j, N, D, nn, nb, d, hk, hj, hn, hN, hD, d1, d2, b1, b2 => by
    have dp : 0 < d := by linarith only [d1]
    have bp : 0 < nb := lt_of_lt_of_le (by positivity) b1
    have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
    have k1 : ((k + 1 : ℕ) : ℝ) ≤ 25 := by exact_mod_cast hk
    have k0 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    set c : ℝ := ((k + 1 : ℕ) : ℝ) with hc
    have s1 : 1 ≤ val A + c := by linarith only [a0, k0]
    have s2 : val A + c ≤ 26 := by linarith only [a1, k1]
    have P1 : (2 : ℝ) ^ (10 * (j + 1)) = 1024 * 2 ^ (10 * j) := by rw [mul_add, pow_add]; norm_num; ring
    have P2 : (2 : ℝ) ^ (10 * (j + 1)) ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by omega)
    have P3 : (2 : ℝ) ^ 300 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have P4 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 450 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have P5 : (1 : ℝ) / 2 ^ 450 ≤ 1 / 2 ^ 150 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have C := cN_nr (n := k + 1) (by omega) 0
    have T : Nr 1 (A + cN (k + 1)) (val A + c) :=
      (Nr.exact hA a0.le 0).add C (mid_ge s1 (s2.trans (by norm_num))) (by norm_num)
    have n1 : nb ≤ nb * (val A + c) := le_mul_of_one_le_right bp.le s1
    have n2 : nb * (val A + c) ≤ 2 ^ (10 * j) * 26 := mul_le_mul b2 s2 (by linarith only [s1]) (by positivity)
    have M1 := hN.mul T ⟨by linarith only [b1, n1, P4, P5], by linarith only [n2, P1, P2, P3]⟩ (by omega)
    have M2 := (hD.mono (m := n + 1 + 1) (by omega) le_rfl).addK (K := 1) (e := d + nb * (val A + c)) M1
      (mid_ge (by linarith only [d1, n1, bp]) (by linarith only [d2, n2, P1, P2, P3]))
      ((abs_add_le _ _).trans (add_le_add hD.2.1 M1.2.1)) (by rw [Nat.cast_one, one_mul]) (by omega)
    have w1 : d ≤ d + nb * (val A + c) := by linarith only [n1, bp]
    have w2 : d + nb * (val A + c) ≤ 27 * 2 ^ (10 * j) := by linarith only [d2, n2]
    have hYb : Ab 0 Y (-x) x := by
      have := Ab.exact hY.1 (b := x) (by rw [hY.2, abs_neg, abs_of_pos xp]) 0
      rwa [hY.2] at this
    have x1 : 1 / 2 ^ 150 ≤ x * (d + nb * (val A + c)) := by
      have := mul_le_mul x0 (d1.trans w1) (by norm_num) xp.le; rwa [mul_one] at this
    have x2 : x * (d + nb * (val A + c)) ≤ 2 ^ (10 * (j + 1)) := by
      have := mul_le_mul x4 w2 (by linarith only [w1, dp]) (by norm_num)
      rw [P1]; linarith only [this, d1, d2]
    have M3 := hYb.mul M2 ⟨by linarith only [x1, P4, P5], by linarith only [x2, P2, P3]⟩ (by omega)
    have D1 := C.mul T (mid_ge (one_le_mul_of_one_le_of_one_le k0 s1)
      ((mul_le_mul k1 s2 (by linarith only [s1]) (by norm_num)).trans (by norm_num))) (by norm_num)
    have q1 : 1 ≤ d * (c * (val A + c)) := one_le_mul_of_one_le_of_one_le d1 (one_le_mul_of_one_le_of_one_le k0 s1)
    have q2 : d * (c * (val A + c)) ≤ 2 ^ (10 * (j + 1)) := by
      have := mul_le_mul d2 (mul_le_mul k1 s2 (by linarith only [s1]) (by norm_num)) (by positivity) (by positivity)
      rw [P1]; linarith only [this, d1, d2]
    have D2 := hD.mul D1 (mid_ge q1 (by linarith only [q2, P2, P3])) (by omega)
    have ih := gG_near hA hY a0 a1 x0 x4 k (n + 4) (j + 1) (by omega) (by omega) (by omega) (M3.mono (m := n + 4) (by omega) le_rfl)
      (D2.mono (m := n + 4) (by omega) le_rfl) q1 q2 x1 x2
    rw [hc, gS_step a0 dp k, gS_step a0 dp k] at ih
    rw [gG]
    exact ih.mono (by omega) le_rfl

private theorem gS_le {a x : ℝ} (a0 : 0 < a) (x0 : 0 ≤ x) (x4 : x ≤ 4) : gS a x 25 + x ^ 25 / (25).factorial * (1 / 1) ≤ 18 := by
  have h : gS a x 25 ≤ gS 0 4 25 := by
    refine sum_le_sum fun i _ => ?_
    have i0 : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    refine div_le_div₀ (by positivity) (pow_le_pow_left₀ x0 x4 _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [a0]) (by positivity)
  have h2 := pow_le_pow_left₀ x0 x4 25
  have h3 : gS 0 4 25 ≤ 1768 / 100 := by
    unfold gS; norm_num [sum_range_succ, Nat.factorial]
  norm_num [Nat.factorial] at h2 ⊢
  linarith only [h, h2, h3]

/-- `gF`. -/
theorem gF_near {A X : Binary64} (hA : Fin64 A) (hX : Fin64 X) (a0 : 1 / 2 ^ 150 ≤ val A) (a1 : val A ≤ 1)
    (x0 : 1 / 2 ^ 150 ≤ val X) (x4 : val X ≤ 4) :
    Ab 202 (gF A X) (val A * gS (val A) (-val X) 25) (val A * 18) := by
  have ap : 0 < val A := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨z1, z2⟩ := cN_spec (n := 0) (by norm_num)
  rw [Nat.cast_zero] at z2
  have hN : Ab 0 (cN 0) 0 1 := ⟨z1, by simp, by rw [z2]; simp⟩
  have hD : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have h := gG_near hA ⟨neg_fin hX, val_neg hX⟩ ap a1 x0 x4 25 0 0 le_rfl (by norm_num) (by norm_num) hN hD le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  rw [zero_div, mul_zero, add_zero] at h
  have h2 := h.mono le_rfl (gS_le ap xp.le x4)
  refine ((Ab.exact hA (b := val A) (by rw [abs_of_pos ap]) 0).mul h2 ⟨?_, ?_⟩ (by norm_num)).mono (by norm_num) le_rfl
  · have P4 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 150 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [a0, P4, ap]
  · exact le_trans (by linarith only [a1] : val A * 18 ≤ 18) (by norm_num)

/-- `P` by the sum. -/
theorem P_series {a x : ℝ} (a0 : 0 < a) (x0 : 0 < x) (x4 : x ≤ 4) :
    |igamma a x - x ^ a / Real.Gamma (a + 1) * (1 + a * gS a (-x) 25)| ≤ x ^ a / Real.Gamma (a + 1) * (a * (1 / 2 ^ 40)) := by
  have g0 := Real.Gamma_pos_of_pos a0
  have p0 := Real.rpow_pos_of_pos x0 a
  have h := hasSum_integral_rpow_mul_exp_neg a0 x0.le
  have h1 := (hasSum_nat_add_iff' 26).2 h
  have e1 : ∑ i ∈ range 26, x ^ a * ((-x) ^ i / ((i.factorial : ℝ) * (a + i))) = x ^ a * (1 / a + gS a (-x) 25) := by
    rw [← mul_sum, sum_range_succ', gS]; simp [add_comm]
  rw [e1] at h1
  have hb : ∀ i : ℕ, |x ^ a * ((-x) ^ (i + 26) / (((i + 26).factorial : ℝ) * (a + (i + 26 : ℕ))))| ≤ x ^ a * (4 ^ 26 / (26 * (26).factorial)) * (1 / 6) ^ i := by
    intro i
    have fi : ((26).factorial : ℝ) * 27 ^ i ≤ (i + 26).factorial := by
      have := Nat.factorial_mul_pow_le_factorial (m := 26) (n := i)
      rw [add_comm i 26]; exact_mod_cast this
    rw [abs_mul, abs_of_pos p0, abs_div, abs_pow, abs_neg, abs_of_pos x0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ p0.le
    have d1 : (26 * (26).factorial : ℝ) * 27 ^ i ≤ |((i + 26).factorial : ℝ) * (a + (i + 26 : ℕ))| := by
      rw [abs_of_pos (by positivity)]
      have : (26 : ℝ) ≤ a + (i + 26 : ℕ) := by push_cast; linarith only [a0, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have := mul_le_mul fi this (by norm_num) (by positivity)
      linarith only [this]
    refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ x0.le x4 _) (by positivity) d1).trans ?_
    rw [pow_add, mul_comm ((4 : ℝ) ^ i), mul_div_mul_comm, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) i) (by positivity)
  have hg : HasSum (fun i : ℕ => x ^ a * (4 ^ 26 / (26 * (26).factorial)) * (1 / 6 : ℝ) ^ i) (x ^ a * (4 ^ 26 / (26 * (26).factorial)) * (1 - 1 / 6)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h2 := tsum_of_norm_bounded hg (fun i => (Real.norm_eq_abs _).le.trans (hb i))
  rw [h1.tsum_eq, Real.norm_eq_abs] at h2
  have h3 : x ^ a * (4 ^ 26 / (26 * (26).factorial)) * (1 - 1 / 6)⁻¹ ≤ x ^ a * (1 / 2 ^ 40) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) p0.le
  have h4 := div_le_div_of_nonneg_right (h2.trans h3) g0.le
  have e2 : igamma a x - x ^ a / Real.Gamma (a + 1) * (1 + a * gS a (-x) 25) =
      ((∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t)) - x ^ a * (1 / a + gS a (-x) 25)) / Real.Gamma a := by
    rw [igamma, Real.Gamma_add_one a0.ne']; field_simp
  rw [e2, abs_div, abs_of_pos g0]
  refine h4.trans (le_of_eq ?_)
  rw [Real.Gamma_add_one a0.ne']; field_simp

end Mathri.Special.GammaInc.F32
