/-
`K₀`, `K₁`, `K₂` near 0 by their first `N` terms with rational coefficients, `s = x²`, `m = log x - gK`:

    K₀(x) = -m·Σ a0_k·s^k + Σ b0_k·s^k
    K₁(x) = 1/x + x·(m·Σ a1_k·s^k + Σ b1_k·s^k)
    K₂(x) = 2/x² + m·Σ a2_k·s^k + Σ b2_k·s^k

(`k0_ser`, `k1_ser`, `k2_ser`), and the sizes of `m` and `x·m`.
-/
module

public import Mathri.Special.BesselK.Small
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Finset Mathri.Real Mathri.Special.BesselI

def a0 (k : ℕ) : ℚ := icQ 0 k / 4 ^ k
def b0 (k : ℕ) : ℚ := hQ k * icQ 0 k / 4 ^ k
def a1 (k : ℕ) : ℚ := icQ 1 k / 4 ^ k / 2
def b1 (k : ℕ) : ℚ := icQ 0 (k + 1) / 4 ^ (k + 1) - hQ (k + 1) * icQ 1 k / 4 ^ k / 2
def a2 (k : ℕ) : ℚ := 2 * a1 k - a0 k
def b2 (k : ℕ) : ℚ := b0 k + 2 * b1 k

/-- `Σ_{k<N} f_k·s^k`. -/
noncomputable def sm (f : ℕ → ℚ) (N : ℕ) (s : ℝ) : ℝ := ∑ k ∈ range N, (f k : ℝ) * s ^ k

private theorem icQ_cast (n k : ℕ) : (icQ n k : ℝ) = ic n k := by rw [icQ, ic]; push_cast; rfl

private theorem sm_eq {f : ℕ → ℚ} {g : ℕ → ℝ} {c : ℝ} (h : ∀ k, (f k : ℝ) = c * (g k / 4 ^ k)) (N : ℕ) (s : ℝ) :
    sm f N s = c * ∑ k ∈ range N, g k * (s / 4) ^ k := by
  rw [sm, mul_sum]
  exact sum_congr rfl fun k _ => by rw [h, div_pow]; ring

private theorem s_a0 (N : ℕ) (s : ℝ) : sm a0 N s = ∑ k ∈ range N, ic 0 k * (s / 4) ^ k := by
  rw [sm_eq (g := ic 0) (c := 1) fun k => by rw [a0]; push_cast; rw [icQ_cast, one_mul], one_mul]
private theorem s_b0 (N : ℕ) (s : ℝ) : sm b0 N s = ∑ k ∈ range N, tc k * (s / 4) ^ k := by
  rw [sm_eq (g := tc) (c := 1) fun k => by rw [b0]; push_cast; rw [icQ_cast, hQ_cast, tc, ic, add_zero]; ring, one_mul]
private theorem s_a1 (N : ℕ) (s : ℝ) : sm a1 N s = 1 / 2 * ∑ k ∈ range N, ic 1 k * (s / 4) ^ k :=
  sm_eq (fun k => by rw [a1]; push_cast; rw [icQ_cast]; ring) N s
private theorem s_b1 (N : ℕ) (s : ℝ) : s * sm b1 N s = (∑ k ∈ range (N + 1), ic 0 k * (s / 4) ^ k - 1) -
    s / 2 * ∑ k ∈ range N, der tc k * (s / 4) ^ k := by
  rw [sum_range_succ', show ic 0 0 * (s / 4) ^ 0 = 1 by simp [ic], add_sub_cancel_right, sm, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by
    rw [b1]; push_cast; rw [icQ_cast, icQ_cast, hQ_cast, der_tc, ic, ic, div_pow, div_pow, pow_succ, pow_succ]; field_simp
private theorem s_a2 (N : ℕ) (s : ℝ) : sm a2 N s = 2 * sm a1 N s - sm a0 N s := by
  unfold sm; rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [a2]; push_cast; ring
private theorem s_b2 (N : ℕ) (s : ℝ) : sm b2 N s = sm b0 N s + 2 * sm b1 N s := by
  unfold sm; rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [b2]; push_cast; ring

private theorem ic_le (N : ℕ) : ic 1 N = ic 0 N / (N + 1) ∧ ic 0 (N + 1) ≤ ic 0 N / (N + 1) := by
  have f0 : (0 : ℝ) < N.factorial := by positivity
  have n0 : (0 : ℝ) < N + 1 := by positivity
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  unfold ic
  rw [add_zero, add_zero, Nat.factorial_succ]
  push_cast
  refine ⟨by field_simp, ?_⟩
  rw [div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have := mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ N.factorial * N.factorial * (N + 1))
  linarith only [this]

/-- What the tails are measured by. -/
noncomputable def tl (N : ℕ) (s : ℝ) : ℝ := ic 0 N * (s / 4) ^ N

private theorem tl_nonneg {s : ℝ} (hs : 0 ≤ s) (N : ℕ) : 0 ≤ tl N s := mul_nonneg (ic_pos 0 N).le (by positivity)

section
variable {x : ℝ} {N : ℕ}

/-- **`K₀`.** -/
theorem k0_ser (hx : 0 < x) (h0 : 0 < N) (hN : x ^ 2 / 2 ≤ N * N) :
    |kR 0 x - (-(Real.log x - gK) * sm a0 N (x ^ 2) + sm b0 N (x ^ 2))| ≤ (|Real.log x - gK| + N) * (2 * tl N (x ^ 2)) := by
  have s0 : 0 ≤ x ^ 2 / 4 := by positivity
  have e0 := E_ic_tail (N := N) s0 (by linarith only [hN]) 0
  have e2 := E_tc_tail s0 h0 (by linarith only [hN])
  rw [kR_zero_eq hx, s_a0, s_b0, show ∀ a b c d m g : ℝ, (g - m) * a + b - (-(m - g) * c + d) = -((m - g) * (a - c)) + (b - d) from
    fun a b c d m g => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  have := mul_le_mul_of_nonneg_left e0 (abs_nonneg (Real.log x - gK))
  unfold tl; linarith only [this, e2]

/-- **`K₁`.** -/
theorem k1_ser (hx : 0 < x) (hN : x ^ 2 / 2 ≤ N * N) :
    |kR 1 x - (1 / x + x * ((Real.log x - gK) * sm a1 N (x ^ 2) + sm b1 N (x ^ 2)))| ≤
      x * (((|Real.log x - gK| + 1) / (N + 1) + 1) * tl N (x ^ 2)) := by
  have s0 : 0 ≤ x ^ 2 / 4 := by positivity
  have hN' : 2 * (x ^ 2 / 4) ≤ N * N := by linarith only [hN]
  have e0 := E_ic_tail (N := N + 1) s0 (hN'.trans (by push_cast; nlinarith only [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])) 0
  have e1 := E_ic_tail (N := N) s0 hN' 1
  have e3 := E_der_tail s0 hN'
  obtain ⟨i1, i2⟩ := ic_le N
  have p0 : 0 ≤ (x ^ 2 / 4) ^ N := by positivity
  have j1 : ic 1 N * (x ^ 2 / 4) ^ N = ic 0 N * (x ^ 2 / 4) ^ N / (N + 1) := by rw [i1]; ring
  have j2 := mul_le_mul_of_nonneg_right i2 p0
  have k := kR_one_eq hx
  have sb := s_b1 N (x ^ 2)
  set m := Real.log x - gK
  set T := ic 0 N * (x ^ 2 / 4) ^ N with hT
  have xx : 0 < x * x := mul_pos hx hx
  have key : x * (kR 1 x - (1 / x + x * (m * sm a1 N (x ^ 2) + sm b1 N (x ^ 2)))) =
      (E (ic 0) (x ^ 2 / 4) - ∑ k ∈ range (N + 1), ic 0 k * (x ^ 2 / 4) ^ k) +
        x * x * (1 / 2 * (m * (E (ic 1) (x ^ 2 / 4) - ∑ k ∈ range N, ic 1 k * (x ^ 2 / 4) ^ k))) -
        x * x * (1 / 2 * (E (der tc) (x ^ 2 / 4) - ∑ k ∈ range N, der tc k * (x ^ 2 / 4) ^ k)) := by
    rw [mul_sub, k, mul_add, mul_one_div_cancel hx.ne', s_a1]
    rw [show x * (x * (m * (1 / 2 * ∑ k ∈ range N, ic 1 k * (x ^ 2 / 4) ^ k) + sm b1 N (x ^ 2))) =
      x * x * (m * (1 / 2 * ∑ k ∈ range N, ic 1 k * (x ^ 2 / 4) ^ k)) + x ^ 2 * sm b1 N (x ^ 2) by ring, sb]
    ring
  have m0 := abs_nonneg m
  have T0 : 0 ≤ T := mul_nonneg (ic_pos 0 N).le p0
  have r1 : |m * (E (ic 1) (x ^ 2 / 4) - ∑ k ∈ range N, ic 1 k * (x ^ 2 / 4) ^ k)| ≤ |m| * (2 * (T / (N + 1))) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (e1.trans (le_of_eq (by rw [j1]))) m0
  have r0 : ic 0 (N + 1) * (x ^ 2 / 4) ^ (N + 1) ≤ x * x * (T / (N + 1) / 4) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left j2 s0
    rw [show ic 0 N / (N + 1) * (x ^ 2 / 4) ^ N = T / (N + 1) by rw [hT]; ring] at this
    linarith only [this]
  refine le_of_mul_le_mul_left ?_ hx
  rw [← abs_of_pos hx, ← abs_mul, abs_of_pos hx, key]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul (x * x), abs_mul (x * x), abs_of_pos xx, abs_mul (1 / 2), abs_mul (1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have q1 := mul_le_mul_of_nonneg_left r1 xx.le
  have q2 := mul_le_mul_of_nonneg_left e3 xx.le
  have q3 := mul_nonneg xx.le (div_nonneg T0 (by positivity : (0 : ℝ) ≤ N + 1))
  show _ ≤ x * (x * (((|m| + 1) / (N + 1) + 1) * T))
  rw [show x * (x * (((|m| + 1) / (N + 1) + 1) * T)) = x * x * (|m| * (T / (N + 1))) + x * x * (T / (N + 1)) + x * x * T by ring]
  linarith only [e0, r0, q1, q2, q3]

/-- **`K₂`.** -/
theorem k2_ser (hx : 0 < x) (h0 : 0 < N) (hN : x ^ 2 / 2 ≤ N * N) :
    |kR 2 x - (2 / x ^ 2 + (Real.log x - gK) * sm a2 N (x ^ 2) + sm b2 N (x ^ 2))| ≤ (4 * |Real.log x - gK| + 2 * N + 4) * tl N (x ^ 2) := by
  have k0 := k0_ser hx h0 hN
  have s0 : 0 ≤ tl N (x ^ 2) := tl_nonneg (by positivity) N
  have hd : (|Real.log x - gK| + 1) / (N + 1) ≤ |Real.log x - gK| + 1 :=
    div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have k1' := (k1_ser hx hN).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (|Real.log x - gK| + 1) / (N + 1) + 1 ≤ |Real.log x - gK| + 2 by linarith only [hd]) s0) hx.le)
  have k1 := mul_le_mul_of_nonneg_left k1' (by positivity : 0 ≤ 2 / x)
  rw [← abs_of_pos (by positivity : 0 < 2 / x), ← abs_mul, abs_of_pos (by positivity : 0 < 2 / x),
    show 2 / x * (x * ((|Real.log x - gK| + 2) * tl N (x ^ 2))) = 2 * ((|Real.log x - gK| + 2) * tl N (x ^ 2)) by field_simp] at k1
  set m := Real.log x - gK
  rw [kR_two hx, s_a2, s_b2, show kR 0 x + 2 * kR 1 x / x - (2 / x ^ 2 + m * (2 * sm a1 N (x ^ 2) - sm a0 N (x ^ 2)) +
      (sm b0 N (x ^ 2) + 2 * sm b1 N (x ^ 2))) = (kR 0 x - (-m * sm a0 N (x ^ 2) + sm b0 N (x ^ 2))) +
      2 / x * (kR 1 x - (1 / x + x * (m * sm a1 N (x ^ 2) + sm b1 N (x ^ 2)))) by field_simp; ring]
  refine (abs_add_le _ _).trans ((add_le_add k0 k1).trans (le_of_eq ?_))
  ring

end

/-- The tails as numbers. -/
theorem tl_le {N : ℕ} {s r t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ r) (h : 1 / ((N.factorial : ℝ) * N.factorial) * (r / 4) ^ N ≤ t) :
    0 ≤ tl N s ∧ tl N s ≤ t := by
  refine ⟨tl_nonneg h0 N, le_trans ?_ h⟩
  unfold tl ic
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [h1]) N) (by positivity)

/-! ## The logarithm -/

private theorem log4 : 1386 / 1000 ≤ Real.log 4 ∧ Real.log 4 ≤ 13864 / 10000 := by
  have h := Mathri.Real.log2_gt; have h' := Mathri.Real.log2_lt
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
  constructor <;> linarith only [h, h']

/-- `m = log x - gK` for `x ≤ 1/4`. -/
theorem m_quarter {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1 / 4) (g0 : 1159 / 10000 ≤ gK) (g1 : gK ≤ 1160 / 10000) :
    Real.log x - gK ≤ -(1501 / 1000) ∧ x * -(Real.log x - gK) ≤ 376 / 1000 := by
  obtain ⟨l0, l1⟩ := log4
  have a := Real.log_le_log hx h1
  rw [one_div, Real.log_inv] at a
  refine ⟨by linarith only [a, l0, g0], ?_⟩
  have h4 : 0 < 4 * x := by linarith only [hx]
  have b := Real.one_sub_inv_le_log_of_pos h4
  rw [Real.log_mul (by norm_num) hx.ne'] at b
  have c := mul_le_mul_of_nonneg_left (show -(Real.log x - gK) ≤ 503 / 1000 + (4 * x)⁻¹ by linarith only [b, l1, g1]) hx.le
  refine c.trans ?_
  rw [mul_add, show x * (4 * x)⁻¹ = 1 / 4 by field_simp]; linarith only [h1]

/-- The same for `x ≤ 1`. -/
theorem m_one {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) (g0 : 1159 / 10000 ≤ gK) (g1 : gK ≤ 1160 / 10000) :
    Real.log x - gK ≤ -(1159 / 10000) ∧ x * -(Real.log x - gK) ≤ 1 - 884 / 1000 * x := by
  have a := Real.log_nonpos hx.le h1
  refine ⟨by linarith only [a, g0], ?_⟩
  have b := Real.one_sub_inv_le_log_of_pos hx
  have c := mul_le_mul_of_nonneg_left (show -(Real.log x - gK) ≤ x⁻¹ - 884 / 1000 by linarith only [b, g1]) hx.le
  rwa [mul_sub, mul_inv_cancel₀ hx.ne', mul_comm x (884 / 1000)] at c

end Mathri.Special.BesselK.F64
