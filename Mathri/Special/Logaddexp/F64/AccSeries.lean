/-
`1 - e^(-x)` in fixed point `2^256`, for the accurate path of the binary64 `logaddexp`: Horner's scheme `laH` on
naturals for `(1 - e^(-x))/x = 1 - x/2! + x²/3! - …`, cut after 46 terms, on `0 ≤ x ≤ 3/4` (`laQ_spec`).

Every step truncates its coefficient and its product and takes `x` truncated: 3 units, so 12 in all as
`x ≤ 3/4`. The series cut is below `x^46/46!`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

set_option exponentiation.threshold 2000

/-- `⌊2^256/(k + 1)!⌋` for the `n` indices from `k` on. -/
def laC : ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, n + 1 => 2 ^ 256 / (k + 1).factorial :: laC (k + 1) n

/-- `c₀ - v·(c₁ - v·(…))` in fixed point `2^256`. -/
def laH (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c - v * laH v cs / 2 ^ 256

/-- `laH` on the exact coefficients, on real numbers. -/
noncomputable def rH (x : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, n + 1 => 1 / (k + 1).factorial - x * rH x (k + 1) n

private theorem inv_fact (k : ℕ) : (1 : ℝ) / (k + 2).factorial ≤ 1 / (k + 1).factorial :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))

private theorem rH_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4) : ∀ n k,
    0 ≤ rH x k n ∧ rH x k n ≤ 1 / (k + 1).factorial
  | 0, k => ⟨le_rfl, by unfold rH; positivity⟩
  | n + 1, k => by
    obtain ⟨a, b⟩ := rH_bounds h0 h1 n (k + 1)
    have c := inv_fact k
    have p := mul_nonneg h0 a
    have q := mul_le_of_le_one_left a (by linarith only [h1] : x ≤ 1)
    unfold rH
    constructor <;> linarith only [a, b, c, p, q]

/-- The partial sums of `e^(-x)`. -/
private theorem rH_sum (x : ℝ) : ∀ n k, ∑ m ∈ Finset.range (k + 1 + n), (-x) ^ m / m.factorial =
    ∑ m ∈ Finset.range (k + 1), (-x) ^ m / m.factorial + (-x) ^ (k + 1) * rH x k n
  | 0, k => by simp [rH]
  | n + 1, k => by
    rw [show k + 1 + (n + 1) = (k + 1) + 1 + n by ring, rH_sum x n (k + 1), Finset.sum_range_succ, rH]
    ring

private theorem laH_step {S c v h : ℕ} {x r t : ℝ} (hS : (0 : ℝ) < S) (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4)
    (hv : (v : ℝ) ≤ x * S) (hv' : x * S < v + 1) (hh : (h : ℝ) ≤ S)
    (hc : (c : ℝ) ≤ t * S) (hc' : t * S < c + 1) (he : |(h : ℝ) - r * S| ≤ 12) (hle : h ≤ c)
    (hq : ((v * h / S : ℕ) : ℝ) ≤ v * h / S) (hq' : (v * h / S : ℝ) < (v * h / S : ℕ) + 1) :
    |((c - v * h / S : ℕ) : ℝ) - (t - x * r) * S| ≤ 12 := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hvh : (v : ℝ) * h / S ≤ x * h := by
    rw [div_le_iff₀ hS]; have := mul_le_mul_of_nonneg_right hv hh0; linarith only [this]
  have hvh' : x * h - 1 ≤ (v : ℝ) * h / S := by
    rw [le_div_iff₀ hS]
    have := mul_le_mul_of_nonneg_right hv'.le hh0
    linarith only [this, hh]
  have hsub : v * h / S ≤ c := by
    refine le_trans ?_ hle
    have : ((v * h / S : ℕ) : ℝ) ≤ h := hq.trans (hvh.trans (mul_le_of_le_one_left hh0 (by linarith only [h1])))
    exact_mod_cast this
  rw [Nat.cast_sub hsub]
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have a1 := mul_le_mul_of_nonneg_left e1 h0
  have a2 := mul_le_mul_of_nonneg_left e2 h0
  rw [abs_le]
  constructor <;> linarith only [hc, hc', hq, hq', hvh, hvh', a1, a2, h1, h0]

theorem laH_le (v k n : ℕ) : laH v (laC k n) ≤ 2 ^ 256 / (k + 1).factorial := by
  cases n with
  | zero => simp [laC, laH]
  | succ n => simp only [laC, laH]; exact Nat.sub_le _ _

private theorem laH_err {x : ℝ} {v : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4) (hv : (v : ℝ) ≤ x * 2 ^ 256)
    (hv' : x * 2 ^ 256 < v + 1) : ∀ n k, |(laH v (laC k n) : ℝ) - rH x k n * 2 ^ 256| ≤ 12
  | 0, k => by simp [laC, laH, rH]
  | n + 1, k => by
    have ih := laH_err h0 h1 hv hv' n (k + 1)
    have hd := laH_le v (k + 1) n
    have hf : 0 < (k + 1).factorial := Nat.factorial_pos _
    have hle : laH v (laC (k + 1) n) ≤ 2 ^ 256 / (k + 1).factorial :=
      hd.trans (Nat.div_le_div_left (Nat.factorial_le (by omega)) hf)
    have hh : (laH v (laC (k + 1) n) : ℝ) ≤ (2 ^ 256 : ℕ) := by
      exact_mod_cast hle.trans (Nat.div_le_self _ _)
    have fl : ∀ a b : ℕ, 0 < b → ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℕ) + 1 := fun a b hb => by
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      refine ⟨Nat.cast_div_le, ?_⟩
      rw [div_lt_iff₀ hb']
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
    obtain ⟨c1, c2⟩ := fl (2 ^ 256) _ hf
    obtain ⟨q1, q2⟩ := fl (v * laH v (laC (k + 1) n)) (2 ^ 256) (by positivity)
    simp only [laC, laH, rH]
    generalize laH v (laC (k + 1) n) = h at *
    have hS : (2 : ℝ) ^ 256 = ((2 ^ 256 : ℕ) : ℝ) := by rw [Nat.cast_pow]; norm_cast
    rw [hS] at hv hv' ih ⊢
    have hS0 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by rw [← hS]; positivity
    generalize 2 ^ 256 = S at *
    push_cast at q1 q2
    exact laH_step hS0 h0 h1 hv hv' hh (by rw [one_div_mul_eq_div]; exact c1)
      (by rw [one_div_mul_eq_div]; exact c2) ih hle q1 q2

/-- `(1 - e^(-x))/x` in fixed point `2^256`, from `v = ⌊x·2^256⌋`. -/
def laQ (v : ℕ) : ℕ := laH v (laC 0 46)

theorem laQ_le (v : ℕ) : laQ v ≤ 2 ^ 256 := (laH_le v 0 46).trans (Nat.div_le_self _ _)

/-- **`1 - e^(-x)`**, within `2^-196·x`. -/
theorem laQ_spec {x : ℝ} {v : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4) (hv : (v : ℝ) ≤ x * 2 ^ 256)
    (hv' : x * 2 ^ 256 < v + 1) :
    |x * (laQ v / 2 ^ 256) - (1 - Real.exp (-x))| ≤ x / 2 ^ 196 := by
  have e := laH_err h0 h1 hv hv' 46 0
  have s := rH_sum x 46 0
  have t := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; linarith only [h1])
    (n := 47) (by norm_num)
  rw [show 47 = 0 + 1 + 46 by norm_num, s] at t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
    pow_one, abs_neg, abs_of_nonneg h0] at t
  have t2 : x ^ (1 + 46) * (((1 + 46 : ℕ).succ : ℝ) / ((1 + 46 : ℕ).factorial * (1 + 46 : ℕ))) ≤ x / 2 ^ 197 := by
    have p : x ^ 46 ≤ 1 := pow_le_one₀ h0 (by linarith only [h1])
    have q : (((1 + 46 : ℕ).succ : ℝ) / ((1 + 46 : ℕ).factorial * (1 + 46 : ℕ))) ≤ 1 / 2 ^ 197 := by
      norm_num [Nat.factorial]
    calc _ = x * (x ^ 46 * (((1 + 46 : ℕ).succ : ℝ) / ((1 + 46 : ℕ).factorial * (1 + 46 : ℕ)))) := by ring
      _ ≤ x * (1 * (1 / 2 ^ 197)) := by gcongr
      _ = x / 2 ^ 197 := by ring
  have t3 := t.trans t2
  unfold laQ
  generalize (laH v (laC 0 46) : ℝ) = q at *
  generalize rH x 0 46 = r at *
  have e' : |x * (q / 2 ^ 256) - x * r| ≤ x * (12 / 2 ^ 256) := by
    rw [show x * (q / 2 ^ 256) - x * r = x * ((q - r * 2 ^ 256) / 2 ^ 256) by field_simp, abs_mul,
      abs_of_nonneg h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
    gcongr
  have a := abs_add_le (x * (q / 2 ^ 256) - x * r) (Real.exp (-x) - (1 / 1 + -x * r))
  rw [show x * (q / 2 ^ 256) - x * r + (Real.exp (-x) - (1 / 1 + -x * r)) = x * (q / 2 ^ 256) - (1 - Real.exp (-x)) by
    ring] at a
  linarith only [a, e', t3, h0]

end Mathri.Special.Logaddexp.F64
