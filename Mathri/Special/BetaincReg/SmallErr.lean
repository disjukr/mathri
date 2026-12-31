/-
The series of `Mathri.Special.BetaincReg.Small` with 25 terms, relatively to `1 - I_x(a, b)` (`small_near`): for `0 < a < 1`,
`x ≤ 1/2` and `x·(a+b+2) ≤ 3`, both with `1/1024` of slack, `1 - T·(1+g)` is within `2^-28·(1 - I)`.

With `m ≤ b < m+1`, `|c_26| ≤ Π_j |j-m|'/j`, and the bound is a rational number for each `m < 26` (`tabOK`); for `b ≥ 26`,
`|c_26|·x^26 ≤ (b·x)^26/26!`.
-/
module

public import Mathri.Special.BetaincReg.Small
import Mathri.Special.BetaincReg.Cmp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set

/-- `|c_n|` at most, for `m ≤ b < m + 1`. -/
def cq (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => cq m j * ((if j < m then (m - j : ℕ) else (j + 1 - m : ℕ)) / (j + 1 : ℕ))

/-- `x` at most, for `m ≤ b`. -/
def xq (m : ℕ) : ℚ := min (1025 / 2048) (3075 / 1024 / (m + 2))

private def tab (m : ℕ) : Bool := decide (cq m 26 * xq m ^ 26 * (401 / 100) * 2 ^ 28 ≤ 26 * (1 - xq m) ^ (2 * (m + 1)))

private theorem tabOK : ∀ m < 26, 1 ≤ m → tab m = true := by decide +kernel

section
variable {a b x : ℝ}

theorem cq_nonneg (m : ℕ) : ∀ n, 0 ≤ cq m n
  | 0 => by simp [cq]
  | n + 1 => by rw [cq]; exact mul_nonneg (cq_nonneg m n) (by positivity)

theorem cb_le {m : ℕ} (h1 : (m : ℝ) ≤ b) (h2 : b < m + 1) : ∀ n, |cb b n| ≤ (cq m n : ℝ)
  | 0 => by simp [cb, cq]
  | n + 1 => by
    have n0 : (0 : ℝ) < n + 1 := by positivity
    rw [cb, cq, abs_mul, Rat.cast_mul]
    refine mul_le_mul (cb_le h1 h2 n) ?_ (abs_nonneg _) (by exact_mod_cast cq_nonneg m n)
    rw [abs_div, abs_of_pos n0]
    push_cast
    refine div_le_div_of_nonneg_right ?_ n0.le
    split
    · rename_i h
      have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [Nat.cast_sub h.le, abs_le]; push_cast; constructor <;> linarith only [h', h1, h2]
    · rename_i h
      have h' : (m : ℝ) ≤ n := by exact_mod_cast not_lt.1 h
      rw [Nat.cast_sub (by omega), abs_le]; push_cast; constructor <;> linarith only [h', h1, h2]

theorem cb_big (hb : 26 ≤ b) : ∀ n ≤ 26, |cb b n| ≤ b ^ n / n.factorial
  | 0, _ => by simp [cb]
  | n + 1, h => by
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have hn : (n : ℝ) + 1 ≤ 26 := by exact_mod_cast h
    have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [cb, abs_mul, abs_div, abs_of_pos n0, abs_of_nonpos (by linarith only [hn, hb] : (n : ℝ) + 1 - b ≤ 0), Nat.factorial_succ, pow_succ]
    have := mul_le_mul (cb_big hb n (by omega)) (div_le_div_of_nonneg_right (by linarith only [n0] : -((n : ℝ) + 1 - b) ≤ b) n0.le)
      (div_nonneg (by linarith only [hn, hb]) n0.le) (by positivity)
    refine this.trans (le_of_eq ?_)
    push_cast; field_simp

/-- `|c_26|·x^26·(1-x)^(-2b)` for `b ≥ 1`. -/
private theorem big_le (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    |cb b 26| * x ^ 26 * (401 / 100) * 2 ^ 28 ≤ 26 * (1 - x) ^ (2 * b) := by
  have b0 : 0 < b := by linarith only [hb]
  have y0 : 0 < 1 - x := by linarith only [hx]
  rcases lt_or_ge b 26 with h | h
  · obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ b ∧ b < m + 1 := ⟨⌊b⌋₊, Nat.floor_le b0.le, Nat.lt_floor_add_one b⟩
    have hm : m < 26 := by exact_mod_cast m1.trans_lt h
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < m + 1 := hb.trans_lt m2
      have : (0 : ℝ) < m := by linarith only [this]
      exact_mod_cast this
    have t := of_decide_eq_true (tabOK m hm hm1)
    have t' := (Rat.cast_le (K := ℝ)).2 t
    push_cast at t'
    have xm : x ≤ (xq m : ℝ) := by
      unfold xq; push_cast
      refine le_min hx ?_
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by linarith only [m1, ha]) h0.le).trans hr
    have x1 : (xq m : ℝ) ≤ 1025 / 2048 := by unfold xq; push_cast; exact min_le_left _ _
    have c0 : (0 : ℝ) ≤ cq m 26 := by exact_mod_cast cq_nonneg m 26
    have k1 : |cb b 26| * x ^ 26 ≤ cq m 26 * (xq m : ℝ) ^ 26 :=
      mul_le_mul (cb_le m1 m2 26) (pow_le_pow_left₀ h0.le xm 26) (by positivity) c0
    have k2 : (1 - (xq m : ℝ)) ^ (2 * (m + 1)) ≤ (1 - x) ^ (2 * (m + 1)) :=
      pow_le_pow_left₀ (by linarith only [x1]) (by linarith only [xm]) _
    have k3 : (1 - x) ^ (2 * (m + 1)) ≤ (1 - x) ^ (2 * b) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) (by push_cast; linarith only [m2])
    linarith only [t', k1, k2, k3]
  · have bx : b * x ≤ 3075 / 1024 := by
      have : 0 ≤ x * (a + 2) := by positivity
      linarith only [hr, this]
    have x2 : x ≤ 11 / 100 := by
      have := mul_le_mul_of_nonneg_right h h0.le
      have : 0 ≤ x * a := by positivity
      linarith only [hr, mul_le_mul_of_nonneg_left h h0.le, this]
    have k1 : |cb b 26| * x ^ 26 ≤ (3075 / 1024) ^ 26 / (Nat.factorial 26 : ℕ) := by
      refine (mul_le_mul_of_nonneg_right (cb_big h 26 le_rfl) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) bx 26) (by positivity)
    have k2 : (1 / 3 : ℝ) ^ 7 ≤ (1 - x) ^ (2 * b) := by
      have l1 : -(x / (1 - x)) ≤ Real.log (1 - x) := by
        have := Real.one_sub_inv_le_log_of_pos y0
        have e : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
        linarith only [this, e]
      have l2 : 2 * b * (x / (1 - x)) ≤ 7 := by
        rw [← mul_div_assoc, div_le_iff₀ y0]; linarith only [bx, x2]
      have l3 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 2 * b)
      have l4 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
      calc (1 / 3 : ℝ) ^ 7 ≤ Real.exp (-1) ^ 7 := pow_le_pow_left₀ (by norm_num) l4 7
        _ = Real.exp (-7) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (Real.log (1 - x) * (2 * b)) := Real.exp_le_exp.2 (by linarith only [l2, l3])
        _ = _ := by rw [Real.rpow_def_of_pos y0]
    have k3 : (3075 / 1024 : ℝ) ^ 26 / (Nat.factorial 26 : ℕ) * (401 / 100) * 2 ^ 28 ≤ 26 * (1 / 3) ^ 7 := by
      rw [show Nat.factorial 26 = 403291461126605635584000000 by decide +kernel]; norm_num
    linarith only [k1, k2, k3]

theorem cb_one (hb : 0 < b) (hb1 : b ≤ 1) : ∀ n, |cb b n| ≤ 1
  | 0 => by simp [cb]
  | n + 1 => by
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have nn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [cb, abs_mul, abs_div, abs_of_pos n0, abs_of_nonneg (by linarith only [nn, hb1] : 0 ≤ (n : ℝ) + 1 - b)]
    exact (mul_le_mul (cb_one hb hb1 n) (by rw [div_le_one n0]; linarith only [hb] : ((n : ℝ) + 1 - b) / (n + 1) ≤ 1)
      (div_nonneg (by linarith only [nn, hb1]) n0.le) one_pos.le).trans_eq (mul_one 1)

/-- **The small form.** -/
theorem small_near (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048)
    (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    |(1 - betainc a b x) - (1 - tT a b x * (a * ib a b x 26))| ≤ 1 / 2 ^ 28 * (1 - betainc a b x) := by
  have h1 : x < 1 := by linarith only [hx]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have T0 : 0 < tT a b x := div_pos (Real.rpow_pos_of_pos h0 a) (mul_pos ha (ProbabilityTheory.beta_pos ha hb))
  have w0 : 0 < b * x + (1 - a) * (1 - x) := by
    have : 0 < 1 - a := by linarith only [ha1]
    positivity
  have w1 : b * x + (1 - a) * (1 - x) ≤ 401 / 100 := by
    have p1 : 0 ≤ x * a := by positivity
    have p2 : 0 ≤ a * (1 - x) := by positivity
    linarith only [hr, p1, p2, h0]
  have lo := co_low1 ha ha1.le hb h0 h1
  rw [dn_tT ha hb] at lo
  have p0 : 0 < (1 - x) ^ b := Real.rpow_pos_of_pos y0 b
  have pn : (1 - x) ^ (-b) = ((1 - x) ^ b)⁻¹ := Real.rpow_neg y0.le b
  -- it is enough to bound the truncation by the lower bound of `1 - I`
  have fin : ∀ M W : ℝ, b * x + (1 - a) * (1 - x) ≤ W → (∀ t ∈ Ioo 0 x, (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ M) → 0 ≤ M →
      |cb b 26| * x ^ 26 * M * W * 2 ^ 28 ≤ 26 * (1 - x) ^ b →
      |(1 - betainc a b x) - (1 - tT a b x * (a * ib a b x 26))| ≤ 1 / 2 ^ 28 * (1 - betainc a b x) := by
    intro M W w1 hM M0 hh
    have s := ser_near ha hb h0 h1 (n := 26) (by norm_num) hM
    rw [show (1 - betainc a b x) - (1 - tT a b x * (a * ib a b x 26)) = -(betainc a b x - tT a b x * (a * ib a b x 26)) by ring, abs_neg]
    refine s.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo (by norm_num)))
    have c0 : 0 ≤ |cb b 26| * x ^ 26 * M := by positivity
    rw [show 1 / 2 ^ 28 * (a * tT a b x * (1 - x) ^ b / (b * x + (1 - a) * (1 - x))) =
      tT a b x * (a * ((1 - x) ^ b / (2 ^ 28 * (b * x + (1 - a) * (1 - x))))) by field_simp]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha.le) T0.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 := mul_le_mul_of_nonneg_left w1 c0
    have k2 : 0 ≤ (1 - x) ^ b * a := by positivity
    push_cast
    linarith only [hh, k1, k2]
  rcases le_or_gt 1 b with b1 | b1
  · refine fin ((1 - x) ^ (-b)) (401 / 100) w1 (fun t ht => ?_) (Real.rpow_nonneg y0.le _) ?_
    · have t1 : 0 ≤ 1 - t := by linarith only [ht.2, h1]
      exact mul_le_of_le_one_left (Real.rpow_nonneg y0.le _) (Real.rpow_le_one t1 (by linarith only [ht.1]) (by linarith only [b1]))
    · have k := big_le ha b1 h0 hx hr
      rw [mul_comm 2 b, Real.rpow_mul y0.le, Real.rpow_two] at k
      rw [pn]
      refine le_of_mul_le_mul_right ?_ p0
      calc _ = |cb b 26| * x ^ 26 * (401 / 100) * 2 ^ 28 := by field_simp
        _ ≤ _ := k
        _ = _ := by ring
  · refine fin (2048 / 1023) 1 ?_ (fun t ht => ?_) (by norm_num) ?_
    · have p1 : 0 ≤ (1 - b) * x := mul_nonneg (by linarith only [b1]) h0.le
      have p2 : 0 ≤ a * (1 - x) := by positivity
      linarith only [p1, p2]
    · have t1 : 1 - x ≤ 1 - t := by linarith only [ht.2]
      calc (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ (1 - x) ^ (b - 1) * (1 - x) ^ (-b) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos y0 t1 (by linarith only [b1])) (Real.rpow_nonneg y0.le _)
        _ = (1 - x)⁻¹ := by rw [← Real.rpow_add y0, ← Real.rpow_neg_one]; congr 1; ring
        _ ≤ 2048 / 1023 := by rw [inv_le_comm₀ y0 (by norm_num)]; norm_num; linarith only [hx]
    · have k1 : 1 - x ≤ (1 - x) ^ b := by
        have := Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) b1.le
        rwa [Real.rpow_one] at this
      have k2 : |cb b 26| * x ^ 26 ≤ 1 * (1025 / 2048) ^ 26 :=
        mul_le_mul (cb_one hb b1.le 26) (pow_le_pow_left₀ h0.le hx 26) (by positivity) one_pos.le
      have k3 : (1 : ℝ) * (1025 / 2048) ^ 26 * (2048 / 1023) * 1 * 2 ^ 28 ≤ 26 * (1023 / 2048) := by norm_num
      linarith only [k1, k2, k3, hx]
end

end Mathri.Special.BetaincReg
