/-
The high parts of a quotient and of a square root of pairs (`Mathri.Special.F64.DqDiv`), which are not normalised:
within `4.6·2^-53` and `1.8·2^-53` relatively.
-/
module

public import Mathri.Special.F64.DqDiv
public import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

theorem Prn.div_head (b : Bool) (hp : Prn k n p X) (hq : Prn j m q Y) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40) (hn : n ≤ 200) (hm : m ≤ 200)
    (hXY : X / Y ≤ 32) : |val (pDiv b p q).1 - X / Y| ≤ 46 / 10 / 2 ^ 53 * (X / Y) := by
  have X0 := hp.pos
  have Y0 := hq.pos
  obtain ⟨fo, vo⟩ := dq_one_ok
  have pw : ∀ i : ℕ, i ≤ 200 → (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ i := fun i hi => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hi)
  have Xl := (pw n hn).trans hp.lo
  have Yl := (pw m hm).trans hq.lo
  have i0 : 0 < 1 / Y := by positivity
  have i1 : 1 / Y ≤ 2 ^ 200 := by rw [div_le_iff₀ Y0]; linarith only [Yl, (by norm_num : (2 : ℝ) ^ 200 * (1 / 2 ^ 200) = 1)]
  have i2 : 1 / 32 ≤ 1 / Y := one_div_le_one_div_of_le Y0 hq.hi
  have Q0 : 0 < X / Y := by positivity
  have eq : X * (1 / Y) = X / Y := by ring
  have Q1 : 1 / 2 ^ 200 * (1 / 32) ≤ X / Y := by rw [← eq]; exact mul_le_mul Xl i2 (by norm_num) X0.le
  obtain ⟨fi, ei⟩ := divN (ex := 0) (X := 1) fo hq.fh (by rw [vo, sub_self, abs_zero]) le_rfl Y0 (hq.headT hj) (by positivity) (by norm_num) (Q := 1 / Y)
    (le_of_eq (abs_of_pos i0)) (by rw [zero_div, add_zero]; exact i1.trans (by norm_num))
  have ei : |val (d64 0x3ff0000000000000 / q.1) - 1 / Y| ≤ 226 / 100 / 2 ^ 53 * (1 / Y) := by
    rw [zero_div, zero_add] at ei; linarith only [ei, i2, i0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900)]
  obtain ⟨-, e⟩ := mulN hp.fh fi (hp.headT hk) ei (le_of_eq (abs_of_pos X0)) (le_of_eq (abs_of_pos i0))
    (by linarith only [eq, hXY, Q0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)])
  rw [eq] at e
  change |val (p.1 * (d64 0x3ff0000000000000 / q.1)) - _| ≤ _
  linarith only [e, eq, Q0, Q1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 200 * (1 / 32)))]

theorem Prn.sqrt_head (b : Bool) (hp : Prn k n p X) (hk : k ≤ 2 ^ 40) (hn : n ≤ 200) : |val (pSqrt b p).1 - √X| ≤ 18 / 10 / 2 ^ 53 * √X := by
  have h := (sqrtN hp.fh (hp.headT hk) (by positivity) (by norm_num)
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hn.trans (by norm_num)))).trans hp.lo)).2
  exact h.trans (by have := Real.sqrt_nonneg X; linarith only [this])

end Mathri.Special.F64
