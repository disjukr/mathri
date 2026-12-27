/-
Two reals between the same two neighbours of the binary64 grid round alike in a directed mode: the tiny
arms of `acos` and `acospi` add to a constant something that stays in the gap of the value.
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.Mode
import Mathri.F64.TinyStep
import Mathri.F64.Special
import Mathri.F64.Err
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- **The value of a gap**: `y` is `w` rounded in the mode, and `v` and `w` lie strictly between
`k·2^e` and `(k+1)·2^e`, `2^52 ≤ k`; then `y` is `v` rounded. -/
theorem gap_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {y : Binary64}
    (fy : Fin64 y) {v w : ℝ} (vy : val y = Model.roundAt fmt w m) (k e : ℤ) (hk : 2 ^ 52 ≤ k)
    (v1 : (k : ℝ) * 2 ^ e < v) (v2 : v < ((k : ℝ) + 1) * 2 ^ e) (w1 : (k : ℝ) * 2 ^ e < w)
    (w2 : w < ((k : ℝ) + 1) * 2 ^ e) (lo : 1 / 4 ≤ v) (hi : v ≤ 2) :
    IsRound m v y ∧ |val y - v| ≤ ulp v := by
  have p := two_zpow_pos e
  have same : Model.roundAt fmt w m = Model.roundAt fmt v m := by
    refine roundAtM_gap hm fun g gg a b => ?_
    have g1 : (k : ℝ) * 2 ^ e < g := (lt_min w1 v1).trans_le a
    have g2 : g < ((k : ℝ) + 1) * 2 ^ e := b.trans_lt (max_lt w2 v2)
    have big : (2 : ℝ) ^ (e + 52) ≤ |g| := by
      have q : (2 : ℝ) ^ (e + 52) ≤ (k : ℝ) * 2 ^ e := by
        rw [zpow_add₀ (by norm_num), mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) p.le
      exact q.trans (g1.le.trans (le_abs_self _))
    obtain ⟨n, hn⟩ := exists_int_of_le gg (e + 52) big
    rw [show e + 52 - 52 = e by ring] at hn
    rw [hn] at g1 g2
    have a1 : k < n := by exact_mod_cast lt_of_mul_lt_mul_right g1 p.le
    have a2 : n < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right g2 p.le
    omega
  rw [same] at vy
  have nz : Model.roundAt fmt v m ≠ 0 := by
    intro z
    have err := roundAtM_err m v
    rw [z, zero_sub, abs_neg, abs_of_nonneg (le_trans (by norm_num) lo)] at err
    have u1 : 2 * u ≤ 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    have e2 : 2 * η ≤ 1 / 2 ^ 100 := by unfold η; norm_num
    have m1 := mul_le_mul u1 hi (le_trans (by norm_num) lo) (by positivity)
    have s : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 100 < 1 / 4 := by norm_num
    exact absurd (lo.trans (err.trans (add_le_add m1 e2))) (not_le.2 s)
  have big : |Model.roundAt fmt v m| ≤ maxR := by rw [← vy]; exact abs_val_le_max fy
  refine ⟨?_, ?_⟩
  · unfold IsRound
    rw [ite_eq_left big]
    exact ⟨fy, vy, fun h => absurd h nz⟩
  · rw [vy, Model.roundAt_eq_round]
    exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ v

end Mathri.Atan
