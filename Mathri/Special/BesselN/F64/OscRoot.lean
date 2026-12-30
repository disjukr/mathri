/-
The rounding errors of the root of `geoO` (`Mathri.Special.BesselN.F64.OscFn`): `r = √(x² - n²)`, scaled for `x` above
`2^500`, as a pair within `2^-96` of it (`or_ok`).
-/
module

public import Mathri.Special.BesselN.F64.OscWide
public import Mathri.Special.BesselN.F64.RootErr
public import Mathri.Special.BesselN.F64.OscVal
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- **The root**, for `u - v` not tiny. -/
theorem or_ok (b : Bool) {u v : Binary64} (fu : Fin64 u) (fv : Fin64 v) (v0 : 0 < val v) (v1 : val v ≤ 2 ^ 40) (u1 : val u ≤ 2 ^ 500) (d0 : 1 / 2 ^ 50 ≤ val u - val v)
    {r : ℝ} (r0 : 0 < r) (hr : r ^ 2 = val u ^ 2 - val v ^ 2) :
    Pb (rootdD b (oSq b u v)) r (r * (1 + 1 / 2 ^ 47)) (r * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r / 2 ^ 96) := by
  have fv' := neg_fin fv
  have vv := val_neg fv
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 280 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 280 ∧ (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 280 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T3, T4⟩ := T
  have big : (2 : ℝ) ^ 500 * 2 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 40 ≤ 2 ^ 500 / 2 ^ 55 := by constructor <;> norm_num
  have dp : 0 < val u - val v := lt_of_lt_of_le (by positivity) d0
  have up : 0 < val u := by linarith only [dp, v0]
  have ap : 0 < val u + val v := by linarith only [up, v0]
  have a0 : 1 / 2 ^ 50 ≤ val u + val v := by linarith only [d0, v0]
  have e : (val u - val v) * (val u + val v) = r ^ 2 := by rw [hr]; ring
  have r2 : 1 / 2 ^ 100 ≤ r ^ 2 := by rw [← e]; exact le_trans (by norm_num) (mul_le_mul d0 a0 (by positivity) dp.le)
  have r3 : 1 / 2 ^ 50 ≤ r := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) r0.le (le_trans (by norm_num) r2)
  have r4 : r ≤ 2 ^ 500 := (le_of_pow_le_pow_left₀ (n := 2) (by norm_num) up.le (by rw [hr]; linarith only [sq_nonneg (val v)])).trans u1
  have rr : r ^ 2 ≤ 2 ^ 1000 := (pow_le_pow_left₀ r0.le r4 2).trans (by norm_num)
  have u9 : |val u| ≤ 2 ^ 900 := by rw [abs_of_pos up]; linarith only [u1, big.1]
  have v9 : |val v| ≤ 2 ^ 900 := by rw [abs_of_pos v0]; exact v1.trans (by norm_num)
  have hd := two_err fu fv' u9 (by rw [vv, abs_neg]; exact v9) (S := val u - val v) (by rw [vv, ← sub_eq_add_neg, abs_of_pos dp])
  have ha := two_err fu fv u9 v9 (S := val u + val v) (by rw [abs_of_pos ap])
  have vd := (t2s_spec fu fv' u9 (by rw [vv, abs_neg]; exact v9)).2.2.1
  have va := (t2s_spec fu fv u9 v9).2.2.1
  rw [vv, ← sub_eq_add_neg] at hd vd
  have g5 := onGrid_two_pow (k := 500) (by norm_num)
  have hd1 : val (t2s u (-v)).1 ≤ 2 ^ 500 := by
    rw [vd]; exact round_le_self g5 (le_trans (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 500)) (by linarith only [u1, v0, (by positivity : (0 : ℝ) < 2 ^ 500 / 2 ^ 55)])
  have ha1 : val (t2s u v).1 ≤ 2 ^ 500 := by
    rw [va]; exact round_le_self g5 (le_trans (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 500)) (by linarith only [u1, v1, big.2])
  have hd := hd.mono (H' := (val u - val v) * (1 + 1 / 2 ^ 52)) (L' := (val u - val v) * (1 / 2 ^ 53 + 1 / 2 ^ 100)) (e' := 0) (by linarith only [d0, T1])
    (by linarith only [d0, T1]) le_rfl
  have ha := ha.mono (H' := (val u + val v) * (1 + 1 / 2 ^ 52)) (L' := (val u + val v) * (1 / 2 ^ 53 + 1 / 2 ^ 100)) (e' := 0) (by linarith only [a0, T1])
    (by linarith only [a0, T1]) le_rfl
  have low : ∀ {p : Binary64 × Binary64} {A : ℝ}, 1 / 2 ^ 50 ≤ A → Pb p A (A * (1 + 1 / 2 ^ 52)) (A * (1 / 2 ^ 53 + 1 / 2 ^ 100)) 0 → 1 / 2 ^ 51 ≤ val p.1 := fun {p A} hA h => by
    have a := (abs_le.1 h.e).1
    have c := (abs_le.1 h.l).2
    have q : A * (1 / 2 ^ 53 + 1 / 2 ^ 100) ≤ A / 2 := by have : 0 < A := lt_of_lt_of_le (by positivity) hA
                                                          linarith only [this]
    linarith only [a, c, q, hA]
  have ld := low d0 hd
  have la := low a0 ha
  have dp1 : 0 < val (t2s u (-v)).1 := lt_of_lt_of_le (by positivity) ld
  have ap1 : 0 < val (t2s u v).1 := lt_of_lt_of_le (by positivity) la
  have t51 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 51 := by norm_num
  have cc : ∀ s t : ℝ, (val u - val v) * s * ((val u + val v) * t) = r ^ 2 * (s * t) := fun s t => by rw [← e]; ring
  have m := hd.mdd' b ha (.inr ⟨by rw [abs_of_pos dp1]; exact t51.trans ld, by rw [abs_of_pos ap1]; exact t51.trans la, by rw [abs_of_pos dp1]; exact hd1.trans (by norm_num),
      by rw [abs_of_pos ap1]; exact ha1.trans (by norm_num)⟩)
    (by rw [abs_of_pos (mul_pos dp1 ap1)]; exact (mul_le_mul hd1 ha1 ap1.le (by positivity)).trans (by norm_num))
    (by rw [cc]; linarith only [rr, r2]) (by rw [cc]; linarith only [rr, r2, (by norm_num : (2 : ℝ) ^ 1000 / 2 ^ 11 ≤ 2 ^ 990)]) (by rw [cc]; linarith only [rr, r2, (by norm_num : (2 : ℝ) ^ 1000 / 2 ^ 11 ≤ 2 ^ 990)])
  rw [e] at m
  rw [cc, cc, cc, cc] at m
  have m := m.mono (H' := r ^ 2 * (1 + 1 / 2 ^ 50)) (L' := r ^ 2 * (4 / 2 ^ 53)) (e' := r ^ 2 / 2 ^ 101) (by linarith only [r2, T1]) (by linarith only [r2, T4])
    (by rw [zero_mul, mul_zero, zero_add, zero_add]; linarith only [r2, T4])
  have R0 : 0 < r ^ 2 := by positivity
  set w := pmul b (t2s u (-v)) (t2s u v)
  have w1 : r ^ 2 * (4 / 2 ^ 53) ≤ |val w.1| := by
    have a := abs_sub_abs_le_abs_sub (r ^ 2) (val w.1)
    have c := abs_sub (val w.1 + val w.2 - r ^ 2) (val w.2)
    rw [show ∀ p q s : ℝ, p + q - s - q = -(s - p) from fun p q s => by ring, abs_neg] at c
    rw [abs_of_pos R0] at a
    linarith only [a, c, m.e, m.l, R0]
  obtain ⟨h, vh⟩ := m.nrmW (S := r ^ 2 * (1 + 1 / 2 ^ 100)) (m.l.trans w1) (m.h.trans (by linarith only [rr, (by norm_num : (2 : ℝ) ^ 1000 * 2 ≤ 2 ^ 1010)]))
    (by rw [abs_of_pos R0]; linarith only [R0])
  have s1 : val (nrmD w).1 ≤ 2 ^ 1000 := by
    rw [vh]
    refine round_le_self (onGrid_two_pow (k := 1000) le_rfl) (le_trans (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 1000)) ?_
    linarith only [(abs_le.1 m.e).2, rr]
  have h := h.mono (H' := r ^ 2 * (1 + 1 / 2 ^ 51)) (L' := r ^ 2 / 2 ^ 52) (e' := r ^ 2 / 2 ^ 101) (by linarith only [r2, T1]) (by linarith only [r2, T1]) le_rfl
  change Pb (oSq b u v) _ _ _ _ at h
  change val (oSq b u v).1 ≤ _ at s1
  set s := oSq b u v
  have vv : |val s.1 - r ^ 2| ≤ r ^ 2 / 2 ^ 51 := by
    have a := abs_sub (val s.1 + val s.2 - r ^ 2) (val s.2)
    rw [show ∀ u v w : ℝ, u + v - w - v = u - w from fun u v w => by ring] at a
    linarith only [a, h.e, h.l, R0]
  have q := abs_le.1 vv
  have l1 : r * (1 - 1 / 2 ^ 50) ≤ √(val s.1) := Real.le_sqrt_of_sq_le (by
    rw [mul_pow]; linarith only [q.1, R0, mul_le_mul_of_nonneg_left (by norm_num : (1 - 1 / 2 ^ 50 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 51) R0.le])
  have l2 : √(val s.1) ≤ min (r * (1 + 1 / 2 ^ 50)) (2 ^ 500) := le_min (Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow]; linarith only [q.2, R0, mul_le_mul_of_nonneg_left (by norm_num : (1 + 1 / 2 ^ 51 : ℝ) ≤ (1 + 1 / 2 ^ 50) ^ 2) R0.le]⟩)
    (Real.sqrt_le_iff.2 ⟨by positivity, s1.trans (by norm_num)⟩)
  have U : (1 : ℝ) / 2 ^ 200 ≤ r / 2 ^ 150 := by linarith only [r3, (by norm_num : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 50 / 2 ^ 150)]
  have k := (h.mono (L' := r / 2 ^ 51 * (r * (1 - 1 / 2 ^ 50))) (e' := r / 2 ^ 98 * (r * (1 - 1 / 2 ^ 50))) le_rfl (by linarith only [R0]) (by linarith only [R0])).rootdW b
    (th := 1 / 2 ^ 50) (by linarith only [q.1, R0]) l1 l2 (by linarith only [r3, (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 50 * (1 - 1 / 2 ^ 50))]) (min_le_right _ _)
    (by linarith only [r0]) (by norm_num) (by linarith only [R0])
  rw [Real.sqrt_sq r0.le] at k
  have c := min_le_left (r * (1 + 1 / 2 ^ 50)) ((2 : ℝ) ^ 500)
  exact k.mono (by linarith only [c, r0, U]) (by linarith only [c, r0, U]) (by linarith only [c, r0, U])

end Mathri.Special.BesselN.F64
