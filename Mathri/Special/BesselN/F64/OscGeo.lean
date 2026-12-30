/-
The rounding errors of `geoO` (`Mathri.Special.BesselN.F64.OscFn`) up to `t`: the scaled arguments (`OIn.scale`), `r`, `u = 1/r`, `g = n²u³` (`OIn.r_ok`, `OIn.u_ok`,
`OIn.g_ok`), and `t = n/(x + r)` or `r/(x + n)` as a pair (`OIn.t_ok`), within `2^-94` of it. Above `2^200` the last three are too small to matter, and only that is said.
-/
module

public import Mathri.Special.BesselN.F64.OscRoot
public import Mathri.Special.BesselN.F64.ExpRel
import Mathri.F64.TwoSum
import Mathri.F64.Ovf
import Mathri.F64.FastSum
import Mathri.F64.EFT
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

/-- The arguments, `r = √(x² - n²)`. -/
structure OIn (n x : Binary64) (r : ℝ) : Prop where
  fn : Fin64 n
  fx : Fin64 x
  hn : ∃ N : ℕ, val n = N
  n2 : 2 ≤ val n
  n31 : val n ≤ 2 ^ 31
  x0 : 0 < val x
  r22 : 22 ≤ r
  hr : r ^ 2 = val x ^ 2 - val n ^ 2

variable {b n x} {r : ℝ}

/-! ## The arguments -/

theorem OIn.r0 (h : OIn n x r) : 0 < r := by linarith only [h.r22]
theorem OIn.rx (h : OIn n x r) : r < val x := lt_of_pow_lt_pow_left₀ 2 h.x0.le (by rw [h.hr]; have := h.n2; nlinarith only [this])
theorem OIn.nx (h : OIn n x r) : val n < val x := lt_of_pow_lt_pow_left₀ 2 h.x0.le (by have := h.hr; have := h.r0; nlinarith only [this, h.hr])
theorem OIn.prod (h : OIn n x r) : (val x - val n) * (val x + val n) = r ^ 2 := by rw [h.hr]; ring

private theorem w500 : Fin64 (word 0x5f30000000000000) ∧ val (word 0x5f30000000000000) = 2 ^ 500 := by
  have k := of_decodes (w := 0x5f30000000000000) (q := 2 ^ 500) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩
private theorem w540 : Fin64 (word 0x1e30000000000000) ∧ val (word 0x1e30000000000000) = 1 / 2 ^ 540 := by
  have k := of_decodes (w := 0x1e30000000000000) (q := 1 / 2 ^ 540) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩
theorem word_one' : Fin64 (word 0x3ff0000000000000) ∧ val (word 0x3ff0000000000000) = 1 := by
  have k := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩
theorem word_two' : Fin64 (word 0x4000000000000000) ∧ val (word 0x4000000000000000) = 2 := by
  have k := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩
theorem word_zero' : Fin64 (word 0) ∧ val (word 0) = 0 := by
  have k := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩

/-- `x > 2n`, as a double says it. -/
theorem OIn.far_iff (h : OIn n x r) : OFar n x ↔ 2 * val n < val x := by
  obtain ⟨f2, v2⟩ := word_two'
  have m : |val (word 0x4000000000000000) * val n| ≤ 2 ^ 1000 := by
    rw [v2, abs_of_pos (by linarith only [h.n2])]; linarith only [h.n31, (by norm_num : (2 : ℝ) ^ 32 ≤ 2 ^ 1000)]
  obtain ⟨f, v, -⟩ := op_mul f2 h.fn m
  rw [v2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val h.fn))] at v
  rw [OFar, lt_iff f h.fx, v]

/-- What the scale does. -/
structure OSc (n x : Binary64) (s : ℝ) : Prop where
  s0 : 0 < s
  fs : Fin64 (oSg x)
  vs : val (oSg x) = s
  fX : Fin64 (oXs x)
  vX : val (oXs x) = val x * s
  fN : Fin64 (oNs n x)
  vN : val (oNs n x) = val n * s
  c : s = 1 ∧ val x ≤ 2 ^ 500 ∨ s = 1 / 2 ^ 540 ∧ 2 ^ 500 < val x

theorem OIn.scale (h : OIn n x r) : ∃ s, OSc n x s := by
  obtain ⟨f5, v5⟩ := w500
  by_cases c : word 0x5f30000000000000 < x
  · obtain ⟨f4, v4⟩ := w540
    have e : oSg x = word 0x1e30000000000000 := ite_eq_left c
    rw [lt_iff f5 h.fx, v5] at c
    have xm : val x ≤ 2 ^ 1024 := by
      have a := abs_val_le_max h.fx
      rw [abs_of_pos h.x0, posMax_eq] at a
      exact a.trans (by norm_num)
    have gx : OnGrid (val x * (1 / 2 ^ 540)) := by
      obtain ⟨m, e, hv, hm, -⟩ := onGrid_val h.fx
      have e0 : (0 : ℝ) < 2 ^ e := by positivity
      have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
      have g : (2 : ℝ) ^ (447 : ℤ) < 2 ^ e := by
        by_contra k
        have := c.trans_le ((le_abs_self _).trans (by rw [hv, abs_mul, abs_of_pos e0]))
        have := this.trans_le (mul_le_mul hm'.le (not_lt.1 k) e0.le (by norm_num))
        norm_num at this
      have g := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 g
      refine ⟨m, e - 540, ?_, hm, by omega⟩
      rw [hv, zpow_sub₀ two_ne_zero, show (2 : ℝ) ^ (540 : ℤ) = 2 ^ 540 by norm_cast]; ring
    have gn : OnGrid (val n * (1 / 2 ^ 540)) := by
      obtain ⟨N, hN⟩ := h.hn
      have h31 := h.n31
      rw [hN] at h31
      have : N < 2 ^ 53 := lt_of_le_of_lt (by exact_mod_cast h31 : N ≤ 2 ^ 31) (by norm_num)
      have := onGrid_of_int (N : ℤ) (-540) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast this) (by norm_num)
      rw [hN]; refine (congrArg OnGrid ?_).mp this
      rw [show (2 : ℝ) ^ (-540 : ℤ) = 1 / 2 ^ 540 by norm_num]; norm_cast
    obtain ⟨fX, vX, -⟩ := op_mul h.fx f4 (by
      rw [v4, abs_of_pos (mul_pos h.x0 (by positivity))]
      exact (mul_le_mul_of_nonneg_right xm (by positivity)).trans (by norm_num))
    obtain ⟨fN, vN, -⟩ := op_mul h.fn f4 (by
      rw [v4, abs_of_pos (mul_pos (by linarith only [h.n2]) (by positivity))]
      exact (mul_le_mul_of_nonneg_right h.n31 (by positivity)).trans (by norm_num))
    rw [v4, roundAt_of_onGrid gx] at vX
    rw [v4, roundAt_of_onGrid gn] at vN
    exact ⟨_, by positivity, by rw [e]; exact f4, by rw [e]; exact v4, by rw [oXs, e]; exact fX, by rw [oXs, e]; exact vX, by rw [oNs, e]; exact fN, by rw [oNs, e]; exact vN,
      .inr ⟨rfl, c⟩⟩
  · obtain ⟨f1, v1⟩ := word_one'
    have e : oSg x = word 0x3ff0000000000000 := ite_eq_right c
    rw [lt_iff f5 h.fx, v5, not_lt] at c
    obtain ⟨fX, vX, -⟩ := op_mul h.fx f1 (by rw [v1, mul_one, abs_of_pos h.x0]; exact c.trans (by norm_num))
    obtain ⟨fN, vN, -⟩ := op_mul h.fn f1 (by rw [v1, mul_one, abs_of_pos (by linarith only [h.n2])]; exact h.n31.trans (by norm_num))
    rw [v1, mul_one, roundAt_of_onGrid (onGrid_val h.fx)] at vX
    rw [v1, mul_one, roundAt_of_onGrid (onGrid_val h.fn)] at vN
    exact ⟨1, one_pos, by rw [e]; exact f1, by rw [e]; exact v1, by rw [oXs, e]; exact fX, by rw [oXs, e, vX, mul_one], by rw [oNs, e]; exact fN, by rw [oNs, e, vN, mul_one],
      .inl ⟨rfl, c⟩⟩

variable {s : ℝ}

/-- The scaled `x`. -/
theorem OIn.xs_le (h : OIn n x r) (hs : OSc n x s) : val x * s ≤ 2 ^ 500 := by
  rcases hs.c with ⟨rfl, c⟩ | ⟨rfl, -⟩
  · rwa [mul_one]
  · have a := abs_val_le_max h.fx
    rw [abs_of_pos h.x0, posMax_eq] at a
    exact (mul_le_mul_of_nonneg_right (a.trans (by norm_num : _ ≤ (2 : ℝ) ^ 1024)) (by positivity)).trans (by norm_num)

theorem OSc.s1 (hs : OSc n x s) : s ≤ 1 := by rcases hs.c with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem OIn.dn (h : OIn n x r) : 1 / 2 ^ 26 ≤ val x - val n ∧ val x ≤ 2 ^ 33 ∨ val x / 2 ≤ val x - val n ∧ 2 ^ 33 < val x := by
  rcases le_or_gt (val x) (2 ^ 33) with c | c
  · refine .inl ⟨?_, c⟩
    have p := h.prod
    have a : 0 < val x + val n := by linarith only [h.x0, h.n2]
    refine le_of_mul_le_mul_right ?_ a
    rw [p]; nlinarith only [h.r22, h.n31, c]
  · exact .inr ⟨by linarith only [h.n31, c], c⟩

/-- `r` and its scaled value are not small. -/
theorem OIn.rs_ge (h : OIn n x r) (hs : OSc n x s) : 1 / 2 ^ 50 ≤ (val x - val n) * s ∧ 1 / 2 ^ 50 ≤ r * s ∧ r * s ≤ 2 ^ 500 := by
  have hs0 := hs.s0
  have a : 1 / 2 ^ 50 ≤ (val x - val n) * s := by
    rcases hs.c with ⟨rfl, -⟩ | ⟨rfl, c⟩
    · rw [mul_one]
      rcases h.dn with ⟨d, -⟩ | ⟨d, e⟩
      · exact le_trans (by norm_num) d
      · linarith only [d, e]
    · have : (2 : ℝ) ^ 499 ≤ val x - val n := by linarith only [c, h.n31, (by norm_num : (2 : ℝ) ^ 499 + 2 ^ 31 ≤ 2 ^ 500)]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right this (by positivity))
  refine ⟨a, a.trans (mul_le_mul_of_nonneg_right ?_ hs0.le), (mul_le_mul_of_nonneg_right h.rx.le hs0.le).trans (h.xs_le hs)⟩
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.r0.le ?_
  rw [← h.prod, sq]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.n2]) (by linarith only [h.nx])

/-- **`r`.** -/
theorem OIn.r_ok (h : OIn n x r) (hs : OSc n x s) (b : Bool) :
    Pb (oR b n x) (r * s) (r * s * (1 + 1 / 2 ^ 47)) (r * s * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r * s / 2 ^ 96) := by
  have k := h.rs_ge hs
  have s1 := hs.s1
  have n0 : 0 < val n := by linarith only [h.n2]
  exact or_ok b hs.fX hs.fN (by rw [hs.vN]; exact mul_pos n0 hs.s0) (by rw [hs.vN]; nlinarith only [h.n31, hs.s1, hs.s0, n0]) (by rw [hs.vX]; exact h.xs_le hs)
    (by rw [hs.vX, hs.vN, ← sub_mul]; exact k.1) (mul_pos h.r0 hs.s0) (by rw [hs.vX, hs.vN, mul_pow, h.hr]; ring)

/-- The head of a pair, as a double near the real. -/
theorem Pb.toRl {p : Binary64 × Binary64} {A H : ℝ} (h : Pb p A H (A * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (A / 2 ^ 90)) (A0 : 0 < A) : Rl p.1 A (1 + 1 / 2 ^ 30) := by
  refine ⟨h.fh, A0, ?_⟩
  have a := abs_sub (val p.1 + val p.2 - A) (val p.2)
  rw [show val p.1 + val p.2 - A - val p.2 = val p.1 - A by ring] at a
  linarith only [a, h.e, h.l, A0]

theorem OIn.r_hd (h : OIn n x r) (hs : OSc n x s) (b : Bool) : Rl (oR b n x).1 (r * s) (1 + 1 / 2 ^ 30) := by
  have p := mul_pos h.r0 hs.s0
  exact ((h.r_ok hs b).mono le_rfl le_rfl (by linarith only [p])).toRl p

theorem OIn.i_ok (h : OIn n x r) (hs : OSc n x s) (b : Bool) : Rl (oIr b n x) (1 / (r * s)) (201 / 100) := by
  obtain ⟨f1, v1⟩ := word_one'
  have o : Rl (word 0x3ff0000000000000) 1 0 := by have := Rl.exact f1 (by rw [v1]; norm_num); rwa [v1] at this
  have p := mul_pos h.r0 hs.s0
  obtain ⟨-, k1, k2⟩ := h.rs_ge hs
  refine o.div (h.r_hd hs b) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · rw [le_div_iff₀ p]
    exact le_trans (mul_le_mul_of_nonneg_left k2 (by positivity)) (by norm_num)
  · rw [div_le_iff₀ p]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 2 ^ 900))

theorem OIn.r_big (h : OIn n x r) (c : 2 ^ 200 < val x) : 2 ^ 199 ≤ r := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.r0.le ?_
  have a := pow_le_pow_left₀ (by positivity) c.le 2
  have e := pow_le_pow_left₀ (by linarith only [h.n2]) h.n31 2
  rw [h.hr]; norm_num at a e ⊢; linarith only [a, e]

/-- **`u`.** -/
theorem OIn.u_ok (h : OIn n x r) (b : Bool) : Fin64 (oU b n x) ∧ |val (oU b n x) - 1 / r| ≤ 201 / 100 / 2 ^ 53 * (1 / r) + 1 / 2 ^ 150 ∧ (val x ≤ 2 ^ 500 → Rl (oU b n x) (1 / r) (201 / 100)) := by
  obtain ⟨s, hs⟩ := h.scale
  have i := h.i_ok hs b
  have ip := i.pos (by norm_num)
  have ib := (i.bd (by norm_num)).2
  obtain ⟨-, k1, k2⟩ := h.rs_ge hs
  have i1 : 1 / (r * s) ≤ 2 ^ 50 := by rw [div_le_iff₀ (mul_pos h.r0 hs.s0)]; linarith only [k1]
  have m : |val (oSg x) * val (oIr b n x)| ≤ s * 2 ^ 51 := by
    rw [hs.vs, abs_of_pos (mul_pos hs.s0 ip)]; exact mul_le_mul_of_nonneg_left (by linarith only [ib, i1]) hs.s0.le
  obtain ⟨f, v, e⟩ := op_mul hs.fs i.f (m.trans (by nlinarith only [hs.s1]))
  have r1 : 0 < 1 / r := by have := h.r0; positivity
  rcases hs.c with ⟨rfl, -⟩ | ⟨rfl, c⟩
  · rw [hs.vs, one_mul, roundAt_of_onGrid (onGrid_val i.f)] at v
    rw [mul_one] at i
    have R : Rl (oU b n x) (1 / r) (201 / 100) := ⟨f, r1, by rw [oU, v]; exact i.e⟩
    exact ⟨f, R.e.trans (by linarith only [(by positivity : (0 : ℝ) < 1 / 2 ^ 150)]), fun _ => R⟩
  · refine ⟨f, ?_, fun c' => absurd c (not_lt.2 c')⟩
    have t := abs_add_le (val (oSg x * oIr b n x) - val (oSg x) * val (oIr b n x)) (val (oSg x) * val (oIr b n x))
    rw [sub_add_cancel] at t
    have r2 := h.r_big (lt_trans (by norm_num) c)
    have r3 : 1 / r ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) r2
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos r1]
    have : |val (oU b n x)| ≤ 1 / 2 ^ 400 := t.trans (by linarith only [e, m, (by norm_num : (1 : ℝ) / 2 ^ 540 * 2 ^ 51 * 2 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 400)])
    linarith only [this, r3, r1, (by norm_num : (1 : ℝ) / 2 ^ 400 + 1 / 2 ^ 199 ≤ 1 / 2 ^ 150)]

private theorem mul_size {a c : Binary64} {A C : ℝ} (fa : Fin64 a) (fc : Fin64 c) (ha : |val a| ≤ A) (hc : |val c| ≤ C) (h : A * C ≤ 2 ^ 900) :
    Fin64 (a * c) ∧ |val (a * c)| ≤ 2 * (A * C) + 1 / 2 ^ 1000 := by
  have k : |val a * val c| ≤ A * C := by rw [abs_mul]; exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  obtain ⟨f, -, e⟩ := op_mul fa fc (k.trans (h.trans (by norm_num)))
  have t := abs_add_le (val (a * c) - val a * val c) (val a * val c)
  rw [sub_add_cancel] at t
  exact ⟨f, by linarith only [t, e, k, (abs_nonneg _).trans k]⟩

/-- **`g`.** -/
theorem OIn.g_ok (h : OIn n x r) (b : Bool) : Fin64 (oG b n x) ∧ |val (oG b n x) - val n ^ 2 / r ^ 3| ≤ 1005 / 100 / 2 ^ 53 * (val n ^ 2 / r ^ 3) + 1 / 2 ^ 150 := by
  obtain ⟨s, hs⟩ := h.scale
  obtain ⟨fu, eu, ru⟩ := h.u_ok b
  have i := h.i_ok hs b
  have N0 : 0 < val n := by linarith only [h.n2]
  have R := h.r0
  have gp : 0 < val n ^ 2 / r ^ 3 := by positivity
  rcases le_or_gt (val x) (2 ^ 200) with c | c
  · obtain ⟨rfl, -⟩ : s = 1 ∧ val x ≤ 2 ^ 500 := hs.c.resolve_right fun k => absurd (k.2.trans_le c) (by norm_num)
    have r1 : r ≤ 2 ^ 200 := h.rx.le.trans c
    have ru := ru (c.trans (by norm_num))
    have vN := hs.vN
    rw [mul_one] at i vN
    have i0 : 1 / 2 ^ 200 ≤ 1 / r := one_div_le_one_div_of_le R r1
    have i1 : 1 / r ≤ 1 := by rw [div_le_iff₀ R]; linarith only [h.r22]
    have ip : 0 < 1 / r := by positivity
    have v0 : 1 / 2 ^ 200 ≤ val n * (1 / r) := by nlinarith only [h.n2, i0, ip]
    have v1 : val n * (1 / r) ≤ 2 ^ 31 := by nlinarith only [h.n31, i1, N0]
    have rn : Rl (oNs n x) (val n) 0 := by have := Rl.exact hs.fN (by rw [vN]; exact N0); rwa [vN] at this
    have v : Rl (oNs n x * oIr b n x) (val n * (1 / r)) (3015 / 1000) := rn.mul i (by norm_num) (by norm_num) (le_trans (by norm_num) v0) (v1.trans (by norm_num)) (by norm_num)
    have s0 := mul_le_mul v0 v0 (by positivity) (by positivity)
    have s1 := mul_le_mul v1 v1 (by positivity) (by positivity)
    have s : Rl (oNs n x * oIr b n x * (oNs n x * oIr b n x)) (val n * (1 / r) * (val n * (1 / r))) (7035 / 1000) :=
      v.mul v (by norm_num) (by norm_num) (le_trans (by norm_num) s0) (s1.trans (by norm_num)) (by norm_num)
    have k := s.mul ru (γ := 1005 / 100) (by norm_num) (by norm_num) (le_trans (by norm_num) (mul_le_mul s0 i0 (by positivity) (by positivity)))
      ((mul_le_mul s1 i1 ip.le (by positivity)).trans (by norm_num)) (by norm_num)
    rw [show val n * (1 / r) * (val n * (1 / r)) * (1 / r) = val n ^ 2 / r ^ 3 by field_simp] at k
    exact ⟨k.f, k.e.trans (by linarith only [(by positivity : (0 : ℝ) < 1 / 2 ^ 150)])⟩
  · have r1 := h.r_big c
    have rs := mul_pos R hs.s0
    have q0 : val n * s * (2 / (r * s)) = 2 * val n / r := by have := hs.s0.ne'; field_simp
    have q1 : 2 * val n / r ≤ 1 / 2 ^ 167 := by
      rw [div_le_iff₀ R]; exact (by linarith only [h.n31] : 2 * val n ≤ 2 ^ 32).trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left r1 (by positivity)))
    have ib : |val (oIr b n x)| ≤ 2 / (r * s) := by
      rw [abs_of_pos (i.pos (by norm_num))]; have := (i.bd (by norm_num)).2
      have : 0 < 1 / (r * s) := by positivity
      linarith only [this, (i.bd (by norm_num)).2, (by ring : 2 / (r * s) = 2 * (1 / (r * s)))]
    have q0' := q0.trans_le q1
    obtain ⟨f1, e1⟩ := mul_size hs.fN i.f (A := val n * s) (by rw [hs.vN, abs_of_pos (mul_pos N0 hs.s0)]) ib (q0'.trans (by norm_num))
    have e1 := e1.trans (by linarith only [q0', (by norm_num : (2 : ℝ) * (1 / 2 ^ 167) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 165)] : _ ≤ (1 : ℝ) / 2 ^ 165)
    obtain ⟨f2, e2⟩ := mul_size f1 f1 e1 e1 (by norm_num)
    have r3 : 1 / r ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) r1
    have e3 : |val (oU b n x)| ≤ 1 := by
      have := abs_add_le (val (oU b n x) - 1 / r) (1 / r)
      rw [sub_add_cancel, abs_of_pos (by positivity : 0 < 1 / r)] at this
      linarith only [this, eu, r3, (by norm_num : (3 : ℝ) * (1 / 2 ^ 199) + 1 / 2 ^ 150 ≤ 1)]
    obtain ⟨f3, e4⟩ := mul_size f2 fu e2 e3 (by norm_num)
    refine ⟨f3, (abs_sub _ _).trans ?_⟩
    have g1 : val n ^ 2 / r ^ 3 ≤ 1 / 2 ^ 160 := by
      rw [div_le_iff₀ (by positivity)]
      have a := pow_le_pow_left₀ (by positivity) r1 3
      have c := pow_le_pow_left₀ N0.le h.n31 2
      exact c.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left a (by positivity)))
    rw [abs_of_pos gp]
    have := e4.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 160)
    change |val (oG b n x)| ≤ _ at this
    linarith only [this, g1, gp, (by norm_num : (1 : ℝ) / 2 ^ 160 + 1 / 2 ^ 160 ≤ 1 / 2 ^ 150)]

/-! ## `t` -/

/-- What `t` stands for. -/
noncomputable def tOs (n x : Binary64) (r : ℝ) : ℝ := if OFar n x then val n / (val x + r) else r / (val x + val n)

theorem OIn.t0 (h : OIn n x r) : 0 < tOs n x r := by
  have a := h.r0; have c := h.x0; have d : 0 < val n := by linarith only [h.n2]
  unfold tOs; split_ifs <;> positivity

/-- `t ≤ .57736`, or `t ≤ .26796` for `x > 2n`. -/
theorem OIn.t1 (h : OIn n x r) : tOs n x r ≤ 57736 / 100000 ∧ (OFar n x → tOs n x r ≤ 26796 / 100000) := by
  have a := h.r0; have c := h.x0; have d : 0 < val n := by linarith only [h.n2]
  have F : OFar n x → tOs n x r ≤ 26796 / 100000 := fun f => by
    rw [tOs, ite_eq_left f, div_le_iff₀ (by positivity)]
    rw [h.far_iff] at f
    have : 1732 / 1000 * val n ≤ r := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) a.le (by rw [h.hr]; nlinarith only [f, d])
    linarith only [this, f, d]
  refine ⟨?_, F⟩
  by_cases f : OFar n x
  · exact (F f).trans (by norm_num)
  · rw [tOs, ite_eq_right f, div_le_iff₀ (by positivity)]
    rw [h.far_iff, not_lt] at f
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [h.hr]
    have e : val x ^ 2 - val n ^ 2 = (val x - val n) * (val x + val n) := by ring
    rw [e, mul_pow, sq (val x + val n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [f, c]) (by positivity)

/-- The first word of a pair and a sum of small ones, as `x + r`. -/
theorem OIn.e_ok (h : OIn n x r) (hs : OSc n x s) (b : Bool) :
    Pb (oE b n x) ((val x + r) * s) ((val x + r) * s * (1 + 1 / 2 ^ 47)) ((val x + r) * s / 2 ^ 50) ((val x + r) * s / 2 ^ 95) := by
  have hR := h.r_ok hs b
  obtain ⟨-, k1, k2⟩ := h.rs_ge hs
  have xs := h.xs_le hs
  have X0 := mul_pos h.x0 hs.s0
  have R0 := mul_pos h.r0 hs.s0
  obtain ⟨X, hX⟩ : ∃ X, X = val x * s := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r * s := ⟨_, rfl⟩
  rw [add_mul, ← hX, ← hρ]
  rw [← hρ] at hR k1 k2 R0
  rw [← hX] at xs X0
  have vX := hs.vX
  rw [← hX] at vX
  have U : (1 : ℝ) / 2 ^ 990 ≤ ρ / 2 ^ 200 := by linarith only [k1, (by norm_num : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 50 / 2 ^ 200)]
  have U' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 := by norm_num
  have g5 : (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 900 := by norm_num
  have t := two_err hs.fX hR.fh (by rw [vX, abs_of_pos X0]; linarith only [xs, g5, X0]) (hR.h.trans (by linarith only [k2, g5, R0])) (S := (X + ρ) * (1 + 1 / 2 ^ 46)) (by
    rw [vX]; have := (abs_add_le X (val (oR b n x).1)).trans (add_le_add (abs_of_pos X0).le hR.h)
    linarith only [this, X0, R0])
  rw [vX] at t
  set w := t2s (oXs x) (oR b n x).1
  have a1 : |val w.2 + val (oR b n x).2| ≤ (X + ρ) * (5 / 2 ^ 54) := by
    have := (abs_add_le _ _).trans (add_le_add t.l hR.l)
    linarith only [this, X0, R0, U, U']
  obtain ⟨f, -, e⟩ := op_add t.fl hR.fl (a1.trans (by linarith only [xs, k2, g5, (by norm_num : (2 : ℝ) ^ 900 ≤ 2 ^ 1000)]))
  have l := abs_add_le (val (w.2 + (oR b n x).2) - (val w.2 + val (oR b n x).2)) (val w.2 + val (oR b n x).2)
  rw [sub_add_cancel] at l
  have q : Pb (w.1, w.2 + (oR b n x).2) (X + ρ) ((X + ρ) * (1 + 1 / 2 ^ 45)) ((X + ρ) * (6 / 2 ^ 54)) ((X + ρ) * (11 / 10 / 2 ^ 96)) := by
    refine ⟨t.fh, f, t.h.trans (by linarith only [X0, R0, U, U']), l.trans (by linarith only [e, a1, X0, R0, U, U']), ?_⟩
    have := (abs_add_le (val (w.2 + (oR b n x).2) - (val w.2 + val (oR b n x).2)) (val (oR b n x).1 + val (oR b n x).2 - ρ)).trans (add_le_add e hR.e)
    have k := t.e
    have k := abs_eq_zero.1 (le_antisymm k (abs_nonneg _))
    rw [show val w.1 + val (w.2 + (oR b n x).2) - (X + ρ) = val (w.2 + (oR b n x).2) - (val w.2 + val (oR b n x).2) + (val (oR b n x).1 + val (oR b n x).2 - ρ) by
      linear_combination k]
    refine this.trans ?_
    linarith only [a1, X0, R0, U, U']
  exact (q.nrm2 (S := (X + ρ) * (1 + 1 / 2 ^ 90)) (by linarith only [xs, k2, X0, R0, g5]) (by linarith only [xs, k2, X0, R0, g5]) (by
    rw [abs_of_pos (by linarith only [X0, R0])]; linarith only [X0, R0])).mono (by linarith only [X0, R0, U, U']) (by linarith only [X0, R0, U, U']) (by linarith only [X0, R0, U, U'])

theorem OIn.a_ok (h : OIn n x r) (hs : OSc n x s) (c : val x ≤ 2 ^ 200) : s = 1 ∧ Pb (oA n x) (val x + val n) ((val x + val n) * (1 + 1 / 2 ^ 47)) ((val x + val n) / 2 ^ 50) ((val x + val n) / 2 ^ 95) := by
  obtain ⟨rfl, -⟩ : s = 1 ∧ val x ≤ 2 ^ 500 := hs.c.resolve_right fun k => absurd (k.2.trans_le c) (by norm_num)
  refine ⟨rfl, ?_⟩
  have vX := hs.vX
  have vN := hs.vN
  rw [mul_one] at vX vN
  have X0 := h.x0
  have N0 := h.n2
  have N1 := h.n31
  have U : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by constructor <;> norm_num
  have t := two_err hs.fX hs.fN (by rw [vX, abs_of_pos X0]; exact c.trans (by norm_num)) (by rw [vN, abs_of_pos (by linarith only [N0])]; exact N1.trans (by norm_num)) (S := val x + val n) (by
    rw [vX, vN, abs_of_pos (by linarith only [X0, N0])])
  rw [vX, vN] at t
  exact (t.nrm2 (S := val x + val n) (by linarith only [c, N1, (by norm_num : (2 : ℝ) ^ 200 * 4 + 2 ^ 34 ≤ 2 ^ 900), U.2]) (by linarith only [c, N1, (by norm_num : (2 : ℝ) ^ 200 * 4 + 2 ^ 34 ≤ 2 ^ 900), U.2]) (by
    rw [add_zero, abs_of_pos (by linarith only [X0, N0])])).mono (by linarith only [X0, N0, U.1, U.2]) (by linarith only [X0, N0, U.1, U.2]) (by linarith only [X0, N0, U.1, U.2])

/-- The quotient of two pairs near `P`, `K` with relative errors, in the range of `Pb.divd`. -/
private theorem quo_ok (b : Bool) {p q : Binary64 × Binary64} {P K : ℝ} (P0 : 0 < P) (hK : 1 ≤ K) (K1 : K ≤ 2 ^ 210) (P1 : 1 ≤ P) (PK : P ≤ K)
    (hp : Pb p P (P * (1 + 1 / 2 ^ 47)) (P * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (P / 2 ^ 96)) (hq : Pb q K (K * (1 + 1 / 2 ^ 47)) (K / 2 ^ 50) (K / 2 ^ 95)) :
    Pb (nrmD (divdD b p q)) (P / K) (P / K * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 140) (P / K / 2 ^ 51 + 1 / 2 ^ 140) (P / K / 2 ^ 94 + 1 / 2 ^ 140) := by
  have K0 : 0 < K := by linarith only [hK]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P / K := ⟨_, rfl⟩
  rw [← hQ]
  have eP : P = Q * K := by rw [hQ]; field_simp
  have Q0 : 0 < Q := hQ ▸ div_pos P0 K0
  have Q1 : Q ≤ 1 := by rw [hQ, div_le_one K0]; exact PK
  have Q2 : 1 / 2 ^ 210 ≤ Q := by rw [hQ, le_div_iff₀ K0]; exact (mul_le_mul_of_nonneg_left K1 (by positivity)).trans ((by norm_num : (1 : ℝ) / 2 ^ 210 * 2 ^ 210 ≤ 1).trans P1)
  have qh : K * (1 - 1 / 2 ^ 49) ≤ |val q.1| := by
    have a := abs_sub_abs_le_abs_sub K (val q.1)
    have c := abs_sub (val q.1 + val q.2 - K) (val q.2)
    rw [show ∀ p q s : ℝ, p + q - s - q = -(s - p) from fun p q s => by ring, abs_neg] at c
    rw [abs_of_pos K0] at a
    linarith only [a, c, hq.e, hq.l, K0]
  have ph : P * (1 - 1 / 2 ^ 49) ≤ |val p.1| := by
    have a := abs_sub_abs_le_abs_sub P (val p.1)
    have c := abs_sub (val p.1 + val p.2 - P) (val p.2)
    rw [show ∀ p q s : ℝ, p + q - s - q = -(s - p) from fun p q s => by ring, abs_neg] at c
    rw [abs_of_pos P0] at a
    linarith only [a, c, hp.e, hp.l, P0]
  have q0 : 0 < |val q.1| := lt_of_lt_of_le (mul_pos K0 (by norm_num)) qh
  rw [eP] at hp
  have QK : 0 < Q * K := mul_pos Q0 K0
  have T : (2 : ℝ) ^ 210 * 2 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 210 * 2 ≤ 2 ^ 990 ∧ (2 : ℝ) ^ 210 * 2 ≤ 2 ^ 998 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have QK1 : Q * K ≤ 2 ^ 210 := (mul_le_of_le_one_left K0.le Q1).trans K1
  have d := (hp.mono (H' := Q * (1 + 1 / 2 ^ 46) * (K * (1 - 1 / 2 ^ 49))) (L' := Q * (11 / 10 / 2 ^ 53) * (K * (1 - 1 / 2 ^ 49))) (e' := Q * (11 / 10 / 2 ^ 96) * (K * (1 - 1 / 2 ^ 49)))
      (by linarith only [QK]) (by linarith only [QK]) (by linarith only [QK])).divd b
    (hq.mono (H' := K * (1 + 1 / 2 ^ 47)) (L' := 11 / 10 / 2 ^ 50 * (K * (1 - 1 / 2 ^ 49))) (e' := 11 / 10 / 2 ^ 95 * (K * (1 - 1 / 2 ^ 49))) le_rfl (by linarith only [K0]) (by linarith only [K0]))
    qh (by linarith only [hK, (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 * (1 - 1 / 2 ^ 49))]) (by linarith only [QK1, T.2.2, QK]) (by linarith only [QK1, T.2.1, QK])
    (by linarith only [Q1, (by norm_num : (1 : ℝ) ≤ 2 ^ 990)]) (by norm_num) (by norm_num) (.inr ⟨by
      rw [abs_div, le_div_iff₀ q0]
      refine le_trans ?_ ph
      have := mul_le_mul_of_nonneg_left hq.h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 399)
      linarith only [this, K1, P1, (by norm_num : (1 : ℝ) / 2 ^ 399 * (2 ^ 210 * 2) ≤ 1 - 1 / 2 ^ 49)], by linarith only [Q1, (by norm_num : (4 : ℝ) ≤ 2 ^ 899)],
      by linarith only [K1, K0, T.1]⟩)
  rw [show Q * K / K = Q by field_simp] at d
  have V : (1 : ℝ) / 2 ^ 230 ≤ 1 / 2 ^ 145 ∧ (1 : ℝ) / 2 ^ 220 ≤ 1 / 2 ^ 145 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 145 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 145 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨V1, V2, V3, V4⟩ := V
  have d := d.mono (H' := Q * (1 + 1 / 2 ^ 44) + 1 / 2 ^ 145) (L' := Q / 2 ^ 49 + 1 / 2 ^ 145) (e' := Q * (36 / 10 / 2 ^ 96) + 1 / 2 ^ 145) (by linarith only [Q0, V1]) (by linarith only [Q0, V2]) (by linarith only [Q0, V2])
  have big : (2 : ℝ) ≤ 2 ^ 900 := by norm_num
  exact (d.nrm2 (S := Q * (1 + 1 / 2 ^ 90) + 1 / 2 ^ 145) (by linarith only [Q0, Q1, big]) (by linarith only [Q0, Q1, big]) (by rw [abs_of_pos Q0]; linarith only [Q0])).mono (by linarith only [Q0, V3, V4])
    (by linarith only [Q0, V3, V4]) (by linarith only [Q0, V3, V4])

/-- **`t`.** -/
theorem OIn.t_ok (h : OIn n x r) (b : Bool) :
    Pb (oT b n x) (tOs n x r) (tOs n x r * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 140) (tOs n x r / 2 ^ 51 + 1 / 2 ^ 140) (tOs n x r / 2 ^ 94 + 1 / 2 ^ 140) := by
  obtain ⟨s, hs⟩ := h.scale
  have hR := h.r_ok hs b
  have hE := h.e_ok hs b
  have r0 := h.r0
  have n2 := h.n2
  have rx := h.rx
  have nx := h.nx
  rcases le_or_gt (val x) (2 ^ 200) with c | c
  · obtain ⟨rfl, hA⟩ := h.a_ok hs c
    rw [mul_one] at hR hE
    have r22 := h.r22
    by_cases f : OFar n x
    · have e : oT b n x = nrmD (divdD b (oNs n x, word 0) (oE b n x)) := by simp only [oT, ite_eq_left f]
      have e' : tOs n x r = val n / (val x + r) := ite_eq_left f
      rw [e, e']
      obtain ⟨f0, v0⟩ := word_zero'
      have vN := hs.vN
      rw [mul_one] at vN
      have p := Pb.single hs.fN f0 v0 (A := val n) (by rw [vN, abs_of_pos (by linarith only [n2])])
      rw [vN] at p
      exact quo_ok b (by linarith only [n2]) (by linarith only [r22, rx]) (by linarith only [c, rx, (by norm_num : (2 : ℝ) ^ 200 * 2 ≤ 2 ^ 210)]) (by linarith only [n2]) (by linarith only [nx, r0])
        (p.mono (by linarith only [n2]) (by linarith only [n2]) (by linarith only [n2])) hE
    · have e : oT b n x = nrmD (divdD b (oR b n x) (oA n x)) := by simp only [oT, ite_eq_right f]
      have e' : tOs n x r = r / (val x + val n) := ite_eq_right f
      rw [e, e']
      exact quo_ok b r0 (by linarith only [r22, rx, n2]) (by linarith only [c, nx, (by norm_num : (2 : ℝ) ^ 200 * 2 ≤ 2 ^ 210)]) (by linarith only [r22]) (by linarith only [rx, n2]) hR hA
  · have f : OFar n x := h.far_iff.2 (by linarith only [c, h.n31, (by norm_num : (2 : ℝ) ^ 32 ≤ 2 ^ 200)])
    have e : oT b n x = nrmD (divdD b (oNs n x, word 0) (oE b n x)) := by simp only [oT, ite_eq_left f]
    have e' : tOs n x r = val n / (val x + r) := ite_eq_left f
    obtain ⟨f0, v0⟩ := word_zero'
    have t0 := h.t0
    obtain ⟨-, k1, k2⟩ := h.rs_ge hs
    have xs := h.xs_le hs
    have hs0 := hs.s0
    have tn : tOs n x r ≤ 1 / 2 ^ 165 := by
      rw [e', div_le_iff₀ (by linarith only [r0, rx])]
      linarith only [h.n31, c, r0, (by norm_num : (2 : ℝ) ^ 31 ≤ 1 / 2 ^ 165 * 2 ^ 200)]
    have K0 : 0 < (val x + r) * s := mul_pos (by linarith only [r0, rx]) hs0
    have eK : (val x + r) * s = val x * s + r * s := by ring
    have qh : (val x + r) * s * (1 - 1 / 2 ^ 49) ≤ val (oE b n x).1 := by
      have c := abs_sub (val (oE b n x).1 + val (oE b n x).2 - (val x + r) * s) (val (oE b n x).2)
      rw [show ∀ p q s : ℝ, p + q - s - q = p - s from fun p q s => by ring] at c
      linarith only [(abs_le.1 (c.trans (add_le_add hE.e hE.l))).1, K0]
    have ph : |val (oNs n x)| = val n * s := by rw [hs.vN, abs_of_pos (mul_pos (by linarith only [n2]) hs0)]
    have ns : val n * s ≤ 2 ^ 31 := by nlinarith only [h.n31, hs.s1, hs0, n2]
    have nK : val n * s ≤ (val x + r) * s / 2 ^ 165 := by
      rw [e', div_le_iff₀ (by linarith only [r0, rx])] at tn
      have := mul_le_mul_of_nonneg_right tn hs0.le
      linarith only [this]
    have d := divd_tiny b (p := (oNs n x, word 0)) (q := oE b n x) hs.fN f0 hE.fh hE.fl v0
      (le_trans (by linarith only [eK, k1, h.rx, mul_le_mul_of_nonneg_right h.rx.le hs0.le, (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 50 * (1 - 1 / 2 ^ 49))]) qh)
      ((le_abs_self _).trans (hE.h.trans (by rw [eK]; linarith only [k2, xs, (by norm_num : (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 520), K0, eK])))
      (hE.l.trans (by linarith only [qh, K0])) (by rw [ph]; exact ns.trans (by norm_num)) (by rw [ph]; linarith only [nK, qh, K0])
      (T := tOs n x r) (by rw [abs_of_pos t0]; exact tn.trans (by norm_num))
    rw [e]
    have V : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 := by constructor <;> norm_num
    exact (d.nrm2 (S := 4 / 2 ^ 150) (by norm_num) (by norm_num) (by rw [abs_of_pos t0]; linarith only [tn, (by norm_num : (1 : ℝ) / 2 ^ 165 ≤ 1 / 2 ^ 150)])).mono (by linarith only [t0, V.2, (by norm_num : (6 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 140)])
      (by linarith only [t0, V.1, (by norm_num : (6 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 140)]) (by linarith only [t0, V.1, (by norm_num : (8 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 140)])

end Mathri.Special.BesselN.F64
