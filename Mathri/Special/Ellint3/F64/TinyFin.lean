/-
`tinyF` for the shell (`tiny_ok`), at an exact pole too (`tn_pole`): `tW` keeps the logarithm's divisor off 0, so its value is a number there.
-/
module

public import Mathri.Special.Ellint3.F64.Tiny
public import Mathri.Special.Ellint3.F64.Main
import Mathri.Special.Ellint3.F64.ArgsPole
import Mathri.Special.Ellint3.F64.TinyReal
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {k n x : Binary64}

private theorem lg_pole (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {E β v : ℝ} {D Y V : Pair} (b0 : 0 < β) (e : E = β)
    (hE : 1 - 1 / 2 ^ 51 ≤ E) (E1 : E ≤ 1) (hv : v = 1) (hV : Wp (2 ^ 22) 2 132 V v) (hY : Wp (2 ^ 42 + 2 ^ 15) (9 / 8) 133 Y β) (hD : Wp 2 (9 / 8) 133 D E) :
    ∃ T kt nt, Wp kt 5 nt (lgP b W D Y (tW V)) T ∧ 0 ≤ kt ∧ kt ≤ 9 / 2 * 2 ^ 42 ∧ nt ≤ 330 ∧ 0 < T := by
  obtain ⟨w, w1, Ww, dw⟩ := tW_ok hV (by rw [hv]; norm_num)
  subst e
  rw [hv, sub_self, abs_zero, sub_zero] at dw
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) w1
  rw [abs_of_pos w0] at dw
  have E9 : 99 / 100 ≤ E := by norm_num at hE; linarith only [hE]
  have a : 3 ≤ (E + E) * (E + E) := by nlinarith only [E9]
  have a' : (E + E) * (E + E) ≤ 4 := by nlinarith only [E1, b0]
  have hL : 1 / 2 ≤ Real.log ((E + E) * (E + E) / w) ∧ (E + E) * (E + E) / w ≤ 2 ^ 400 := by
    constructor
    · have t := Real.log_le_log two_pos ((le_div_iff₀ w0).2 (show 2 * w ≤ (E + E) * (E + E) by norm_num at dw; linarith only [dw, a]))
      have := log_two_gt_d9; linarith only [t, this]
    · rw [div_le_iff₀ w0]; norm_num at w1 ⊢; linarith only [a', w1]
  rcases lgP_ok b hI hD hY Ww b0 b0 w0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => hL) with ⟨q, hq, q1, -⟩ | ⟨-, t, -⟩
  · rw [min_self, max_self, div_self b0.ne'] at hq
    rw [hq] at q1; norm_num at q1
  · refine ⟨_, _, _, t.mono le_rfl (by norm_num) le_rfl, by positivity, ?_, by norm_num, by linarith only [hL.1]⟩
    rw [max_eq_right (by norm_num)]; norm_num

/-- **An exact pole.** -/
theorem tn_pole (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k)
    (k1 : val k ≤ 1) (hn : 1024 ≤ val n) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) (hw : 1 - val n * sin (val x) ^ 2 = 0) :
    Fin64 (tinyO b W k n x).1.1 ∧ Fin64 (tinyO b W k n x).1.2 ∧ |val (tinyO b W k n x).1.1| ≤ 2 ^ 540 ∧ |val (tinyO b W k n x).1.2| ≤ 2 ^ 540 ∧
      Fin64 (tinyO b W k n x).2 := by
  have nn : 0 < val n := by linarith only [hn]
  obtain ⟨c, c0, c1, cs, b0, -, V, Y, D, J, H⟩ := tn_pairs b fk fn fx k0 k1 (by rw [abs_of_pos nn]; exact hn) x0 x1 h
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  have i := tn_in0 m0 m1 x0 x1
  obtain ⟨-, E2, E1⟩ := tn_E m0 m1 x0 x1
  have pd := (pole_id i hn x1).1
  rw [hw, zero_mul, sub_eq_zero] at pd
  have e : dl (val k ^ 2) (val x) * cos (val x) = bR (val n) (val k ^ 2) (sin (val x) ^ 2) :=
    (pow_left_inj₀ (mul_pos i.D0 i.C0).le b0.le two_ne_zero).1 pd
  have c' : c = 1 := by
    refine cs.resolve_right fun t => ?_
    have := (mul_le_of_le_one_right b0.le c1)
    rw [← e] at this t
    norm_num at t; linarith only [t, this, E1]
  subst c'
  rw [mul_one] at Y
  rw [one_pow, mul_one] at V
  obtain ⟨T, kt, nt, t, kt0, kt1, nt1, T0⟩ := lg_pole b hI b0 e E2 E1 (by linarith only [hw]) V Y (D.mono le_rfl le_rfl (by norm_num : 1 ≤ 133))
  obtain ⟨o, eo, f1, f2, g1, g2, -⟩ := H t T0.ne' kt0 (kt1.trans (by norm_num)) nt1
  have nd : d64 0 < n := by rw [lt_iff z_ok.1 fn, z_ok.2]; exact nn
  have O : tinyO b W k n x = (o, (tPre n x).2.2) := by unfold tinyO; simp only [ite_eq_left nd]; rw [eo]
  obtain ⟨j, -, J, -⟩ := J
  rw [O]
  exact ⟨f1, f2, g1, g2, J⟩

theorem close_num {y : Binary64} {v D : ℝ} {p : ℤ} (h : CondClose y v D p) : ExecFloat.Binary.isNaN y = false := by
  rcases h with h | h | h
  · exact not_nan_of_fin h.1
  · rw [h.1]; decide +kernel
  · rw [h.1]; decide +kernel

/-- **The tiny amplitudes.** -/
theorem tiny_res (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k)
    (k1 : val k ≤ 1) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) :
    Res (val n) (val k ^ 2) (val x) (tinyF b W k n x) := by
  have ok := tinyF_ok b hI fk fn fx k0 k1 x0 x1 h
  refine ⟨?_, fun hw => ⟨(ok hw).1, (ok hw).2.mono (gG_nn _ _ _) (gG_le _ _ _) le_rfl⟩⟩
  by_cases hw : 1 - val n * sin (val x) ^ 2 = 0
  · have s1 : sin (val x) ^ 2 ≤ 1 / 2 ^ 52 :=
      (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi x0.le (by have := pi_gt_three; norm_num at x1; linarith only [this, x1])) ((sin_le x0.le).trans x1) 2).trans (by norm_num)
    have big : 1024 ≤ val n := by
      by_contra c
      have a := mul_le_mul_of_nonneg_right (not_le.1 c).le (sq_nonneg (sin (val x)))
      norm_num at s1; linarith only [a, s1, hw]
    obtain ⟨f1, f2, g1, g2, f3⟩ := tn_pole b hI fk fn fx k0 k1 big x0 x1 h hw
    unfold tinyF
    have fc := of_decodes (w := 0x4090000000000000) (q := 1024) (by decide +kernel)
    rw [ite_eq_right (by rw [lt_iff (abs_fin fn) fc.1, val_abs fn, fc.2, not_lt]; push_cast; exact big.trans (le_abs_self _))]
    refine mul_num (add_fin f1 f2 ?_) f3
    refine (abs_add_le _ _).trans ((add_le_add g1 g2).trans ?_)
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
  · exact close_num (ok hw).2

end Mathri.Special.Ellint3.F64
