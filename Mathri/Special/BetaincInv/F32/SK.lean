/-
`K`: the logarithm of `θ` over `a`, less the rest of the exponent (`kF_near`); and what `K - log x - log J / a` has to do with
`(log p - log I)/a` (`sres_real`).
-/
module

public import Mathri.Special.BetaincInv.F32.SHk
public import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincInv.F32.SMr
import Mathri.Special.BetaincInv.F32.SLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- The parameter of the exponent, at least 8. -/
noncomputable def cK (b : ℝ) : ℝ := if b < 8 then b + 8 else b

/-- `m` is the rest of the exponent over `a`. -/
def IsM (a b m : ℝ) : Prop :=
  |a * m - (Real.log (Real.Gamma (a + cK b)) - Real.log (Real.Gamma (cK b)) - Real.log (Real.Gamma (1 + a)))| ≤ (9 / 10 / 2 ^ 32 + 1 / 2 ^ 36) * a

theorem sres_real {a b x p m : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (p0 : 0 < p) (hJ : 0 < jr a b x) (hm : IsM a b m) :
    0 < thK a b p ∧
    |(Real.log p - Real.log (betainc a b x)) / a - (Real.log (thK a b p) / a - m - Real.log x - Real.log (jr a b x) / a)| ≤ 9 / 10 / 2 ^ 32 + 1 / 2 ^ 36 := by
  have T0 := tT_pos ha hb h0
  have eI : betainc a b x = tT a b x * jr a b x := by rw [jr, mul_div_cancel₀ _ T0.ne']
  have c0 : 0 < cK b := by unfold cK; split_ifs <;> linarith only [hb]
  have P0 : 0 < rhoP a b 8 := lt_of_lt_of_le one_pos (rhoP_one ha hb 8)
  have t0 : 0 < thK a b p := by unfold thK; split_ifs <;> positivity
  have e : Real.log p - Real.log (tT a b x) = Real.log (thK a b p) - (a * Real.log x + (Real.log (Real.Gamma (a + cK b)) - Real.log (Real.Gamma (cK b))) -
      Real.log (Real.Gamma (1 + a))) := by
    have k := congrArg Real.log (tT_eq ha c0 h0)
    rw [Real.log_exp] at k
    rw [← k]
    unfold thK cK
    split_ifs with c
    · have s := tT_shift ha hb h0 8
      rw [show b + (8 : ℕ) = b + 8 by norm_num] at s
      rw [← s, Real.log_mul T0.ne' P0.ne', Real.log_mul p0.ne' P0.ne']; ring
    · rfl
  refine ⟨t0, ?_⟩
  rw [eI, Real.log_mul T0.ne' hJ.ne']
  unfold IsM at hm
  set M := Real.log (Real.Gamma (a + cK b)) - Real.log (Real.Gamma (cK b)) - Real.log (Real.Gamma (1 + a)) with hM
  have e2 : (Real.log p - (Real.log (tT a b x) + Real.log (jr a b x))) / a - (Real.log (thK a b p) / a - m - Real.log x - Real.log (jr a b x) / a) = (a * m - M) / a := by
    rw [show Real.log p - (Real.log (tT a b x) + Real.log (jr a b x)) = Real.log p - Real.log (tT a b x) - Real.log (jr a b x) by ring, e, hM]
    field_simp; ring
  rw [e2, abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hm

private theorem fin200 {z : ℝ} (h : |z| ≤ 2 ^ 200) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- A logarithm over `a`. -/
theorem divA {S A : Binary64} {a l c d : ℝ} (hA : Fin64 A ∧ val A = a) (fS : Fin64 S) (a0 : 1 / 2 ^ 149 ≤ a)
    (h : |val S - l| ≤ c / 2 ^ 52 * |l| + d / 2 ^ 52 * a + 1 / 2 ^ 900) (c0 : 0 ≤ c) (c1 : c ≤ 2 ^ 20) (d0 : 0 ≤ d) (d1 : d ≤ 2 ^ 20) (hl : |l| ≤ 2 ^ 20) :
    Fin64 (S / A) ∧ |val (S / A) - l / a| ≤ (c + 1) / 2 ^ 52 * |l / a| + (d + 2) / 2 ^ 52 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have w1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 149 * (1 / 2 ^ 100) := by norm_num
  have w2 := mul_le_mul_of_nonneg_right a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
  have k : |val S / a - l / a| ≤ c / 2 ^ 52 * |l / a| + d / 2 ^ 52 + 1 / 2 ^ 100 := by
    rw [← sub_div, abs_div, abs_div, abs_of_pos ap, div_le_iff₀ ap]
    refine h.trans (le_of_le_of_eq (add_le_add le_rfl (w1.trans w2)) ?_)
    field_simp
  have L : |l / a| ≤ 2 ^ 169 := by
    rw [abs_div, abs_of_pos ap, div_le_iff₀ ap]
    refine hl.trans ?_
    have := mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 2 ^ 169)
    norm_num at this ⊢; linarith only [this]
  have t := abs_sub_abs_le_abs_sub (val S / a) (l / a)
  have l0 := abs_nonneg (l / a)
  have m1 := mul_le_mul_of_nonneg_right c1 l0
  have s1 : |val S / a| ≤ 2 * |l / a| + 1 := by norm_num at k m1 d1 ⊢; linarith only [k, t, m1, d1, l0]
  have hA0 : val A ≠ 0 := by rw [hA.2]; exact ap.ne'
  have f := div_fin fS hA.1 hA0 (fin200 (by rw [hA.2]; norm_num at L ⊢; linarith only [s1, L]))
  refine ⟨f, ?_⟩
  rw [div_val hA.1 f, hA.2]
  have r := roundAt_err (val S / a)
  have η1 : η ≤ 1 / 2 ^ 100 := by norm_num [η]
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at r
  have q := abs_sub_le (Model.roundAt fmt (val S / a)) (val S / a) (l / a)
  have s2 : |val S / a| ≤ 3 / 2 * |l / a| + 1 := by norm_num at k m1 d1 ⊢; linarith only [k, t, m1, d1, l0]
  generalize η = g at *
  norm_num at k r η1 ⊢; linarith only [k, r, q, η1, s2, l0]

/-- **`K`.** -/
theorem kF_near {A B V W : Binary64} {a b p : ℝ} (h : PIn V W p) (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (ga : G24 a) (gb : G24 b)
    (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (b0 : 1 / 2 ^ 149 ≤ b) (b1 : b ≤ 2 ^ 128) :
    ∃ m : ℝ, IsM a b m ∧ |m - Real.log (cK b)| ≤ 3 ∧ (0 ≤ Real.log (cK b) ∧ Real.log (cK b) ≤ 90 ∧ (b < 2 → Real.log (cK b) ≤ 3)) ∧
      |Real.log (thK a b p) / a| ≤ 2 ^ 160 ∧
      Fin64 (kF A B V W) ∧ |val (kF A B V W) - (Real.log (thK a b p) / a - m)| ≤
        (1402 * |Real.log (thK a b p) / a| + 1030 * Real.log (cK b) + 5500) / 2 ^ 52 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  obtain ⟨fH, eH⟩ := hK_near h hA hB ga gb a0 a2 b0
  obtain ⟨P, t1, t2⟩ := thP_near h hA hB a0 a2 b0
  obtain ⟨fL, eL⟩ := lgt_near ap a2 fH eH P (le_trans (by norm_num) t1) (t2.trans (by norm_num))
  have t0 : 0 < thK a b p := lt_of_lt_of_le (by positivity) t1
  have l2 := Real.log_two_lt_d9
  have l20 := Real.log_two_gt_d9
  have lb : |Real.log (thK a b p)| ≤ 111 := by
    have q1 := Real.log_le_log (by positivity) t1
    have q2 := Real.log_le_log t0 t2
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at q1
    rw [Real.log_pow] at q2
    push_cast at q1 q2
    rw [abs_le]; constructor <;> linarith only [q1, q2, l2, l20]
  obtain ⟨fQ, eQ⟩ := divA hA fL a0 eL (by norm_num) (by norm_num) (by norm_num) (by norm_num) (lb.trans (by norm_num))
  have L160 : |Real.log (thK a b p) / a| ≤ 2 ^ 160 := by
    rw [abs_div, abs_of_pos ap, div_le_iff₀ ap]
    refine lb.trans ?_
    have := mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 2 ^ 160)
    norm_num at this ⊢; linarith only [this]
  have nB : Nr 0 B b := by have := Nr.exact hB.1 (by rw [hB.2]; exact bp.le) 0; rwa [hB.2] at this
  have c8 : 8 ≤ cK b := by unfold cK; split_ifs with c; exacts [by linarith only [bp], not_lt.1 c]
  have c9 : cK b ≤ 2 ^ 129 := by unfold cK; split_ifs with c <;> norm_num at b1 ⊢ <;> linarith only [b1, c]
  have hC : Nr 1 (if B < cN 8 then B + cN 8 else B) (cK b) := by
    unfold cK
    by_cases c : b < 8
    · rw [ite_eq_left c, ite_eq_left ((lt8_iff hB).2 c)]
      have := cN_nr (n := 8) (by norm_num) 0
      exact Nr.add nB (by exact_mod_cast this) (mid_ge (by linarith only [bp]) ((by linarith only [c] : b + 8 ≤ 16).trans (by norm_num))) (by norm_num)
    · rw [ite_eq_right c, ite_eq_right (fun g => c ((lt8_iff hB).1 g))]; exact nB.mono (by norm_num) le_rfl
  obtain ⟨m, fM, eM, hm, hM⟩ := mr_near hA hC a0 a2 c8 c9
  have lc0 : 0 ≤ Real.log (cK b) := Real.log_nonneg (by linarith only [c8])
  have lc1 : Real.log (cK b) ≤ 90 := by
    have := Real.log_le_log (by linarith only [c8]) c9
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, l2]
  have lc2 : b < 2 → Real.log (cK b) ≤ 3 := fun c => by
    have : cK b ≤ 2 ^ 4 := by unfold cK; split_ifs <;> norm_num <;> linarith only [c]
    have := Real.log_le_log (by linarith only [c8]) this
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, l2]
  refine ⟨m, hM, hm, ⟨lc0, lc1, lc2⟩, L160, ?_⟩
  unfold kF
  simp only
  set H := hKF A B V W
  set LQ := logF (decide (ExecFloat.Binary.abs H < c64 wHalf)) H (V * (if B < cN 8 then cN 1 + A * (cN 1 / B) else cN 1) * (cN 1 + r6F A B)) / A
  set MR := mrF A (if B < cN 8 then B + cN 8 else B)
  set l := Real.log (thK a b p) / a
  set lc := Real.log (cK b)
  have l0 := abs_nonneg l
  have k : |val LQ - val MR - (l - m)| ≤ (1401 * |l| + 1024 * lc + 5450) / 2 ^ 52 := by
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add eQ eM).trans ?_)
    norm_num; linarith only [l0, lc0]
  have s1 : |l - m| ≤ |l| + lc + 3 := by
    have q1 := abs_sub l m
    have q2 := abs_sub_abs_le_abs_sub m lc
    rw [abs_of_nonneg lc0] at q2
    linarith only [q1, q2, hm]
  have s2 := abs_sub_abs_le_abs_sub (val LQ - val MR) (l - m)
  have f := sub_fin fQ fM (fin200 (by norm_num at k L160 ⊢; linarith only [k, s1, s2, L160, lc1]))
  refine ⟨f, ?_⟩
  rw [sub_val f]
  have r := roundAt_err (val LQ - val MR)
  have η1 : η ≤ 1 / 2 ^ 100 := by norm_num [η]
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at r
  have q := abs_sub_le (Model.roundAt fmt (val LQ - val MR)) (val LQ - val MR) (l - m)
  generalize η = g at *
  norm_num at k r η1 ⊢; linarith only [k, r, q, η1, s1, s2, l0, lc0]

end Mathri.Special.BetaincInv.F32
